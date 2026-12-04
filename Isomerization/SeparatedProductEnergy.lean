import Isomerization.IMSEnergy
import Isomerization.SeparatedSpinor

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

private theorem singleton_const {A : Type*} (x : Fin 1 → A) : (fun _ => x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

private theorem cons_tail {A : Type*} {k : ℕ} (a : A) (x : Fin k → A) :
    Fin.cons a x ∘ Fin.succ = x := by
  funext i
  simp only [Function.comp_apply, Fin.cons_succ]

private theorem separatedProduct_cons {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (s : Spins k) (t : Spins 1) (x : Positions k) (y : Positions 1) :
    separatedProduct ψ u (Fin.cons (t 0) s) (Fin.cons (y 0) x) = ψ s x * u t y := by
  simp only [separatedProduct, cons_tail, Fin.cons_zero, singleton_const]

private def separatedPositionSplit (k : ℕ) :
    Positions (k + 1) ≃ᵐ (Positions 1 × Positions k) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Spatial) 0).trans
    ((MeasurableEquiv.funUnique (Fin 1) Spatial).symm.prodCongr
      (MeasurableEquiv.refl (Positions k)))

private theorem separatedPositionSplit_preserving (k : ℕ) :
    MeasurePreserving (separatedPositionSplit k) :=
  ((volume_preserving_funUnique (Fin 1) Spatial).symm.prod
    (MeasurePreserving.id (volume : Measure (Positions k)))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Spatial) 0)

private theorem separatedPositionSplit_symm {k : ℕ} (p : Positions 1 × Positions k) :
    (separatedPositionSplit k).symm p = Fin.cons (p.1 0) p.2 := by
  exact Fin.insertNth_zero' (p.1 0) p.2

private theorem separated_integral_split {k : ℕ} (f : Positions (k + 1) → ℝ) :
    (∫ x, f x) = ∫ p : Positions 1 × Positions k, f (Fin.cons (p.1 0) p.2) := by
  calc
    _ = ∫ p : Positions 1 × Positions k, f ((separatedPositionSplit k).symm p) :=
      ((separatedPositionSplit_preserving k).symm.integral_comp
        (separatedPositionSplit k).symm.measurableEmbedding f).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun p =>
      congrArg f (separatedPositionSplit_symm p))

private theorem separated_integral_factor {k : ℕ} (f : Positions (k + 1) → ℝ)
    (A : Positions k → ℝ) (B : Positions 1 → ℝ)
    (hf : ∀ x y, f (Fin.cons (y 0) x) = A x * B y) :
    (∫ z, f z) = (∫ x, A x) * ∫ y, B y := by
  rw [separated_integral_split]
  calc
    _ = ∫ p : Positions 1 × Positions k, B p.1 * A p.2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => (hf p.2 p.1).trans (mul_comm _ _))
    _ = _ := (integral_prod_mul B A).trans (mul_comm _ _)

private theorem separated_sum_spin {k : ℕ} (f : Spins (k + 1) → ℝ) :
    (∑ s, f s) = ∑ t : Spins 1, ∑ s : Spins k, f (Fin.cons (t 0) s) := by
  let e : (Spins 1 × Spins k) ≃ Spins (k + 1) :=
    ((Equiv.funUnique (Fin 1) (Fin 2)).prodCongr (Equiv.refl (Spins k))).trans
      (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 2))
  calc
    _ = ∑ p : Spins 1 × Spins k, f (e p) := (Equiv.sum_comp e f).symm
    _ = _ := Fintype.sum_prod_type (fun p : Spins 1 × Spins k => f (Fin.cons (p.1 0) p.2))

private theorem separated_sum_factor {k : ℕ} (A : Spins k → ℝ) (B : Spins 1 → ℝ) :
    (∑ t, ∑ s, A s * B t) = (∑ s, A s) * ∑ t, B t := by
  simp only [← Finset.sum_mul, ← Finset.mul_sum]

/-- The full physical mass factors in the unpermuted one-electron product. -/
theorem mass_separatedProduct {k : ℕ} (ψ : Spinor k) (u : Spinor 1) :
    mass (separatedProduct ψ u) = mass ψ * mass u := by
  unfold mass
  rw [separated_sum_spin]
  have h (s : Spins k) (t : Spins 1) :
      (∫ z, ‖separatedProduct ψ u (Fin.cons (t 0) s) z‖ ^ 2) =
        (∫ x, ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2 := by
    apply separated_integral_factor
    intro x y
    rw [separatedProduct_cons, norm_mul, mul_pow]
  simp_rw [h]
  exact separated_sum_factor _ _

private def separatedTail (k : ℕ) : Positions (k + 1) →L[ℝ] Positions k :=
  ContinuousLinearMap.pi fun i : Fin k => ContinuousLinearMap.proj i.succ

private def separatedHead (k : ℕ) : Positions (k + 1) →L[ℝ] Positions 1 :=
  ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj (0 : Fin (k + 1))

private theorem separatedProduct_fderiv {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (hu : ∀ s, Differentiable ℝ (u s))
    (s : Spins (k + 1)) (x v : Positions (k + 1)) :
    fderiv ℝ (separatedProduct ψ u s) x v =
      ψ (s ∘ Fin.succ) (separatedTail k x) *
        fderiv ℝ (u (fun _ => s 0)) (separatedHead k x) (separatedHead k v) +
      u (fun _ => s 0) (separatedHead k x) *
        fderiv ℝ (ψ (s ∘ Fin.succ)) (separatedTail k x) (separatedTail k v) := by
  have htail := ((hψ (s ∘ Fin.succ) (separatedTail k x)).hasFDerivAt.comp x
    (separatedTail k).hasFDerivAt)
  have hhead := ((hu (fun _ => s 0) (separatedHead k x)).hasFDerivAt.comp x
    (separatedHead k).hasFDerivAt)
  have hd := (htail.fun_mul hhead).fderiv
  have hdv := congrArg (fun L : Positions (k + 1) →L[ℝ] ℂ => L v) hd
  simpa only [Function.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, separatedProduct, separatedHead, separatedTail]
    using hdv

private theorem separatedTail_coord_zero {k : ℕ} (j : Fin 3) :
    separatedTail k (coordinateDirection 0 j) = 0 := by
  funext i
  simp [separatedTail, coordinateDirection, Fin.succ_ne_zero]

private theorem separatedTail_coord_succ {k : ℕ} (i : Fin k) (j : Fin 3) :
    separatedTail k (coordinateDirection i.succ j) = coordinateDirection i j := by
  funext l
  by_cases h : l = i
  · subst l
    simp [separatedTail, coordinateDirection]
  · have h' : l.succ ≠ i.succ := fun hh => h (Fin.succ_inj.mp hh)
    simp [separatedTail, coordinateDirection, h, h']

private theorem separatedHead_coord_zero (k : ℕ) (j : Fin 3) :
    separatedHead k (coordinateDirection 0 j) = coordinateDirection 0 j := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [separatedHead, coordinateDirection]

private theorem separatedHead_coord_succ {k : ℕ} (i : Fin k) (j : Fin 3) :
    separatedHead k (coordinateDirection i.succ j) = 0 := by
  funext l
  simp [separatedHead, coordinateDirection, Ne.symm (Fin.succ_ne_zero i)]

private theorem separatedTail_cons {k : ℕ} (x : Positions k) (y : Positions 1) :
    separatedTail k (Fin.cons (y 0) x) = x :=
  cons_tail (y 0) x

private theorem separatedHead_cons {k : ℕ} (x : Positions k) (y : Positions 1) :
    separatedHead k (Fin.cons (y 0) x) = y := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [separatedHead]

private theorem separatedProduct_head_fderiv {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (hu : ∀ s, Differentiable ℝ (u s))
    (s : Spins k) (t : Spins 1) (x : Positions k) (y : Positions 1) (j : Fin 3) :
    fderiv ℝ (separatedProduct ψ u (Fin.cons (t 0) s)) (Fin.cons (y 0) x) (coordinateDirection 0 j) =
      ψ s x * fderiv ℝ (u t) y (coordinateDirection 0 j) := by
  rw [separatedProduct_fderiv ψ u hψ hu, separatedHead_cons, separatedTail_cons,
    separatedHead_coord_zero, separatedTail_coord_zero, cons_tail, Fin.cons_zero, singleton_const]
  simp

private theorem separatedProduct_tail_fderiv {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (hu : ∀ s, Differentiable ℝ (u s))
    (s : Spins k) (t : Spins 1) (x : Positions k) (y : Positions 1) (i : Fin k) (j : Fin 3) :
    fderiv ℝ (separatedProduct ψ u (Fin.cons (t 0) s)) (Fin.cons (y 0) x)
      (coordinateDirection i.succ j) = fderiv ℝ (ψ s) x (coordinateDirection i j) * u t y := by
  rw [separatedProduct_fderiv ψ u hψ hu, separatedHead_cons, separatedTail_cons,
    separatedHead_coord_succ, separatedTail_coord_succ, cons_tail, Fin.cons_zero, singleton_const]
  simp only [map_zero, mul_zero, zero_add, mul_comm]

/-- The kinetic energy of a product splits into each factor's kinetic
energy weighted by the other factor's mass. -/
theorem kineticEnergy_separatedProduct {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (hu : ∀ s, Differentiable ℝ (u s)) :
    kineticEnergy (separatedProduct ψ u) = kineticEnergy ψ * mass u + mass ψ * kineticEnergy u := by
  let F (s : Spins k) := ∑ i, electronKineticEnergy ψ s i
  let G (t : Spins 1) := electronKineticEnergy u t 0
  let M (s : Spins k) := ∫ x, ‖ψ s x‖ ^ 2
  let N (t : Spins 1) := ∫ y, ‖u t y‖ ^ 2
  have h₀ (s : Spins k) (t : Spins 1) :
      electronKineticEnergy (separatedProduct ψ u) (Fin.cons (t 0) s) 0 = M s * G t := by
    unfold electronKineticEnergy M G
    apply separated_integral_factor
    intro x y
    simp_rw [separatedProduct_head_fderiv ψ u hψ hu s t x y, norm_mul, mul_pow]
    rw [Finset.mul_sum]
  have htail (s : Spins k) (t : Spins 1) (i : Fin k) :
      electronKineticEnergy (separatedProduct ψ u) (Fin.cons (t 0) s) i.succ =
        electronKineticEnergy ψ s i * N t := by
    unfold electronKineticEnergy N
    apply separated_integral_factor
    intro x y
    simp_rw [separatedProduct_tail_fderiv ψ u hψ hu s t x y i, norm_mul, mul_pow]
    rw [Finset.sum_mul]
  have hproduct (s : Spins k) (t : Spins 1) :
      (∑ i : Fin (k + 1), electronKineticEnergy (separatedProduct ψ u) (Fin.cons (t 0) s) i) =
        F s * N t + M s * G t := by
    rw [Fin.sum_univ_succ, h₀]
    simp only [htail, ← Finset.sum_mul, F, add_comm]
  have hu' : kineticEnergy u = ∑ t, G t := by simp only [kineticEnergy, Fin.sum_univ_one, G]
  unfold kineticEnergy at ⊢
  change (∑ s, ∑ i, electronKineticEnergy (separatedProduct ψ u) s i) =
    (∑ s, F s) * (∑ t, N t) + (∑ s, M s) * kineticEnergy u
  rw [separated_sum_spin, hu']
  simp_rw [hproduct]
  simp only [Finset.sum_add_distrib, separated_sum_factor]

/-- The exterior electron's repulsion from frozen inner electrons minus
its attraction to the clamped nuclei. -/
def separatedExteriorInteraction (m : Molecule) (Y : Configuration m) {k : ℕ}
    (x : Positions k) (y : Positions 1) : ℝ :=
  (∑ i, invDistance (y 0) (x i)) -
    (∑ a, (m.charge a : ℝ) * invDistance (y 0) (Y.val a))

private theorem electronRepulsion_cons {k : ℕ} (z : Spatial) (x : Positions k) :
    repulsionSum (fun _ => 1) (Fin.cons z x) =
      repulsionSum (fun _ => 1) x + ∑ i, invDistance z (x i) := by
  unfold repulsionSum
  rw [Fin.sum_univ_succ]
  have hhead :
      (∑ j : Fin (k + 1), if (0 : Fin (k + 1)) < j then
        1 * 1 * invDistance ((Fin.cons z x : Positions (k + 1)) 0)
          ((Fin.cons z x : Positions (k + 1)) j) else 0) =
        ∑ i : Fin k, invDistance z (x i) := by
    rw [Fin.sum_univ_succ]
    simp
  have htail (i : Fin k) :
      (∑ j : Fin (k + 1), if i.succ < j then
        1 * 1 * invDistance ((Fin.cons z x : Positions (k + 1)) i.succ)
          ((Fin.cons z x : Positions (k + 1)) j) else 0) =
        ∑ j : Fin k, if i < j then 1 * 1 * invDistance (x i) (x j) else 0 := by
    rw [Fin.sum_univ_succ]
    simp
  rw [hhead]
  simp_rw [htail]
  exact add_comm _ _

private theorem fragmentElectronicPotential_cons (m : Molecule) (Y : Configuration m)
    {k : ℕ} (x : Positions k) (y : Positions 1) :
    fragmentElectronicPotential m Y (Fin.cons (y 0) x) =
      fragmentElectronicPotential m Y x + separatedExteriorInteraction m Y x y := by
  let W (z : Spatial) := ∑ a, (m.charge a : ℝ) * invDistance z (Y.val a)
  let X : Positions (k + 1) := Fin.cons (y 0) x
  have hW : (∑ i, W (X i)) = W (y 0) + ∑ i, W (x i) := by
    rw [Fin.sum_univ_succ]
    simp only [X, Fin.cons_zero, Fin.cons_succ]
  have hrep : repulsionSum (fun _ => 1) X =
      repulsionSum (fun _ => 1) x + ∑ i, invDistance (y 0) (x i) :=
    electronRepulsion_cons (y 0) x
  change repulsionSum (fun _ => 1) X - (∑ i, W (X i)) =
    (repulsionSum (fun _ => 1) x - (∑ i, W (x i))) +
      ((∑ i, invDistance (y 0) (x i)) - W (y 0))
  rw [hrep, hW]
  ring

private theorem integrable_fragmentPotentialDensity (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : Spinor k) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (s : Spins k) : Integrable (fun x => fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2) := by
  obtain ⟨_, _, h⟩ := electronic_potential_abs_integral_form_infinitesimal m k zero_lt_one
  have hm : Measurable (fun x => fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2) :=
    (measurable_fragmentElectronicPotential m Y).mul ((hψ s).1.continuous.norm.pow 2).measurable
  refine (integrable_norm_iff hm.aestronglyMeasurable).1 (((h Y ψ hψ).1 s).congr ?_)
  exact Filter.Eventually.of_forall fun x => by
    change |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2 =
      ‖fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2‖
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖ψ s x‖))]

private def separatedCrossDensity (m : Molecule) (Y : Configuration m) {k : ℕ}
    (ψ : Spinor k) (u : Spinor 1) (s : Spins k) (t : Spins 1)
    (p : Positions 1 × Positions k) : ℝ :=
  ‖ψ s p.2‖ ^ 2 * (separatedExteriorInteraction m Y p.2 p.1 * ‖u t p.1‖ ^ 2)

private theorem separated_potential_density_split (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : Spinor k) (u : Spinor 1) (s : Spins k) (t : Spins 1)
    (p : Positions 1 × Positions k) :
    fragmentElectronicPotential m Y (Fin.cons (p.1 0) p.2) *
        ‖separatedProduct ψ u (Fin.cons (t 0) s) (Fin.cons (p.1 0) p.2)‖ ^ 2 =
      ‖u t p.1‖ ^ 2 * (fragmentElectronicPotential m Y p.2 * ‖ψ s p.2‖ ^ 2) +
        separatedCrossDensity m Y ψ u s t p := by
  rw [fragmentElectronicPotential_cons m Y p.2 p.1, separatedProduct_cons, norm_mul, mul_pow]
  unfold separatedCrossDensity
  ring

private theorem separated_potential_integrals (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t))
    (s : Spins k) (t : Spins 1) :
    Integrable (fun x => ‖ψ s x‖ ^ 2 *
        (∫ y, separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2)) ∧
      (∫ z, fragmentElectronicPotential m Y z *
          ‖separatedProduct ψ u (Fin.cons (t 0) s) z‖ ^ 2) =
        (∫ x, fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2) * (∫ y, ‖u t y‖ ^ 2) +
          ∫ x, ‖ψ s x‖ ^ 2 * (∫ y, separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2) := by
  let F (z : Positions (k + 1)) :=
    fragmentElectronicPotential m Y z * ‖separatedProduct ψ u (Fin.cons (t 0) s) z‖ ^ 2
  let A (x : Positions k) := fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2
  let B (y : Positions 1) := ‖u t y‖ ^ 2
  let I (p : Positions 1 × Positions k) := B p.1 * A p.2
  let J := separatedCrossDensity m Y ψ u s t
  let H (p : Positions 1 × Positions k) := F (Fin.cons (p.1 0) p.2)
  have hF : Integrable F :=
    integrable_fragmentPotentialDensity m Y _ (separatedProduct_smooth_compact hψ hu) _
  have hH : Integrable H := by
    have hp := ((separatedPositionSplit_preserving k).symm.integrable_comp_emb
      (separatedPositionSplit k).symm.measurableEmbedding).mpr hF
    exact hp.congr (Filter.Eventually.of_forall fun p => congrArg F (separatedPositionSplit_symm p))
  have hI : Integrable I :=
    (continuous_compact_mass_integrable (hu t).1.continuous (hu t).2).mul_prod
      (integrable_fragmentPotentialDensity m Y ψ hψ s)
  have hsplit (p : Positions 1 × Positions k) : H p = I p + J p :=
    separated_potential_density_split m Y ψ u s t p
  have hJ : Integrable J := (hH.sub hI).congr (Filter.Eventually.of_forall fun p => by
    change H p - I p = J p
    rw [hsplit, add_sub_cancel_left])
  have hfreeze (x : Positions k) :
      (∫ y, J (y, x)) = ‖ψ s x‖ ^ 2 * (∫ y, separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2) := by
    exact integral_const_mul (‖ψ s x‖ ^ 2) (fun y : Positions 1 =>
      separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2)
  refine ⟨hJ.integral_prod_right.congr (Filter.Eventually.of_forall hfreeze), ?_⟩
  change (∫ z, F z) = (∫ x, A x) * (∫ y, B y) + _
  have hI' : (∫ p, I p) = (∫ x, A x) * (∫ y, B y) :=
    (integral_prod_mul B A).trans (mul_comm _ _)
  have hJ' : (∫ p, J p) =
      ∫ x, ‖ψ s x‖ ^ 2 * (∫ y, separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2) := by
    exact (integral_prod_symm J hJ).trans (integral_congr_ae (Filter.Eventually.of_forall hfreeze))
  calc
    _ = ∫ p, H p := separated_integral_split F
    _ = ∫ p, I p + J p := integral_congr_ae (Filter.Eventually.of_forall hsplit)
    _ = (∫ p, I p) + (∫ p, J p) := integral_add hI hJ
    _ = _ := congrArg₂ (· + ·) hI' hJ'

/-- The average exterior interaction against the frozen inner density. -/
def separatedFrozenInteraction (m : Molecule) (Y : Configuration m) {k : ℕ}
    (ψ : Spinor k) (u : Spinor 1) : ℝ :=
  ∑ s, ∫ x, ‖ψ s x‖ ^ 2 * (∑ t, ∫ y, separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2)

private theorem separated_electronicPotential (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t)) :
    electronRepulsionEnergy (separatedProduct ψ u) -
        fragmentElectronNuclearAttraction m Y (k + 1) (separatedProduct ψ u) =
      (electronRepulsionEnergy ψ - fragmentElectronNuclearAttraction m Y k ψ) * mass u +
        separatedFrozenInteraction m Y ψ u := by
  rw [← fragmentElectronicPotential_expectation m Y (separatedProduct ψ u)
    (separatedProduct_smooth_compact hψ hu), ← fragmentElectronicPotential_expectation m Y ψ hψ]
  rw [separated_sum_spin]
  have h (s : Spins k) (t : Spins 1) := (separated_potential_integrals m Y ψ u hψ hu s t).2
  simp_rw [h]
  simp only [Finset.sum_add_distrib, separated_sum_factor, mass]
  congr 1
  rw [Finset.sum_comm]
  unfold separatedFrozenInteraction
  apply Finset.sum_congr rfl
  intro s _
  rw [← integral_finset_sum _ (fun t _ => (separated_potential_integrals m Y ψ u hψ hu s t).1)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (Finset.mul_sum ..).symm)

/-- The raw product form splits into the inner form, the exterior kinetic
term, and the frozen exterior Coulomb expectation. -/
theorem unnormalizedFragmentEnergyForm_separatedProduct (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t)) :
    unnormalizedFragmentEnergyForm m Y (k + 1) (separatedProduct ψ u) =
      unnormalizedFragmentEnergyForm m Y k ψ * mass u +
        mass ψ * kineticEnergy u + separatedFrozenInteraction m Y ψ u := by
  unfold unnormalizedFragmentEnergyForm
  rw [kineticEnergy_separatedProduct ψ u (fun s => (hψ s).1.differentiable (by simp))
    (fun t => (hu t).1.differentiable (by simp)), mass_separatedProduct,
    separated_electronicPotential m Y ψ u hψ hu]
  ring

theorem fragmentEnergyForm_separatedProduct (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t))
    (hmψ : mass ψ = 1) (hmu : mass u = 1) :
    fragmentEnergyForm m Y (k + 1) (separatedProduct ψ u) =
      fragmentEnergyForm m Y k ψ + kineticEnergy u + separatedFrozenInteraction m Y ψ u := by
  have h := unnormalizedFragmentEnergyForm_separatedProduct m Y ψ u hψ hu
  unfold unnormalizedFragmentEnergyForm at h
  simp only [mass_separatedProduct, hmψ, hmu, one_mul, mul_one] at h
  unfold fragmentEnergyForm
  linarith only [h]

/-- A bound on the exterior electron's kinetic plus interaction energy
at each occupied inner configuration bounds the full normalized product. -/
theorem fragmentEnergyForm_separatedProduct_le (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : Spinor k) (u : Spinor 1)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t))
    (hmψ : mass ψ = 1) (hmu : mass u = 1) {C : ℝ}
    (hbound : ∀ s x, ψ s x ≠ 0 → kineticEnergy u +
        (∑ t, ∫ y, separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2) ≤ C) :
    fragmentEnergyForm m Y (k + 1) (separatedProduct ψ u) ≤
      fragmentEnergyForm m Y k ψ + C := by
  let K := kineticEnergy u
  let M (s : Spins k) (x : Positions k) := ‖ψ s x‖ ^ 2
  let W (t : Spins 1) (x : Positions k) := ∫ y, separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2
  have hSpin (s : Spins k) :
      K * (∫ x, M s x) + (∫ x, M s x * (∑ t, W t x)) ≤ C * (∫ x, M s x) := by
    have hM : Integrable (M s) := continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2
    have hK : Integrable (fun x => K * M s x) := hM.const_mul K
    have hC : Integrable (fun x => C * M s x) := hM.const_mul C
    have hW : Integrable (fun x => M s x * ∑ t, W t x) := by
      refine (integrable_finset_sum Finset.univ (fun t _ =>
        (separated_potential_integrals m Y ψ u hψ hu s t).1)).congr ?_
      exact Filter.Eventually.of_forall fun x => (Finset.mul_sum ..).symm
    rw [← integral_const_mul K, ← integral_const_mul C, ← integral_add hK hW]
    apply integral_mono (hK.add hW) hC
    intro x
    change K * M s x + M s x * (∑ t, W t x) ≤ C * M s x
    by_cases hx : ψ s x = 0
    · simp [M, hx]
    · calc
        _ = (K + ∑ t, W t x) * M s x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hbound s x hx) (sq_nonneg _)
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hSpin s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  change kineticEnergy u * mass ψ + separatedFrozenInteraction m Y ψ u ≤ C * mass ψ at hSum
  rw [hmψ, mul_one, mul_one] at hSum
  rw [fragmentEnergyForm_separatedProduct m Y ψ u hψ hu hmψ hmu, add_assoc]
  exact add_le_add_left hSum _

end Isomerization
