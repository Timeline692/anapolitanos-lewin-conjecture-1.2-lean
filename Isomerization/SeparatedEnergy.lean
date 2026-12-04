import Isomerization.FragmentEnergy
import Isomerization.SeparatedSpinor
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section

namespace Isomerization

/-- Exactly one labelled electron is outside the separating sphere. -/
def exteriorSector {n : ℕ} (B : ℝ) (i : Fin n) : Set (Positions n) :=
  {x | B < ‖x i‖ ∧ ∀ j, j ≠ i → ‖x j‖ < B}

theorem isOpen_exteriorSector {n : ℕ} (B : ℝ) (i : Fin n) : IsOpen (exteriorSector B i) := by
  classical
  let t : Fin n → Set (Positions n) := fun j =>
    if j = i then {x | B < ‖x i‖} else {x | ‖x j‖ < B}
  have he : exteriorSector B i = ⋂ j, t j := by
    ext x
    simp only [exteriorSector, mem_setOf_eq, mem_iInter, t]
    constructor
    · intro h j
      by_cases hj : j = i
      · simpa [hj] using h.1
      · simpa [hj] using h.2 j hj
    · intro h
      refine ⟨by simpa using h i, fun j hj => ?_⟩
      simpa [hj] using h j
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  by_cases hj : j = i
  · simp only [t, if_pos hj]
    exact isOpen_lt continuous_const (continuous_apply i).norm
  · simp only [t, if_neg hj]
    exact isOpen_lt (continuous_apply j).norm continuous_const

theorem mem_exteriorSector_permute {n : ℕ} (B : ℝ) (i : Fin n)
    (p : Equiv.Perm (Fin n)) (x : Positions n) :
    x ∘ p ∈ exteriorSector B i ↔ x ∈ exteriorSector B (p i) := by
  constructor
  · intro h
    refine ⟨h.1, fun j hj => ?_⟩
    have hne : p.symm j ≠ i := fun he => hj (by rw [← he, p.apply_symm_apply])
    simpa only [Function.comp_apply, p.apply_symm_apply] using h.2 (p.symm j) hne
  · intro h
    exact ⟨h.1, fun j hj => h.2 (p j) (p.injective.ne hj)⟩

def coordinatePermutation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Positions n ≃ᵐ Positions n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => Spatial) p.symm

theorem coordinatePermutation_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Positions n) :
    coordinatePermutation p x = x ∘ p := by
  funext j
  simpa [coordinatePermutation] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spatial) p.symm x (p j)

theorem measurePreserving_coordinatePermutation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (coordinatePermutation p) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin n => Spatial) p.symm

/-- A permutation-invariant density supported in the union of exterior
sectors integrates to the number of electrons times its exterior-head integral. -/
theorem integral_eq_mul_headSector {k : ℕ} (B : ℝ) (g : Positions (k + 1) → ℝ)
    (hg : Integrable g) (hperm : ∀ (p : Equiv.Perm (Fin (k + 1))) x, g (x ∘ p) = g x)
    (hzero : ∀ᵐ x ∂volume, (∀ i, x ∉ exteriorSector B i) → g x = 0) :
    (∫ x, g x) = (k + 1 : ℝ) * (∫ x in exteriorSector B (0 : Fin (k + 1)), g x) := by
  classical
  have hdecomp : g =ᵐ[volume] fun x => ∑ i : Fin (k + 1), (exteriorSector B i).indicator g x := by
    filter_upwards [hzero] with x hx
    by_cases he : ∃ i, x ∈ exteriorSector B i
    · obtain ⟨i, hi⟩ := he
      rw [Finset.sum_eq_single i, indicator_of_mem hi]
      · intro j _ hne
        refine indicator_of_notMem (fun hj => ?_) _
        exact (not_lt_of_ge (hi.2 j hne).le) hj.1
      · simp
    · push_neg at he
      simp [hx he, indicator_of_notMem, he]
  have hsector (i : Fin (k + 1)) :
      (∫ x in exteriorSector B i, g x) = ∫ x in exteriorSector B (0 : Fin (k + 1)), g x := by
    let p := Equiv.swap (0 : Fin (k + 1)) i
    have hp : p 0 = i := Equiv.swap_apply_left _ _
    have hfun (x : Positions (k + 1)) :
        (exteriorSector B (0 : Fin (k + 1))).indicator g (coordinatePermutation p x) =
          (exteriorSector B i).indicator g x := by
      rw [coordinatePermutation_eq]
      have he := mem_exteriorSector_permute B 0 p x
      rw [hp] at he
      by_cases hx : x ∈ exteriorSector B i
      · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx, hperm]
      · rw [indicator_of_notMem (he.not.mpr hx), indicator_of_notMem hx]
    rw [← integral_indicator (isOpen_exteriorSector B i).measurableSet,
      ← integral_indicator (isOpen_exteriorSector B 0).measurableSet]
    simp_rw [← hfun]
    exact (measurePreserving_coordinatePermutation p).integral_comp
      (coordinatePermutation p).measurableEmbedding _
  calc
    _ = ∫ x, ∑ i : Fin (k + 1), (exteriorSector B i).indicator g x := integral_congr_ae hdecomp
    _ = ∑ i : Fin (k + 1), ∫ x in exteriorSector B i, g x := by
      rw [integral_finset_sum _ (fun i _ => hg.indicator (isOpen_exteriorSector B i).measurableSet)]
      simp_rw [integral_indicator (isOpen_exteriorSector B _).measurableSet]
    _ = _ := by simp [hsector, Finset.sum_const, nsmul_eq_mul, Nat.cast_add]

/-- The number of permutations that fix the exterior coordinate. -/
def exteriorHeadMultiplicity (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin (k + 1)) => p 0 = 0)).card

/-- On the open head sector the differential of the alternating sum
is the same positive multiple of the product differential as the wavefunction. -/
theorem fderiv_separatedSpinor_eq_on_head_sector {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) (s : Spins (k + 1)) {x : Positions (k + 1)}
    (hx : x ∈ exteriorSector B (0 : Fin (k + 1))) :
    fderiv ℝ ((separatedSpinor ψ hu).val s) x =
      (exteriorHeadMultiplicity k : ℂ) • fderiv ℝ (separatedProduct ψ.val u s) x := by
  have he : (separatedSpinor ψ hu).val s =ᶠ[𝓝 x]
      fun y => (exteriorHeadMultiplicity k : ℂ) * separatedProduct ψ.val u s y := by
    filter_upwards [(isOpen_exteriorSector B 0).mem_nhds hx] with y hy
    exact separatedSpinor_eq_on_head_sector ψ hu houtside s y
      (fun i => (hy.2 i.succ (Fin.succ_ne_zero _)).le)
  rw [he.fderiv_eq]
  exact fderiv_const_mul (((separatedProduct_smooth_compact ψ.property.2 hu s).1.differentiable (by simp)) x) _

private theorem ae_off_separatingSpheres {n : ℕ} (B : ℝ) :
    ∀ᵐ x : Positions n ∂volume, ∀ i, ‖x i‖ ≠ B := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ y : Spatial ∂volume, ‖y‖ ≠ B := by
    rw [ae_iff]
    change volume {y : Spatial | ¬‖y‖ ≠ B} = 0
    rw [show {y : Spatial | ¬‖y‖ ≠ B} = Metric.sphere (0 : Spatial) B by ext y; simp]
    exact Measure.addHaar_sphere volume 0 B
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Spatial)) i).tendsto_ae h

private theorem separatedProduct_eventually_zero {k : ℕ} {ψ : Spinor k} {u : Spinor 1} {B : ℝ}
    (hinside : ∀ s x, ψ s x ≠ 0 → ∀ i, ‖x i‖ ≤ B) (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖)
    (s : Spins (k + 1)) {x : Positions (k + 1)} (hx : ∀ i, ‖x i‖ ≠ B)
    (hsector : x ∉ exteriorSector B (0 : Fin (k + 1))) :
    separatedProduct ψ u s =ᶠ[𝓝 x] 0 := by
  by_cases h : B < ‖x 0‖
  · have hbad : ∃ j : Fin (k + 1), j ≠ 0 ∧ B ≤ ‖x j‖ := by
      by_contra! hbad
      exact hsector ⟨h, hbad⟩
    obtain ⟨j, hj, hBj⟩ := hbad
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have hopen : IsOpen {y : Positions (k + 1) | B < ‖y j‖} :=
      isOpen_lt continuous_const (continuous_apply j).norm
    filter_upwards [hopen.mem_nhds (lt_of_le_of_ne hBj (hx j).symm)] with y hy
    have hzero : ψ (s ∘ Fin.succ) (y ∘ Fin.succ) = 0 := by
      by_contra hne
      have hbounded := hinside _ _ hne i
      change ‖y i.succ‖ ≤ B at hbounded
      rw [hi] at hbounded
      exact (not_lt_of_ge hbounded) hy
    simp [separatedProduct, hzero]
  · have hopen : IsOpen {y : Positions (k + 1) | ‖y 0‖ < B} :=
      isOpen_lt (continuous_apply 0).norm continuous_const
    filter_upwards [hopen.mem_nhds (lt_of_le_of_ne (le_of_not_gt h) (hx 0))] with y hy
    have hzero : u (fun _ => s 0) (fun _ => y 0) = 0 := by
      by_contra hne
      exact (not_lt_of_ge (le_of_lt hy)) (houtside (fun _ => s 0) (fun _ => y 0) hne)
    simp [separatedProduct, hzero]

private theorem separatedSpinor_eventually_zero {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B) (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖)
    (s : Spins (k + 1)) {x : Positions (k + 1)} (hx : ∀ i, ‖x i‖ ≠ B)
    (hsector : ∀ i, x ∉ exteriorSector B i) :
    (separatedSpinor ψ hu).val s =ᶠ[𝓝 x] 0 := by
  have hterm (p : Equiv.Perm (Fin (k + 1))) :
      (fun y => separatedProduct ψ.val u (s ∘ p) (y ∘ p)) =ᶠ[𝓝 x] 0 := by
    have hcont : Continuous (fun y : Positions (k + 1) => y ∘ p) :=
      continuous_pi fun i => continuous_apply (p i)
    exact (separatedProduct_eventually_zero hinside houtside (s ∘ p) (fun i => hx (p i))
      ((mem_exteriorSector_permute B 0 p x).not.mpr (hsector (p 0)))).comp_tendsto hcont.continuousAt
  filter_upwards [Filter.eventually_all.mpr hterm] with y hy
  change (∑ p : Equiv.Perm (Fin (k + 1)), ((p.sign : ℤ) : ℂ) *
    separatedProduct ψ.val u (s ∘ p) (y ∘ p)) = 0
  exact Finset.sum_eq_zero fun p _ => by rw [show separatedProduct ψ.val u (s ∘ p) (y ∘ p) = 0 from hy p, mul_zero]

def spinMassDensity {n : ℕ} (ψ : Spinor n) (x : Positions n) : ℝ :=
  ∑ s, ‖ψ s x‖ ^ 2

def spinPermutation {n : ℕ} (p : Equiv.Perm (Fin n)) : Spins n ≃ Spins n where
  toFun s := s ∘ p
  invFun s := s ∘ p.symm
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem norm_sign_eq_one {n : ℕ} (p : Equiv.Perm (Fin n)) : ‖((p.sign : ℤ) : ℂ)‖ = 1 := by
  obtain hp | hp := Int.units_eq_one_or p.sign <;> simp [hp]

private theorem spinMassDensity_permute {n : ℕ} {ψ : Spinor n} (hψ : antisymmetric ψ)
    (p : Equiv.Perm (Fin n)) (x : Positions n) : spinMassDensity ψ (x ∘ p) = spinMassDensity ψ x := by
  unfold spinMassDensity
  rw [← Equiv.sum_comp (spinPermutation p) (fun s => ‖ψ s (x ∘ p)‖ ^ 2)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  change ‖ψ (s ∘ p) (x ∘ p)‖ ^ 2 = _
  rw [hψ, norm_mul, norm_sign_eq_one, one_mul]

private theorem integral_weighted_spinMassDensity_separated {k : ℕ}
    (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B) (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖)
    (W : Positions (k + 1) → ℝ) (hW : ∀ (p : Equiv.Perm (Fin (k + 1))) x, W (x ∘ p) = W x)
    (hInt : Integrable (fun x => W x * spinMassDensity (separatedSpinor ψ hu).val x)) :
    (∫ x, W x * spinMassDensity (separatedSpinor ψ hu).val x) =
      ((k + 1 : ℝ) * (exteriorHeadMultiplicity k : ℝ) ^ 2) *
        ∫ x, W x * spinMassDensity (separatedProduct ψ.val u) x := by
  have hzero : ∀ᵐ x ∂volume, (∀ i, x ∉ exteriorSector B i) →
      W x * spinMassDensity (separatedSpinor ψ hu).val x = 0 := by
    filter_upwards [ae_off_separatingSpheres (n := k + 1) B] with x hx hs
    have hz (s : Spins (k + 1)) : (separatedSpinor ψ hu).val s x = 0 :=
      (separatedSpinor_eventually_zero ψ hu hinside houtside s hx hs).eq_of_nhds
    simp [spinMassDensity, hz]
  have hrawzero : ∀ᵐ x ∂volume, x ∉ exteriorSector B (0 : Fin (k + 1)) →
      W x * spinMassDensity (separatedProduct ψ.val u) x = 0 := by
    filter_upwards [ae_off_separatingSpheres (n := k + 1) B] with x hx hs
    have hz (s : Spins (k + 1)) : separatedProduct ψ.val u s x = 0 :=
      (separatedProduct_eventually_zero hinside houtside s hx hs).eq_of_nhds
    simp [spinMassDensity, hz]
  rw [integral_eq_mul_headSector B _ hInt (fun p x => by
    rw [hW p, spinMassDensity_permute (separatedSpinor ψ hu).property.1]) hzero]
  have heq : (∫ x in exteriorSector B (0 : Fin (k + 1)),
      W x * spinMassDensity (separatedSpinor ψ hu).val x) =
        ∫ x in exteriorSector B (0 : Fin (k + 1)),
          (exteriorHeadMultiplicity k : ℝ) ^ 2 * (W x * spinMassDensity (separatedProduct ψ.val u) x) := by
    refine setIntegral_congr_fun (isOpen_exteriorSector B 0).measurableSet (fun x hx => ?_)
    unfold spinMassDensity
    simp_rw [separatedSpinor_eq_on_head_sector ψ hu houtside _ x
      (fun i : Fin k => (hx.2 i.succ (Fin.succ_ne_zero _)).le),
      norm_mul, mul_pow, Complex.norm_natCast, ← Finset.mul_sum]
    change _ * ((exteriorHeadMultiplicity k : ℝ) ^ 2 * _) = _
    ring
  rw [heq, integral_const_mul, setIntegral_eq_integral_of_ae_compl_eq_zero hrawzero, ← mul_assoc]

theorem integrable_spinMassDensity {n : ℕ} {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) : Integrable (spinMassDensity ψ) :=
  integrable_finset_sum _ (fun s _ => continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2)

theorem integral_spinMassDensity_eq_mass {n : ℕ} {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) : (∫ x, spinMassDensity ψ x) = mass ψ := by
  simp only [spinMassDensity, mass]
  exact integral_finset_sum _ (fun s _ => continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2)

/-- The exact mass factor for the alternating sum of a separated product. -/
theorem mass_separatedSpinor_eq {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B) (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) :
    mass (separatedSpinor ψ hu).val = ((k + 1 : ℝ) * (exteriorHeadMultiplicity k : ℝ) ^ 2) *
      mass (separatedProduct ψ.val u) := by
  have h := integral_weighted_spinMassDensity_separated ψ hu hinside houtside (fun _ => 1)
    (fun _ _ => rfl) (by simpa only [one_mul] using integrable_spinMassDensity (separatedSpinor ψ hu).property.2)
  simpa only [one_mul, integral_spinMassDensity_eq_mass (separatedSpinor ψ hu).property.2,
    integral_spinMassDensity_eq_mass (separatedProduct_smooth_compact ψ.property.2 hu)] using h

def coordinateLinearPermutation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Positions n ≃L[ℝ] Positions n :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => Spatial) p.symm

theorem coordinateLinearPermutation_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Positions n) :
    coordinateLinearPermutation p x = x ∘ p := by
  funext i
  simpa [coordinateLinearPermutation] using
    Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Spatial) p.symm x (p i)

theorem coordinateLinearPermutation_direction {n : ℕ} (p : Equiv.Perm (Fin n))
    (i : Fin n) (j : Fin 3) : coordinateLinearPermutation p (coordinateDirection (p i) j) =
      coordinateDirection i j := by
  rw [coordinateLinearPermutation_eq]
  funext a
  change coordinateDirection (p i) j (p a) = coordinateDirection i j a
  by_cases h : a = i
  · subst a
    simp [coordinateDirection]
  · simp [coordinateDirection, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (p.injective.ne h)]

private theorem fderiv_permute_direction {n : ℕ} {ψ : Spinor n} (ha : antisymmetric ψ)
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (p : Equiv.Perm (Fin n)) (s : Spins n) (x : Positions n)
    (i : Fin n) (j : Fin 3) :
    fderiv ℝ (ψ (s ∘ p)) (x ∘ p) (coordinateDirection i j) =
      ((p.sign : ℤ) : ℂ) * fderiv ℝ (ψ s) x (coordinateDirection (p i) j) := by
  let e := coordinateLinearPermutation p
  have he : ψ (s ∘ p) ∘ e = (fun y => ((p.sign : ℤ) : ℂ) * ψ s y) := by
    funext y
    exact (congrArg (ψ (s ∘ p)) (coordinateLinearPermutation_eq p y)).trans (ha p s y)
  calc
    _ = fderiv ℝ (ψ (s ∘ p) ∘ e) x (coordinateDirection (p i) j) := by
      rw [fderiv_comp x (hψ _ _) e.differentiable.differentiableAt]
      rw [e.fderiv, ContinuousLinearMap.comp_apply]
      change _ = fderiv ℝ (ψ (s ∘ p)) (e x) (e (coordinateDirection (p i) j))
      rw [coordinateLinearPermutation_eq p x, coordinateLinearPermutation_direction]
    _ = _ := by rw [he, fderiv_const_mul (hψ s x)]; rfl

def spinKineticDensity {n : ℕ} (ψ : Spinor n) (x : Positions n) : ℝ :=
  ∑ s, ∑ i, ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2

private theorem spinKineticDensity_permute {n : ℕ} {ψ : Spinor n} (ha : antisymmetric ψ)
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (p : Equiv.Perm (Fin n)) (x : Positions n) :
    spinKineticDensity ψ (x ∘ p) = spinKineticDensity ψ x := by
  unfold spinKineticDensity
  rw [← Equiv.sum_comp (spinPermutation p)
    (fun s => ∑ i, ∑ j, ‖fderiv ℝ (ψ s) (x ∘ p) (coordinateDirection i j)‖ ^ 2)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  change (∑ i, ∑ j, ‖fderiv ℝ (ψ (s ∘ p)) (x ∘ p) (coordinateDirection i j)‖ ^ 2) = _
  simp_rw [fderiv_permute_direction ha hψ p, norm_mul, norm_sign_eq_one, one_mul]
  exact Equiv.sum_comp p (fun i : Fin n => ∑ j : Fin 3,
    ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2)

theorem integrable_spinKineticDensity {n : ℕ} {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) : Integrable (spinKineticDensity ψ) :=
  integrable_finset_sum _ (fun s _ => smooth_compact_kinetic_integrable (hψ s).1 (hψ s).2)

theorem integral_spinKineticDensity_eq_kineticEnergy {n : ℕ} {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    (∫ x, spinKineticDensity ψ x) = kineticEnergy ψ := by
  unfold spinKineticDensity kineticEnergy electronKineticEnergy
  rw [integral_finset_sum _ (fun s _ => smooth_compact_kinetic_integrable (hψ s).1 (hψ s).2)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  exact integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    continuous_compact_mass_integrable (((hψ s).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hψ s).2.fderiv_apply ℝ (coordinateDirection i j))))

/-- The alternating sum multiplies the separated product's complete kinetic
energy by the same factor as its mass. -/
theorem kineticEnergy_separatedSpinor_eq {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B) (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) :
    kineticEnergy (separatedSpinor ψ hu).val = ((k + 1 : ℝ) * (exteriorHeadMultiplicity k : ℝ) ^ 2) *
      kineticEnergy (separatedProduct ψ.val u) := by
  let ξ := separatedSpinor ψ hu
  let g := separatedProduct ψ.val u
  rw [← integral_spinKineticDensity_eq_kineticEnergy ξ.property.2,
    ← integral_spinKineticDensity_eq_kineticEnergy (separatedProduct_smooth_compact ψ.property.2 hu)]
  have hzero : ∀ᵐ x ∂volume, (∀ i, x ∉ exteriorSector B i) → spinKineticDensity ξ.val x = 0 := by
    filter_upwards [ae_off_separatingSpheres (n := k + 1) B] with x hx hs
    have hz (s : Spins (k + 1)) : fderiv ℝ (ξ.val s) x = 0 := by
      rw [(separatedSpinor_eventually_zero ψ hu hinside houtside s hx hs).fderiv_eq]
      change fderiv ℝ (Function.const (Positions (k + 1)) (0 : ℂ)) x = 0
      simp only [fderiv_const, Pi.zero_apply]
    simp [spinKineticDensity, hz]
  have hrawzero : ∀ᵐ x ∂volume, x ∉ exteriorSector B (0 : Fin (k + 1)) → spinKineticDensity g x = 0 := by
    filter_upwards [ae_off_separatingSpheres (n := k + 1) B] with x hx hs
    have hz (s : Spins (k + 1)) : fderiv ℝ (g s) x = 0 := by
      rw [(separatedProduct_eventually_zero hinside houtside s hx hs).fderiv_eq]
      change fderiv ℝ (Function.const (Positions (k + 1)) (0 : ℂ)) x = 0
      simp only [fderiv_const, Pi.zero_apply]
    simp [spinKineticDensity, hz]
  rw [integral_eq_mul_headSector B _ (integrable_spinKineticDensity ξ.property.2)
    (spinKineticDensity_permute ξ.property.1 (fun s => (ξ.property.2 s).1.differentiable (by simp))) hzero]
  have heq : (∫ x in exteriorSector B (0 : Fin (k + 1)), spinKineticDensity ξ.val x) =
      ∫ x in exteriorSector B (0 : Fin (k + 1)),
        (exteriorHeadMultiplicity k : ℝ) ^ 2 * spinKineticDensity g x := by
    refine setIntegral_congr_fun (isOpen_exteriorSector B 0).measurableSet (fun x hx => ?_)
    simp only [spinKineticDensity, ξ, g, fderiv_separatedSpinor_eq_on_head_sector ψ hu houtside _ hx,
      ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_natCast, mul_pow, Finset.mul_sum]
  rw [heq, integral_const_mul, setIntegral_eq_integral_of_ae_compl_eq_zero hrawzero, ← mul_assoc]

private theorem repulsionSum_eq_half_double_sum {n : ℕ} (x : Positions n) :
    repulsionSum (fun _ => 1) x = (∑ i, ∑ j, invDistance (x i) (x j)) / 2 := by
  let r (i j : Fin n) := invDistance (x i) (x j)
  have hpair (i j : Fin n) : r i j = (if i < j then r i j else 0) + (if j < i then r j i else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt_of_ge hij.le]
    · subst j
      simp [r, invDistance]
    · simp only [if_neg (not_lt_of_ge hij.le), if_pos hij, zero_add]
      exact congrArg Inv.inv (dist_comm (x i) (x j))
  have htotal : (∑ i, ∑ j, r i j) =
      (∑ i, ∑ j, if i < j then r i j else 0) + (∑ i, ∑ j, if j < i then r j i else 0) := by
    calc
      _ = ∑ i, ∑ j, ((if i < j then r i j else 0) + (if j < i then r j i else 0)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpair i j))
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hreverse : (∑ i, ∑ j, if j < i then r j i else 0) = ∑ i, ∑ j, if i < j then r i j else 0 := by
    rw [Finset.sum_comm]
  simp only [repulsionSum, one_mul]
  change (∑ i, ∑ j, if i < j then r i j else 0) = (∑ i, ∑ j, r i j) / 2
  rw [htotal, hreverse]
  ring

private theorem repulsionSum_permute {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Positions n) :
    repulsionSum (fun _ => 1) (x ∘ p) = repulsionSum (fun _ => 1) x := by
  simp only [repulsionSum_eq_half_double_sum, Function.comp_apply]
  congr 1
  calc
    _ = ∑ i, ∑ j, invDistance (x (p i)) (x j) :=
      Finset.sum_congr rfl (fun i _ => Equiv.sum_comp p (fun j => invDistance (x (p i)) (x j)))
    _ = _ := Equiv.sum_comp p (fun i => ∑ j, invDistance (x i) (x j))

private def attractionPotential (m : Molecule) (Y : Configuration m) {n : ℕ} (x : Positions n) : ℝ :=
  ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)

def electronicPotential (m : Molecule) (Y : Configuration m) {n : ℕ} (x : Positions n) : ℝ :=
  repulsionSum (fun _ => 1) x - attractionPotential m Y x

theorem electronicPotential_permute (m : Molecule) (Y : Configuration m)
    {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Positions n) :
    electronicPotential m Y (x ∘ p) = electronicPotential m Y x := by
  unfold electronicPotential attractionPotential
  rw [repulsionSum_permute]
  exact congrArg (fun A => repulsionSum (fun _ => 1) x - A)
    (Equiv.sum_comp p (fun i => ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)))

private theorem compactSupport_massDensity {n : ℕ} {f : Positions n → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => ‖f x‖ ^ 2) := hf.norm.mono (by simp)

private theorem integrable_repulsionComponent {n : ℕ} {f : Positions n → ℂ}
    (hcont : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => repulsionSum (fun _ => 1) x * ‖f x‖ ^ 2) := by
  simp only [repulsionSum, one_mul, Finset.sum_mul]
  refine integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => ?_))
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact integrable_weighted_electron_electron i j (hcont.norm.pow 2) (compactSupport_massDensity hc)
  · simpa only [if_neg hij, zero_mul] using integrable_zero (Positions n) ℝ volume

private theorem integrable_attractionTerm (m : Molecule) (Y : Configuration m) {n : ℕ}
    {f : Positions n → ℂ} (hcont : Continuous f) (hc : HasCompactSupport f) (i : Fin n) (a : Fin m.nuclei) :
    Integrable (fun x => (m.charge a : ℝ) * (invDistance (x i) (Y.val a) * ‖f x‖ ^ 2)) :=
  (integrable_weighted_electron_nucleus i (Y.val a) (hcont.norm.pow 2)
    (compactSupport_massDensity hc)).const_mul _

private theorem integrable_attractionComponent (m : Molecule) (Y : Configuration m) {n : ℕ}
    {f : Positions n → ℂ} (hcont : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => attractionPotential m Y x * ‖f x‖ ^ 2) := by
  simp only [attractionPotential, Finset.sum_mul, mul_assoc]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun a _ => integrable_attractionTerm m Y hcont hc i a))

theorem integrable_electronicPotential_spinMassDensity (m : Molecule) (Y : Configuration m)
    {n : ℕ} {ψ : Spinor n} (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    Integrable (fun x => electronicPotential m Y x * spinMassDensity ψ x) := by
  simp only [electronicPotential, spinMassDensity, Finset.mul_sum, sub_mul]
  exact integrable_finset_sum _ (fun s _ => (integrable_repulsionComponent
    (hψ s).1.continuous (hψ s).2).sub (integrable_attractionComponent m Y (hψ s).1.continuous (hψ s).2))

private theorem integral_attractionComponent_eq (m : Molecule) (Y : Configuration m) {n : ℕ}
    {f : Positions n → ℂ} (hcont : Continuous f) (hc : HasCompactSupport f) :
    (∫ x, attractionPotential m Y x * ‖f x‖ ^ 2) =
      ∑ i : Fin n, ∑ a, (m.charge a : ℝ) * ∫ x, invDistance (x i) (Y.val a) * ‖f x‖ ^ 2 := by
  simp only [attractionPotential, Finset.sum_mul, mul_assoc]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun a _ => integrable_attractionTerm m Y hcont hc i a))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finset_sum _ (fun a _ => integrable_attractionTerm m Y hcont hc i a)]
  simp_rw [integral_const_mul]

theorem fragmentEnergyForm_eq_integrated (m : Molecule) (Y : Configuration m) {n : ℕ}
    {ψ : Spinor n} (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    fragmentEnergyForm m Y n ψ = nuclearRepulsion m Y + kineticEnergy ψ +
      ∫ x, electronicPotential m Y x * spinMassDensity ψ x := by
  unfold fragmentEnergyForm electronRepulsionEnergy fragmentElectronNuclearAttraction
  simp only [electronicPotential, spinMassDensity, Finset.mul_sum, sub_mul]
  have hrep (s : Spins n) := integrable_repulsionComponent (hψ s).1.continuous (hψ s).2
  have hatt (s : Spins n) := integrable_attractionComponent m Y (hψ s).1.continuous (hψ s).2
  let f (s : Spins n) (x : Positions n) := repulsionSum (fun _ => 1) x * ‖ψ s x‖ ^ 2 -
    attractionPotential m Y x * ‖ψ s x‖ ^ 2
  change _ = nuclearRepulsion m Y + kineticEnergy ψ + (∫ x, ∑ s, f s x)
  rw [integral_finset_sum _ (f := f) (fun s _ => (hrep s).sub (hatt s))]
  have hcomponent (s : Spins n) : (∫ x, f s x) =
      (∫ x, repulsionSum (fun _ => 1) x * ‖ψ s x‖ ^ 2) -
        ∑ i : Fin n, ∑ a, (m.charge a : ℝ) * ∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2 := by
    dsimp [f]
    rw [integral_sub (hrep s) (hatt s), integral_attractionComponent_eq m Y (hψ s).1.continuous (hψ s).2]
  simp_rw [hcomponent, Finset.sum_sub_distrib]
  ring

/-- The alternating sum scales the electronic quadratic form by its mass
factor. The nuclear repulsion is the common configuration constant. -/
theorem fragmentEnergyForm_separatedSpinor_eq (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B) (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) :
    fragmentEnergyForm m Y (k + 1) (separatedSpinor ψ hu).val - nuclearRepulsion m Y =
      ((k + 1 : ℝ) * (exteriorHeadMultiplicity k : ℝ) ^ 2) *
        (fragmentEnergyForm m Y (k + 1) (separatedProduct ψ.val u) - nuclearRepulsion m Y) := by
  rw [fragmentEnergyForm_eq_integrated m Y (separatedSpinor ψ hu).property.2,
    fragmentEnergyForm_eq_integrated m Y (separatedProduct_smooth_compact ψ.property.2 hu),
    kineticEnergy_separatedSpinor_eq ψ hu hinside houtside,
    integral_weighted_spinMassDensity_separated ψ hu hinside houtside (electronicPotential m Y)
      (electronicPotential_permute m Y)
      (integrable_electronicPotential_spinMassDensity m Y (separatedSpinor ψ hu).property.2)]
  ring

theorem fragmentEnergyForm_real_mul_electronic (m : Molecule) (Y : Configuration m)
    {n : ℕ} {ψ : Spinor n} (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (c : ℝ) :
    fragmentEnergyForm m Y n (fun s x => (c : ℂ) * ψ s x) - nuclearRepulsion m Y =
      c ^ 2 * (fragmentEnergyForm m Y n ψ - nuclearRepulsion m Y) := by
  let f : Spinor n := fun s x => (c : ℂ) * ψ s x
  have hf (s : Spins n) : ContDiff ℝ ∞ (f s) ∧ HasCompactSupport (f s) :=
    ⟨contDiff_const.mul (hψ s).1, (hψ s).2.mul_left⟩
  have hDiff (s : Spins n) := (hψ s).1.differentiable (by simp)
  have hK (x : Positions n) : spinKineticDensity f x = c ^ 2 * spinKineticDensity ψ x := by
    unfold spinKineticDensity
    simp_rw [f, fderiv_const_mul (hDiff _ x), ContinuousLinearMap.smul_apply, smul_eq_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]
  have hM (x : Positions n) : spinMassDensity f x = c ^ 2 * spinMassDensity ψ x := by
    simp only [spinMassDensity, f, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, Finset.mul_sum]
  have hW (x : Positions n) : electronicPotential m Y x * spinMassDensity f x =
      c ^ 2 * (electronicPotential m Y x * spinMassDensity ψ x) := by rw [hM]; ring
  change fragmentEnergyForm m Y n f - nuclearRepulsion m Y = _
  rw [fragmentEnergyForm_eq_integrated m Y hf, fragmentEnergyForm_eq_integrated m Y hψ,
    ← integral_spinKineticDensity_eq_kineticEnergy hf, ← integral_spinKineticDensity_eq_kineticEnergy hψ]
  simp_rw [hK, hW, integral_const_mul]
  ring

/-- After normalization, the separated antisymmetric trial and the raw product
have exactly the same form energy, including nuclear repulsion. -/
theorem fragmentEnergyForm_separatedSpinor_normalized_eq (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B) (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖)
    (hraw : mass (separatedProduct ψ.val u) = 1) (c : ℝ)
    (hc : mass (fun s x => (c : ℂ) * (separatedSpinor ψ hu).val s x) = 1) :
    fragmentEnergyForm m Y (k + 1) (fun s x => (c : ℂ) * (separatedSpinor ψ hu).val s x) =
      fragmentEnergyForm m Y (k + 1) (separatedProduct ψ.val u) := by
  rw [mass_real_mul, mass_separatedSpinor_eq ψ hu hinside houtside, hraw, mul_one] at hc
  have he := fragmentEnergyForm_real_mul_electronic m Y (separatedSpinor ψ hu).property.2 c
  rw [fragmentEnergyForm_separatedSpinor_eq m Y ψ hu hinside houtside, ← mul_assoc, hc, one_mul] at he
  linarith only [he]

/-- A normalized antisymmetric trial realizing the raw separated product energy. -/
theorem exists_separated_trial_energy_eq (m : Molecule) (Y : Configuration m)
    {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1} (hu : testState u) (hψ : mass ψ.val = 1)
    {B : ℝ} (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B)
    (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) (hraw : mass (separatedProduct ψ.val u) = 1) :
    ∃ v : Spinor (k + 1), testState v ∧ fragmentEnergyForm m Y (k + 1) v =
      fragmentEnergyForm m Y (k + 1) (separatedProduct ψ.val u) := by
  obtain ⟨c, _, hc⟩ := separatedSpinor_exists_normalization ψ hu hψ hinside houtside
  exact ⟨_, hc, fragmentEnergyForm_separatedSpinor_normalized_eq m Y ψ hu.2.1 hinside houtside
    hraw c hc.2.2⟩

end Isomerization
