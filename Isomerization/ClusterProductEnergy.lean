import Isomerization.ClusterProduct
import Isomerization.IMSEnergy
import Isomerization.NuclearFragments

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem pairRepulsion_symm {k : ℕ} (q : Fin k → ℝ) (x : Positions k) (i j : Fin k) :
    q i * q j * invDistance (x i) (x j) = q j * q i * invDistance (x j) (x i) := by
  rw [invDistance, invDistance, dist_comm (x i) (x j), mul_comm (q i) (q j)]

private theorem two_mul_repulsionSum {k : ℕ} (q : Fin k → ℝ) (x : Positions k) :
    2 * repulsionSum q x = ∑ i, ∑ j, q i * q j * invDistance (x i) (x j) := by
  let P (i j : Fin k) := q i * q j * invDistance (x i) (x j)
  have hsym (i j : Fin k) : P i j = P j i := pairRepulsion_symm q x i j
  have hop : (∑ i, ∑ j, if j < i then P i j else 0) = repulsionSum q x := by
    rw [Finset.sum_comm]
    unfold repulsionSum
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym j i]
  calc
    _ = repulsionSum q x + repulsionSum q x := two_mul _
    _ = (∑ i, ∑ j, if i < j then P i j else 0) +
        (∑ i, ∑ j, if j < i then P i j else 0) :=
      congrArg (repulsionSum q x + ·) hop.symm
    _ = ∑ i, ∑ j, ((if i < j then P i j else 0) + (if j < i then P i j else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp only [if_pos h, if_neg h.not_gt, add_zero, P]
      · subst j
        simp [P, invDistance]
      · simp only [if_neg h.not_gt, if_pos h, zero_add, P]

private theorem repulsionSum_reindex_partition {k a b : ℕ} (i₁ : Fin a → Fin k)
    (i₂ : Fin b → Fin k) (hs : ∀ f : Fin k → ℝ,
      (∑ i, f i) = (∑ i, f (i₁ i)) + ∑ j, f (i₂ j))
    (q : Fin k → ℝ) (x : Positions k) :
    repulsionSum q x = repulsionSum (q ∘ i₁) (x ∘ i₁) +
        repulsionSum (q ∘ i₂) (x ∘ i₂) +
      ∑ i, ∑ j, q (i₁ i) * q (i₂ j) * invDistance (x (i₁ i)) (x (i₂ j)) := by
  let P (i j : Fin k) := q i * q j * invDistance (x i) (x j)
  have hcross : (∑ j, ∑ i, P (i₂ j) (i₁ i)) = ∑ i, ∑ j, P (i₁ i) (i₂ j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      pairRepulsion_symm q x (i₂ j) (i₁ i)
  have hsplit (i : Fin k) :
      (∑ j, P i j) = (∑ j, P i (i₁ j)) + ∑ j, P i (i₂ j) := hs (P i)
  have hh : (∑ i, ∑ j, P i j) =
      (∑ i, ∑ j, P (i₁ i) (i₁ j)) + (∑ i, ∑ j, P (i₂ i) (i₂ j)) +
        2 * (∑ i, ∑ j, P (i₁ i) (i₂ j)) := by
    rw [hs (fun i => ∑ j, P i j)]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hcross]
    ring
  have h₁ := two_mul_repulsionSum (q ∘ i₁) (x ∘ i₁)
  have h₂ := two_mul_repulsionSum (q ∘ i₂) (x ∘ i₂)
  have h := two_mul_repulsionSum q x
  dsimp only [P] at hh
  simp only [Function.comp_apply] at h₁ h₂
  linarith only [h, h₁, h₂, hh]

private theorem sum_nuclear_two_fragments (m : Molecule) (ν : Fin m.nuclei → Bool)
    (f : Fin m.nuclei → ℝ) : (∑ i, f i) =
      (∑ i : Fin (nuclearFragment m ν false).nuclei, f (nuclearFragmentEmbedding m ν false i)) +
        ∑ i : Fin (nuclearFragment m ν true).nuclei, f (nuclearFragmentEmbedding m ν true i) := by
  have hcompl : (nuclearFragmentIndices m ν false)ᶜ = nuclearFragmentIndices m ν true := by
    ext i
    simp only [Finset.mem_compl, mem_nuclearFragmentIndices]
    cases ν i <;> simp
  simp only [sum_nuclearFragment_embedding, ← hcompl]
  exact (Finset.sum_add_sum_compl (nuclearFragmentIndices m ν false) f).symm

private def nuclearAttractionAt (m : Molecule) (Y : Configuration m) (z : Spatial) : ℝ :=
  ∑ a, (m.charge a : ℝ) * invDistance z (Y.val a)

private theorem nuclearAttractionAt_nonneg (m : Molecule) (Y : Configuration m) (z : Spatial) :
    0 ≤ nuclearAttractionAt m Y z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr dist_nonneg)

private theorem nuclearAttractionAt_split (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (z : Spatial) :
    nuclearAttractionAt m Y z =
      nuclearAttractionAt (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) z +
      nuclearAttractionAt (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) z :=
  sum_nuclear_two_fragments m ν (fun i => (m.charge i : ℝ) * invDistance z (Y.val i))

/-- Repulsion between the nuclei in the two fragments. -/
def nuclearFragmentCrossRepulsion (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) : ℝ :=
  ∑ i : Fin (nuclearFragment m ν false).nuclei, ∑ j : Fin (nuclearFragment m ν true).nuclei,
    (m.charge (nuclearFragmentEmbedding m ν false i) : ℝ) *
      m.charge (nuclearFragmentEmbedding m ν true j) *
      invDistance (Y.val (nuclearFragmentEmbedding m ν false i))
        (Y.val (nuclearFragmentEmbedding m ν true j))

theorem nuclearRepulsion_split_two_fragments (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) :
    nuclearRepulsion m Y =
      nuclearRepulsion (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) +
      nuclearRepulsion (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) +
      nuclearFragmentCrossRepulsion m Y ν :=
  repulsionSum_reindex_partition (nuclearFragmentEmbedding m ν false)
    (nuclearFragmentEmbedding m ν true) (sum_nuclear_two_fragments m ν)
      (fun i => (m.charge i : ℝ)) Y.val

/-- The part of the Coulomb potential connecting different fragments. -/
def clusterCrossCoulomb (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {a b : ℕ} (x : Positions a) (y : Positions b) : ℝ :=
  nuclearFragmentCrossRepulsion m Y ν + (∑ i, ∑ j, invDistance (x i) (y j)) -
    (∑ i, nuclearAttractionAt (nuclearFragment m ν true)
      (nuclearFragmentConfiguration m Y ν true) (x i)) -
    (∑ j, nuclearAttractionAt (nuclearFragment m ν false)
      (nuclearFragmentConfiguration m Y ν false) (y j))

private theorem electronic_repulsion_split (S : Finset (Fin n)) (x : Positions S.card)
    (y : Positions (n - S.card)) :
    repulsionSum (fun _ => 1) ((electronicClusterFinSplit S).symm (x, y)) =
      repulsionSum (fun _ => 1) x + repulsionSum (fun _ => 1) y +
        ∑ i, ∑ j, invDistance (x i) (y j) := by
  let z := (electronicClusterFinSplit S).symm (x, y)
  let i₁ (i : Fin S.card) : Fin n := (clusterInsideIndex S).symm i
  let i₂ (i : Fin (n - S.card)) : Fin n := (clusterOutsideIndex S).symm i
  have hx : z ∘ i₁ = x := by
    funext i
    simp only [Function.comp_apply, z, i₁, electronicClusterFinSplit_symm_inside,
      Equiv.apply_symm_apply]
  have hy : z ∘ i₂ = y := by
    funext i
    simp only [Function.comp_apply, z, i₂, electronicClusterFinSplit_symm_outside,
      Equiv.apply_symm_apply]
  have h := repulsionSum_reindex_partition i₁ i₂ (sum_clusterLabels S) (fun _ => 1) z
  rw [hx, hy] at h
  simpa only [i₁, i₂, z, Function.comp_def, one_mul,
    electronicClusterFinSplit_symm_inside, electronicClusterFinSplit_symm_outside,
    Equiv.apply_symm_apply] using h

/-- The full multiplication potential is the two local potentials plus
the exact interfragment Coulomb terms. -/
theorem clusterCoulombPotential_split (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (x : Positions S.card)
    (y : Positions (n - S.card)) :
    nuclearRepulsion m Y + fragmentElectronicPotential m Y
        ((electronicClusterFinSplit S).symm (x, y)) =
      (nuclearRepulsion (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) +
        fragmentElectronicPotential (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) x) +
      (nuclearRepulsion (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) +
        fragmentElectronicPotential (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) y) +
      clusterCrossCoulomb m Y ν x y := by
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  let z := (electronicClusterFinSplit S).symm (x, y)
  have hA : (∑ i, nuclearAttractionAt m Y (z i)) =
      ((∑ i, nuclearAttractionAt m₁ Y₁ (x i)) + ∑ i, nuclearAttractionAt m₂ Y₂ (x i)) +
      ((∑ j, nuclearAttractionAt m₁ Y₁ (y j)) + ∑ j, nuclearAttractionAt m₂ Y₂ (y j)) := by
    rw [sum_clusterLabels S]
    simp only [z, electronicClusterFinSplit_symm_inside, electronicClusterFinSplit_symm_outside,
      Equiv.apply_symm_apply, nuclearAttractionAt_split m Y ν, Finset.sum_add_distrib, m₁, m₂, Y₁, Y₂]
  change nuclearRepulsion m Y +
      (repulsionSum (fun _ => 1) z - ∑ i, nuclearAttractionAt m Y (z i)) =
    (nuclearRepulsion m₁ Y₁ + (repulsionSum (fun _ => 1) x -
      ∑ i, nuclearAttractionAt m₁ Y₁ (x i))) +
    (nuclearRepulsion m₂ Y₂ + (repulsionSum (fun _ => 1) y -
      ∑ j, nuclearAttractionAt m₂ Y₂ (y j))) + clusterCrossCoulomb m Y ν x y
  rw [nuclearRepulsion_split_two_fragments m Y ν, hA,
    show repulsionSum (fun _ => 1) z = repulsionSum (fun _ => 1) x +
      repulsionSum (fun _ => 1) y + ∑ i, ∑ j, invDistance (x i) (y j)
      from electronic_repulsion_split S x y]
  simp only [clusterCrossCoulomb, m₁, m₂, Y₁, Y₂]
  ring

private theorem weightedCrossRepulsion_le {a b : ℕ} (q : Fin a → ℝ) (p : Fin b → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hp : ∀ j, 0 ≤ p j) (x : Positions a) (y : Positions b)
    {d : ℝ} (hd : 0 < d) (hxy : ∀ i j, d ≤ dist (x i) (y j)) :
    (∑ i, ∑ j, q i * p j * invDistance (x i) (y j)) ≤
      (∑ i, q i) * (∑ j, p j) / d := by
  calc
    _ ≤ ∑ i, ∑ j, q i * p j * d⁻¹ := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (inv_anti₀ hd (hxy i j)) (mul_nonneg (hq i) (hp j))
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]

theorem clusterCrossCoulomb_le (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {a b : ℕ} (x : Positions a) (y : Positions b) {d : ℝ} (hd : 0 < d)
    (hN : ∀ i j, ν i = false → ν j = true → d ≤ dist (Y.val i) (Y.val j))
    (hxy : ∀ i j, d ≤ dist (x i) (y j)) :
    clusterCrossCoulomb m Y ν x y ≤
      ((a : ℝ) * b + ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons) / d := by
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  have hNu : nuclearFragmentCrossRepulsion m Y ν ≤ (m₁.electrons : ℝ) * m₂.electrons / d := by
    have h := weightedCrossRepulsion_le (fun i => (m₁.charge i : ℝ)) (fun j => (m₂.charge j : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) Y₁.val Y₂.val hd
      (fun i j => hN _ _ (nuclearFragmentEmbedding_label m ν false i)
        (nuclearFragmentEmbedding_label m ν true j))
    simpa only [Molecule.electrons, Nat.cast_sum, nuclearFragmentCrossRepulsion,
      m₁, m₂, Y₁, Y₂, nuclearFragment_charge, nuclearFragmentConfiguration_apply] using h
  have hEl : (∑ i, ∑ j, invDistance (x i) (y j)) ≤ (a : ℝ) * b / d := by
    simpa only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      using weightedCrossRepulsion_le (fun _ : Fin a => 1) (fun _ : Fin b => 1)
        (fun _ => zero_le_one) (fun _ => zero_le_one) x y hd hxy
  have h₁ : 0 ≤ ∑ i, nuclearAttractionAt m₂ Y₂ (x i) :=
    Finset.sum_nonneg fun _ _ => nuclearAttractionAt_nonneg m₂ Y₂ _
  have h₂ : 0 ≤ ∑ j, nuclearAttractionAt m₁ Y₁ (y j) :=
    Finset.sum_nonneg fun _ _ => nuclearAttractionAt_nonneg m₁ Y₁ _
  unfold clusterCrossCoulomb
  rw [add_div]
  linarith only [hNu, hEl, h₁, h₂]

private def clusterCrossDensity (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (S : Finset (Fin n)) (ψ : Spinor S.card) (u : Spinor (n - S.card))
    (s : Spins S.card) (t : Spins (n - S.card))
    (p : Positions S.card × Positions (n - S.card)) : ℝ :=
  clusterCrossCoulomb m Y ν p.1 p.2 * (‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2)

private theorem clusterProduct_formDensity_split (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n))
    (ψ : Spinor S.card) (u : Spinor (n - S.card))
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (hu : ∀ t, Differentiable ℝ (u t))
    (s : Spins S.card) (t : Spins (n - S.card)) (x : Positions S.card)
    (y : Positions (n - S.card)) :
    fragmentFormDensity m Y (clusterProduct S ψ u)
        ((electronicClusterSpinSplit S).symm (s, t)) ((electronicClusterFinSplit S).symm (x, y)) =
      fragmentFormDensity (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
          ψ s x * ‖u t y‖ ^ 2 +
      ‖ψ s x‖ ^ 2 * fragmentFormDensity (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) u t y +
      clusterCrossDensity m Y ν S ψ u s t (x, y) := by
  let p := (electronicClusterFinSplit S).symm (x, y)
  let z := (electronicClusterSpinSplit S).symm (s, t)
  have hT :
      (∑ i, ∑ j, ‖fderiv ℝ (clusterProduct S ψ u z) p (coordinateDirection i j)‖ ^ 2) =
      (∑ i, ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2) * ‖u t y‖ ^ 2 +
      ‖ψ s x‖ ^ 2 * (∑ i, ∑ j, ‖fderiv ℝ (u t) y (coordinateDirection i j)‖ ^ 2) := by
    rw [sum_clusterLabels S]
    dsimp only [z, p]
    simp_rw [clusterProduct_fderiv_inside S ψ u hψ hu s t x y,
      clusterProduct_fderiv_outside S ψ u hψ hu s t x y, norm_mul, mul_pow]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  unfold fragmentFormDensity
  rw [hT, clusterProduct_split_apply, norm_mul, mul_pow, clusterCoulombPotential_split m Y ν S x y]
  unfold clusterCrossDensity
  ring

private theorem clusterCrossDensity_integrable (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n))
    (ψ : Spinor S.card) (u : Spinor (n - S.card))
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t))
    (s : Spins S.card) (t : Spins (n - S.card)) :
    Integrable (clusterCrossDensity m Y ν S ψ u s t) := by
  let F := fragmentFormDensity m Y (clusterProduct S ψ u) ((electronicClusterSpinSplit S).symm (s, t))
  let A (x : Positions S.card) := fragmentFormDensity (nuclearFragment m ν false)
    (nuclearFragmentConfiguration m Y ν false) ψ s x
  let B (y : Positions (n - S.card)) := fragmentFormDensity (nuclearFragment m ν true)
    (nuclearFragmentConfiguration m Y ν true) u t y
  have hF := (integrable_electronicClusterFinSplit_iff S F).mpr
    (fragmentFormDensity_integrable m Y _ (clusterProduct_smooth_compact S hψ hu) _)
  have hA : Integrable (fun p : Positions S.card × Positions (n - S.card) =>
      A p.1 * ‖u t p.2‖ ^ 2) :=
    (fragmentFormDensity_integrable _ _ ψ hψ s).mul_prod
      (continuous_compact_mass_integrable (hu t).1.continuous (hu t).2)
  have hB : Integrable (fun p : Positions S.card × Positions (n - S.card) =>
      ‖ψ s p.1‖ ^ 2 * B p.2) :=
    (continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2).mul_prod
      (fragmentFormDensity_integrable _ _ u hu t)
  refine (hF.sub (hA.add hB)).congr (Filter.Eventually.of_forall fun p => ?_)
  change F ((electronicClusterFinSplit S).symm p) -
    (A p.1 * ‖u t p.2‖ ^ 2 + ‖ψ s p.1‖ ^ 2 * B p.2) = _
  have he := clusterProduct_formDensity_split m Y ν S ψ u
    (fun a => (hψ a).1.differentiable (by simp)) (fun b => (hu b).1.differentiable (by simp))
    s t p.1 p.2
  change F ((electronicClusterFinSplit S).symm p) =
    A p.1 * ‖u t p.2‖ ^ 2 + ‖ψ s p.1‖ ^ 2 * B p.2 +
      clusterCrossDensity m Y ν S ψ u s t p at he
  rw [he, add_sub_cancel_left]

/-- The interfragment Coulomb expectation of the unprojected product. -/
def clusterCrossFormExpectation (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (S : Finset (Fin n)) (ψ : Spinor S.card) (u : Spinor (n - S.card)) : ℝ :=
  ∑ s, ∑ t, ∫ p, clusterCrossDensity m Y ν S ψ u s t p

private theorem sum_integral_clusterSplit (S : Finset (Fin n)) (F : Spins n → Positions n → ℝ) :
    (∑ s, ∫ z, F s z) = ∑ s : Spins S.card, ∑ t : Spins (n - S.card),
      ∫ p : Positions S.card × Positions (n - S.card),
        F ((electronicClusterSpinSplit S).symm (s, t)) ((electronicClusterFinSplit S).symm p) := by
  let e := electronicClusterSpinSplit S
  let e' := electronicClusterFinSplit S
  calc
    _ = ∑ p : Spins S.card × Spins (n - S.card), ∫ z, F (e.symm p) z :=
      (Equiv.sum_comp e.symm (fun s => ∫ z, F s z)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      exact ((measurePreserving_electronicClusterFinSplit S).symm.integral_comp
        e'.symm.measurableEmbedding (F (e.symm (s, t)))).symm

/-- Exact raw two-fragment Coulomb form, for arbitrary masses and occupations. -/
theorem unnormalizedFragmentEnergyForm_clusterProduct (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (ψ : Spinor S.card)
    (u : Spinor (n - S.card))
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t)) :
    unnormalizedFragmentEnergyForm m Y n (clusterProduct S ψ u) =
      unnormalizedFragmentEnergyForm (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) S.card ψ * mass u +
        mass ψ * unnormalizedFragmentEnergyForm (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) (n - S.card) u +
      clusterCrossFormExpectation m Y ν S ψ u := by
  let F := fragmentFormDensity m Y (clusterProduct S ψ u)
  let A := fragmentFormDensity (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) ψ
  let B := fragmentFormDensity (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) u
  have hpart (s : Spins S.card) (t : Spins (n - S.card)) :
      (∫ p : Positions S.card × Positions (n - S.card),
        F ((electronicClusterSpinSplit S).symm (s, t)) ((electronicClusterFinSplit S).symm p)) =
      (∫ x, A s x) * (∫ y, ‖u t y‖ ^ 2) + (∫ x, ‖ψ s x‖ ^ 2) * (∫ y, B t y) +
        ∫ p, clusterCrossDensity m Y ν S ψ u s t p := by
    let L (p : Positions S.card × Positions (n - S.card)) := A s p.1 * ‖u t p.2‖ ^ 2
    let R (p : Positions S.card × Positions (n - S.card)) := ‖ψ s p.1‖ ^ 2 * B t p.2
    let C := clusterCrossDensity m Y ν S ψ u s t
    have hL : Integrable L := (fragmentFormDensity_integrable _ _ ψ hψ s).mul_prod
      (continuous_compact_mass_integrable (hu t).1.continuous (hu t).2)
    have hR : Integrable R := (continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2).mul_prod
      (fragmentFormDensity_integrable _ _ u hu t)
    have hC : Integrable C := clusterCrossDensity_integrable m Y ν S ψ u hψ hu s t
    have hL' : (∫ p, L p) = (∫ x, A s x) * ∫ y, ‖u t y‖ ^ 2 :=
      integral_prod_mul (A s) (fun y => ‖u t y‖ ^ 2)
    have hR' : (∫ p, R p) = (∫ x, ‖ψ s x‖ ^ 2) * ∫ y, B t y :=
      integral_prod_mul (fun x => ‖ψ s x‖ ^ 2) (B t)
    calc
      _ = ∫ p, (L + R + C) p := integral_congr_ae (Filter.Eventually.of_forall fun p =>
        clusterProduct_formDensity_split m Y ν S ψ u
          (fun a => (hψ a).1.differentiable (by simp)) (fun b => (hu b).1.differentiable (by simp))
          s t p.1 p.2)
      _ = (∫ p, (L + R) p) + ∫ p, C p := integral_add (hL.add hR) hC
      _ = (∫ p, L p) + (∫ p, R p) + ∫ p, C p :=
        congrArg (· + ∫ p, C p) (integral_add hL hR)
      _ = _ := by rw [hL', hR']
  rw [unnormalizedFragmentEnergyForm_eq_integral_density m Y _ (clusterProduct_smooth_compact S hψ hu),
    unnormalizedFragmentEnergyForm_eq_integral_density _ _ ψ hψ,
    unnormalizedFragmentEnergyForm_eq_integral_density _ _ u hu]
  change (∑ s, ∫ z, F s z) = (∑ s, ∫ x, A s x) * mass u +
    mass ψ * (∑ t, ∫ y, B t y) + clusterCrossFormExpectation m Y ν S ψ u
  rw [sum_integral_clusterSplit S]
  simp_rw [hpart]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    clusterCrossFormExpectation, mass]

private theorem clusterCrossFormExpectation_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n))
    (ψ : Spinor S.card) (u : Spinor (n - S.card))
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t))
    {A₁ A₂ : Set Spatial} {d : ℝ} (hd : 0 < d)
    (hN : ∀ i j, ν i = false → ν j = true → d ≤ dist (Y.val i) (Y.val j))
    (hsep : ∀ x ∈ A₁, ∀ y ∈ A₂, d ≤ dist x y)
    (hA₁ : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A₁)
    (hA₂ : ∀ t y, u t y ≠ 0 → ∀ j, y j ∈ A₂) :
    clusterCrossFormExpectation m Y ν S ψ u ≤
      (((S.card : ℝ) * (n - S.card : ℕ) + ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons) / d) * (mass ψ * mass u) := by
  let D : ℝ := ((S.card : ℝ) * (n - S.card : ℕ) +
    ((nuclearFragment m ν false).electrons : ℝ) * (nuclearFragment m ν true).electrons) / d
  have hst (s : Spins S.card) (t : Spins (n - S.card)) :
      (∫ p, clusterCrossDensity m Y ν S ψ u s t p) ≤
        D * ((∫ x, ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2) := by
    let W (p : Positions S.card × Positions (n - S.card)) := ‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2
    have hW : Integrable W := (continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2).mul_prod
      (continuous_compact_mass_integrable (hu t).1.continuous (hu t).2)
    have hW' : (∫ p, W p) = (∫ x, ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2 :=
      integral_prod_mul (fun x => ‖ψ s x‖ ^ 2) (fun y => ‖u t y‖ ^ 2)
    rw [← hW', ← integral_const_mul]
    refine integral_mono (clusterCrossDensity_integrable m Y ν S ψ u hψ hu s t)
      (hW.const_mul D) fun p => ?_
    change clusterCrossCoulomb m Y ν p.1 p.2 * W p ≤ D * W p
    by_cases h₁ : ψ s p.1 = 0
    · simp [W, h₁]
    by_cases h₂ : u t p.2 = 0
    · simp [W, h₂]
    exact mul_le_mul_of_nonneg_right
      (clusterCrossCoulomb_le m Y ν p.1 p.2 hd hN
        (fun i j => hsep _ (hA₁ s p.1 h₁ i) _ (hA₂ t p.2 h₂ j))) (by positivity)
  change (∑ s, ∑ t, ∫ p, clusterCrossDensity m Y ν S ψ u s t p) ≤ D * (mass ψ * mass u)
  calc
    _ ≤ ∑ s, ∑ t, D * ((∫ x, ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hst s t
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, mass]

/-- The raw product energy from separated electronic supports and nuclear fragments. -/
theorem unnormalizedFragmentEnergyForm_clusterProduct_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (ψ : Spinor S.card)
    (u : Spinor (n - S.card))
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t))
    {A₁ A₂ : Set Spatial} {d : ℝ} (hd : 0 < d)
    (hN : ∀ i j, ν i = false → ν j = true → d ≤ dist (Y.val i) (Y.val j))
    (hsep : ∀ x ∈ A₁, ∀ y ∈ A₂, d ≤ dist x y)
    (hA₁ : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A₁)
    (hA₂ : ∀ t y, u t y ≠ 0 → ∀ j, y j ∈ A₂) :
    unnormalizedFragmentEnergyForm m Y n (clusterProduct S ψ u) ≤
      unnormalizedFragmentEnergyForm (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) S.card ψ * mass u +
        mass ψ * unnormalizedFragmentEnergyForm (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) (n - S.card) u +
      (((S.card : ℝ) * (n - S.card : ℕ) + ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons) / d) * (mass ψ * mass u) := by
  rw [unnormalizedFragmentEnergyForm_clusterProduct m Y ν S ψ u hψ hu]
  exact add_le_add_left (clusterCrossFormExpectation_le m Y ν S ψ u hψ hu hd hN hsep hA₁ hA₂) _

/-- The upper bound for a normalized product trial with arbitrary separated support sets. -/
theorem fragmentEnergyForm_clusterProduct_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (ψ : Spinor S.card)
    (u : Spinor (n - S.card))
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t))
    (hmψ : mass ψ = 1) (hmu : mass u = 1)
    {A₁ A₂ : Set Spatial} {d : ℝ} (hd : 0 < d)
    (hN : ∀ i j, ν i = false → ν j = true → d ≤ dist (Y.val i) (Y.val j))
    (hsep : ∀ x ∈ A₁, ∀ y ∈ A₂, d ≤ dist x y)
    (hA₁ : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ A₁)
    (hA₂ : ∀ t y, u t y ≠ 0 → ∀ j, y j ∈ A₂) :
    fragmentEnergyForm m Y n (clusterProduct S ψ u) ≤
      fragmentEnergyForm (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
          S.card ψ +
        fragmentEnergyForm (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true)
          (n - S.card) u +
      ((S.card : ℝ) * (n - S.card : ℕ) + ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons) / d := by
  have h := unnormalizedFragmentEnergyForm_clusterProduct_le m Y ν S ψ u hψ hu hd hN hsep hA₁ hA₂
  simpa only [unnormalizedFragmentEnergyForm, fragmentEnergyForm, mass_clusterProduct,
    hmψ, hmu, mul_one, one_mul, add_sub_assoc] using h

end Isomerization
