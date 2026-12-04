import Isomerization.ClusterSpinSlice
import Isomerization.CoulombLowerBound

open MeasureTheory Set Metric
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The product of two spinors on the selected electrons and their complement. -/
def clusterProduct (S : Finset (Fin n)) (ψ : Spinor S.card) (u : Spinor (n - S.card)) : Spinor n :=
  fun s z =>
    ψ (electronicClusterSpinSplit S s).1 (electronicClusterFinSplit S z).1 *
      u (electronicClusterSpinSplit S s).2 (electronicClusterFinSplit S z).2

theorem clusterProduct_split_apply (S : Finset (Fin n)) (ψ : Spinor S.card)
    (u : Spinor (n - S.card)) (s : Spins S.card) (t : Spins (n - S.card))
    (x : Positions S.card) (y : Positions (n - S.card)) :
    clusterProduct S ψ u ((electronicClusterSpinSplit S).symm (s, t))
      ((electronicClusterFinSplit S).symm (x, y)) = ψ s x * u t y := by
  simp only [clusterProduct, Equiv.apply_symm_apply, MeasurableEquiv.apply_symm_apply]

private theorem sum_clusterSpins (S : Finset (Fin n)) (f : Spins n → ℝ) :
    (∑ z, f z) = ∑ s : Spins S.card, ∑ t : Spins (n - S.card),
      f ((electronicClusterSpinSplit S).symm (s, t)) := by
  let e := electronicClusterSpinSplit S
  calc
    _ = ∑ p : Spins S.card × Spins (n - S.card), f (e.symm p) :=
      (Equiv.sum_comp e.symm f).symm
    _ = _ := Fintype.sum_prod_type (fun p : Spins S.card × Spins (n - S.card) => f (e.symm p))

private theorem integral_cluster_factor (S : Finset (Fin n)) (f : Positions n → ℝ)
    (A : Positions S.card → ℝ) (B : Positions (n - S.card) → ℝ)
    (h : ∀ x y, f ((electronicClusterFinSplit S).symm (x, y)) = A x * B y) :
    (∫ z, f z) = (∫ x, A x) * ∫ y, B y := by
  let e := electronicClusterFinSplit S
  calc
    _ = ∫ p : Positions S.card × Positions (n - S.card), f (e.symm p) :=
      ((measurePreserving_electronicClusterFinSplit S).symm.integral_comp
        e.symm.measurableEmbedding f).symm
    _ = ∫ p : Positions S.card × Positions (n - S.card), A p.1 * B p.2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => h p.1 p.2)
    _ = _ := integral_prod_mul A B

private theorem sum_cluster_factor (S : Finset (Fin n)) (A : Spins S.card → ℝ)
    (B : Spins (n - S.card) → ℝ) :
    (∑ s, ∑ t, A s * B t) = (∑ s, A s) * ∑ t, B t := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The total L² mass of a cluster product is the product of the masses. -/
theorem mass_clusterProduct (S : Finset (Fin n)) (ψ : Spinor S.card) (u : Spinor (n - S.card)) :
    mass (clusterProduct S ψ u) = mass ψ * mass u := by
  unfold mass
  rw [sum_clusterSpins S]
  have h (s : Spins S.card) (t : Spins (n - S.card)) :
      (∫ z, ‖clusterProduct S ψ u ((electronicClusterSpinSplit S).symm (s, t)) z‖ ^ 2) =
        (∫ x, ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2 := by
    apply integral_cluster_factor
    intro x y
    rw [clusterProduct_split_apply, norm_mul, mul_pow]
  simp_rw [h]
  exact sum_cluster_factor S _ _

private def clusterProjection {k : ℕ} (label : Fin k → Fin n) :
    Positions n →L[ℝ] Positions k :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (label i)

private def insideLabel (S : Finset (Fin n)) (i : Fin S.card) : Fin n :=
  ((clusterInsideIndex S).symm i : S)

private def outsideLabel (S : Finset (Fin n)) (i : Fin (n - S.card)) : Fin n :=
  ((clusterOutsideIndex S).symm i : {j : Fin n // j ∉ S})

private def clusterInsideProjection (S : Finset (Fin n)) : Positions n →L[ℝ] Positions S.card :=
  clusterProjection (insideLabel S)

private def clusterOutsideProjection (S : Finset (Fin n)) :
    Positions n →L[ℝ] Positions (n - S.card) :=
  clusterProjection (outsideLabel S)

private theorem clusterInsideProjection_eq (S : Finset (Fin n)) (x : Positions n) :
    clusterInsideProjection S x = (electronicClusterFinSplit S x).1 := by
  funext i
  have h := electronicClusterFinSplit_left S x ((clusterInsideIndex S).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

private theorem clusterOutsideProjection_eq (S : Finset (Fin n)) (x : Positions n) :
    clusterOutsideProjection S x = (electronicClusterFinSplit S x).2 := by
  funext i
  have h := electronicClusterFinSplit_right S x ((clusterOutsideIndex S).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Smooth compactly supported factors give a smooth compactly supported
cluster product before the full fermionic projection. -/
theorem clusterProduct_smooth_compact (S : Finset (Fin n)) {ψ : Spinor S.card}
    {u : Spinor (n - S.card)}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t))
    (z : Spins n) : ContDiff ℝ ∞ (clusterProduct S ψ u z) ∧
      HasCompactSupport (clusterProduct S ψ u z) := by
  let s := (electronicClusterSpinSplit S z).1
  let t := (electronicClusterSpinSplit S z).2
  refine ⟨?_, ?_⟩
  · have h : clusterProduct S ψ u z = fun x =>
        ψ s (clusterInsideProjection S x) * u t (clusterOutsideProjection S x) := by
      funext x
      simp only [clusterProduct, clusterInsideProjection_eq, clusterOutsideProjection_eq, s, t]
    rw [h]
    exact ((hψ s).1.comp (clusterInsideProjection S).contDiff).mul
      ((hu t).1.comp (clusterOutsideProjection S).contDiff)
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hψ s).2.isBounded
    obtain ⟨T, hT⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hu t).2.isBounded
    let C := max 0 (max R T)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 C) ?_
    intro x hx
    let p := electronicClusterFinSplit S x
    change ψ s p.1 * u t p.2 ≠ 0 at hx
    have hleft := mem_closedBall_zero_iff.mp (hR (subset_tsupport (ψ s)
      (show ψ s p.1 ≠ 0 from fun h => hx (by rw [h, zero_mul]))))
    have hright := mem_closedBall_zero_iff.mp (hT (subset_tsupport (u t)
      (show u t p.2 ≠ 0 from fun h => hx (by rw [h, mul_zero]))))
    refine mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg (le_max_left 0 (max R T))).mpr ?_)
    intro i
    by_cases hi : i ∈ S
    · have hb := norm_le_pi_norm p.1 (clusterInsideIndex S ⟨i, hi⟩)
      change ‖(electronicClusterFinSplit S x).1 (clusterInsideIndex S ⟨i, hi⟩)‖ ≤ ‖p.1‖ at hb
      rw [electronicClusterFinSplit_left] at hb
      exact (hb.trans hleft).trans ((le_max_left R T).trans (le_max_right 0 _))
    · have hb := norm_le_pi_norm p.2 (clusterOutsideIndex S ⟨i, hi⟩)
      change ‖(electronicClusterFinSplit S x).2 (clusterOutsideIndex S ⟨i, hi⟩)‖ ≤ ‖p.2‖ at hb
      rw [electronicClusterFinSplit_right] at hb
      exact (hb.trans hright).trans ((le_max_right R T).trans (le_max_right 0 _))

private theorem clusterProjection_coordinate {k : ℕ} (label : Fin k → Fin n)
    (hlabel : Function.Injective label) (i : Fin k) (j : Fin 3) :
    clusterProjection label (coordinateDirection (label i) j) = coordinateDirection i j := by
  funext l
  change coordinateDirection (label i) j (label l) = coordinateDirection i j l
  by_cases h : l = i
  · subst l
    simp [coordinateDirection]
  · unfold coordinateDirection
    rw [Pi.single_eq_of_ne (fun he => h (hlabel he)), Pi.single_eq_of_ne h]

private theorem clusterProjection_coordinate_zero {k : ℕ} (label : Fin k → Fin n)
    (i : Fin n) (j : Fin 3) (hlabel : ∀ l, label l ≠ i) :
    clusterProjection label (coordinateDirection i j) = 0 := by
  funext l
  change coordinateDirection i j (label l) = (0 : Spatial)
  simp [coordinateDirection, hlabel l]

private theorem clusterLabel_ne (S : Finset (Fin n)) (i : Fin S.card)
    (j : Fin (n - S.card)) : insideLabel S i ≠ outsideLabel S j := by
  intro h
  have hi : insideLabel S i ∈ S := ((clusterInsideIndex S).symm i).property
  rw [h] at hi
  exact ((clusterOutsideIndex S).symm j).property hi

private theorem clusterProduct_fderiv (S : Finset (Fin n)) (ψ : Spinor S.card)
    (u : Spinor (n - S.card)) (hψ : ∀ s, Differentiable ℝ (ψ s))
    (hu : ∀ t, Differentiable ℝ (u t)) (z : Spins n) (x v : Positions n) :
    fderiv ℝ (clusterProduct S ψ u z) x v =
      ψ (electronicClusterSpinSplit S z).1 (clusterInsideProjection S x) *
        fderiv ℝ (u (electronicClusterSpinSplit S z).2) (clusterOutsideProjection S x)
          (clusterOutsideProjection S v) +
      u (electronicClusterSpinSplit S z).2 (clusterOutsideProjection S x) *
        fderiv ℝ (ψ (electronicClusterSpinSplit S z).1) (clusterInsideProjection S x)
          (clusterInsideProjection S v) := by
  let P := clusterInsideProjection S
  let Q := clusterOutsideProjection S
  let s := (electronicClusterSpinSplit S z).1
  let t := (electronicClusterSpinSplit S z).2
  have hP := ((hψ s (P x)).hasFDerivAt.comp x P.hasFDerivAt)
  have hQ := ((hu t (Q x)).hasFDerivAt.comp x Q.hasFDerivAt)
  have hd := congrArg (fun L : Positions n →L[ℝ] ℂ => L v) (hP.fun_mul hQ).fderiv
  simpa only [Function.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, P, Q, s, t, clusterProduct,
    clusterInsideProjection_eq, clusterOutsideProjection_eq] using hd

theorem clusterProduct_fderiv_inside (S : Finset (Fin n)) (ψ : Spinor S.card)
    (u : Spinor (n - S.card)) (hψ : ∀ s, Differentiable ℝ (ψ s))
    (hu : ∀ t, Differentiable ℝ (u t)) (s : Spins S.card) (t : Spins (n - S.card))
    (x : Positions S.card) (y : Positions (n - S.card)) (i : Fin S.card) (j : Fin 3) :
    fderiv ℝ (clusterProduct S ψ u ((electronicClusterSpinSplit S).symm (s, t)))
        ((electronicClusterFinSplit S).symm (x, y))
        (coordinateDirection ((clusterInsideIndex S).symm i : Fin n) j) =
      fderiv ℝ (ψ s) x (coordinateDirection i j) * u t y := by
  have hP : clusterInsideProjection S (coordinateDirection (insideLabel S i) j) =
      coordinateDirection i j :=
    clusterProjection_coordinate (insideLabel S)
      (fun _ _ h => (clusterInsideIndex S).symm.injective (Subtype.ext h)) i j
  have hQ : clusterOutsideProjection S (coordinateDirection (insideLabel S i) j) = 0 :=
    clusterProjection_coordinate_zero (outsideLabel S) (insideLabel S i) j
      (fun l => (clusterLabel_ne S i l).symm)
  change fderiv ℝ (clusterProduct S ψ u ((electronicClusterSpinSplit S).symm (s, t)))
    ((electronicClusterFinSplit S).symm (x, y)) (coordinateDirection (insideLabel S i) j) = _
  rw [clusterProduct_fderiv S ψ u hψ hu, hP, hQ]
  simp only [Equiv.apply_symm_apply, clusterInsideProjection_eq, clusterOutsideProjection_eq,
    MeasurableEquiv.apply_symm_apply, map_zero, mul_zero, zero_add, mul_comm]

theorem clusterProduct_fderiv_outside (S : Finset (Fin n)) (ψ : Spinor S.card)
    (u : Spinor (n - S.card)) (hψ : ∀ s, Differentiable ℝ (ψ s))
    (hu : ∀ t, Differentiable ℝ (u t)) (s : Spins S.card) (t : Spins (n - S.card))
    (x : Positions S.card) (y : Positions (n - S.card)) (i : Fin (n - S.card)) (j : Fin 3) :
    fderiv ℝ (clusterProduct S ψ u ((electronicClusterSpinSplit S).symm (s, t)))
        ((electronicClusterFinSplit S).symm (x, y))
        (coordinateDirection ((clusterOutsideIndex S).symm i : Fin n) j) =
      ψ s x * fderiv ℝ (u t) y (coordinateDirection i j) := by
  have hP : clusterInsideProjection S (coordinateDirection (outsideLabel S i) j) = 0 :=
    clusterProjection_coordinate_zero (insideLabel S) (outsideLabel S i) j
      (fun l => clusterLabel_ne S l i)
  have hQ : clusterOutsideProjection S (coordinateDirection (outsideLabel S i) j) =
      coordinateDirection i j :=
    clusterProjection_coordinate (outsideLabel S)
      (fun _ _ h => (clusterOutsideIndex S).symm.injective (Subtype.ext h)) i j
  change fderiv ℝ (clusterProduct S ψ u ((electronicClusterSpinSplit S).symm (s, t)))
    ((electronicClusterFinSplit S).symm (x, y)) (coordinateDirection (outsideLabel S i) j) = _
  rw [clusterProduct_fderiv S ψ u hψ hu, hP, hQ]
  simp only [Equiv.apply_symm_apply, clusterInsideProjection_eq, clusterOutsideProjection_eq,
    MeasurableEquiv.apply_symm_apply, map_zero, mul_zero, add_zero]

/-- A finite sum over electronic labels splits into the two ordered clusters. -/
theorem sum_clusterLabels (S : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i, f i) =
      (∑ i : Fin S.card, f ((clusterInsideIndex S).symm i)) +
        ∑ i : Fin (n - S.card), f ((clusterOutsideIndex S).symm i) := by
  let e : (Fin S.card ⊕ Fin (n - S.card)) ≃ Fin n :=
    ((clusterInsideIndex S).symm.sumCongr (clusterOutsideIndex S).symm).trans
      (Equiv.sumCompl (fun i : Fin n => i ∈ S))
  calc
    _ = ∑ i : Fin S.card ⊕ Fin (n - S.card), f (e i) := (Equiv.sum_comp e f).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      rfl

/-- Both clusters contribute independently to the kinetic form. -/
theorem kineticEnergy_clusterProduct (S : Finset (Fin n)) (ψ : Spinor S.card)
    (u : Spinor (n - S.card)) (hψ : ∀ s, Differentiable ℝ (ψ s))
    (hu : ∀ t, Differentiable ℝ (u t)) :
    kineticEnergy (clusterProduct S ψ u) = kineticEnergy ψ * mass u + mass ψ * kineticEnergy u := by
  let F (s : Spins S.card) := ∑ i, electronKineticEnergy ψ s i
  let G (t : Spins (n - S.card)) := ∑ i, electronKineticEnergy u t i
  let M (s : Spins S.card) := ∫ x, ‖ψ s x‖ ^ 2
  let N (t : Spins (n - S.card)) := ∫ y, ‖u t y‖ ^ 2
  have hinside (s : Spins S.card) (t : Spins (n - S.card)) (i : Fin S.card) :
      electronKineticEnergy (clusterProduct S ψ u) ((electronicClusterSpinSplit S).symm (s, t))
        ((clusterInsideIndex S).symm i : Fin n) = electronKineticEnergy ψ s i * N t := by
    unfold electronKineticEnergy N
    apply integral_cluster_factor S
    intro x y
    simp_rw [clusterProduct_fderiv_inside S ψ u hψ hu s t x y i, norm_mul, mul_pow]
    rw [Finset.sum_mul]
  have houtside (s : Spins S.card) (t : Spins (n - S.card)) (i : Fin (n - S.card)) :
      electronKineticEnergy (clusterProduct S ψ u) ((electronicClusterSpinSplit S).symm (s, t))
        ((clusterOutsideIndex S).symm i : Fin n) = M s * electronKineticEnergy u t i := by
    unfold electronKineticEnergy M
    apply integral_cluster_factor S
    intro x y
    simp_rw [clusterProduct_fderiv_outside S ψ u hψ hu s t x y i, norm_mul, mul_pow]
    rw [Finset.mul_sum]
  have h (s : Spins S.card) (t : Spins (n - S.card)) :
      (∑ i, electronKineticEnergy (clusterProduct S ψ u)
        ((electronicClusterSpinSplit S).symm (s, t)) i) = F s * N t + M s * G t := by
    rw [sum_clusterLabels S]
    simp only [hinside, houtside, ← Finset.sum_mul, ← Finset.mul_sum, F, G]
  change (∑ z, ∑ i, electronKineticEnergy (clusterProduct S ψ u) z i) =
    (∑ s, F s) * (∑ t, N t) + (∑ s, M s) * ∑ t, G t
  rw [sum_clusterSpins S]
  simp_rw [h]
  simp only [Finset.sum_add_distrib, sum_cluster_factor S]

end Isomerization
