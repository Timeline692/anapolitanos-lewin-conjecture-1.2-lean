import Isomerization.ClusterPartition
import Isomerization.ClusterSlicing
import Isomerization.FormMetric

open Set Metric
open scoped ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

private def mergeClusterCoordinates {A : Type*} (S : Finset (Fin n))
    (x : Fin S.card → A) (y : Fin (n - S.card) → A) (i : Fin n) : A :=
  if hi : i ∈ S then x (clusterInsideIndex S ⟨i, hi⟩) else y (clusterOutsideIndex S ⟨i, hi⟩)

/-- The spin labels use the same increasing reindexing as the spatial labels. -/
def electronicClusterSpinSplit (S : Finset (Fin n)) :
    Spins n ≃ Spins S.card × Spins (n - S.card) where
  toFun s := (fun i => s ((clusterInsideIndex S).symm i),
    fun i => s ((clusterOutsideIndex S).symm i))
  invFun p := mergeClusterCoordinates S p.1 p.2
  left_inv s := by
    funext i
    by_cases hi : i ∈ S <;> simp [mergeClusterCoordinates, hi]
  right_inv := by
    rintro ⟨s, t⟩
    apply Prod.ext
    · funext i
      let j := (clusterInsideIndex S).symm i
      change mergeClusterCoordinates S s t j = s i
      rw [mergeClusterCoordinates, dif_pos j.property]
      exact congrArg s ((clusterInsideIndex S).apply_symm_apply i)
    · funext i
      let j := (clusterOutsideIndex S).symm i
      change mergeClusterCoordinates S s t j = t i
      rw [mergeClusterCoordinates, dif_neg j.property]
      exact congrArg t ((clusterOutsideIndex S).apply_symm_apply i)

@[simp]
theorem electronicClusterSpinSplit_symm_inside (S : Finset (Fin n))
    (s : Spins S.card) (t : Spins (n - S.card)) (i : S) :
    (electronicClusterSpinSplit S).symm (s, t) i = s (clusterInsideIndex S i) :=
  dif_pos i.property

@[simp]
theorem electronicClusterSpinSplit_symm_outside (S : Finset (Fin n))
    (s : Spins S.card) (t : Spins (n - S.card)) (i : {i : Fin n // i ∉ S}) :
    (electronicClusterSpinSplit S).symm (s, t) i = t (clusterOutsideIndex S i) :=
  dif_neg i.property

private theorem electronicClusterFinSplit_symm_eq_merge (S : Finset (Fin n))
    (x : Positions S.card) (y : Positions (n - S.card)) :
    (electronicClusterFinSplit S).symm (x, y) = mergeClusterCoordinates S x y := by
  funext i
  by_cases hi : i ∈ S
  · rw [electronicClusterFinSplit_symm_inside S x y ⟨i, hi⟩, mergeClusterCoordinates, dif_pos hi]
  · rw [electronicClusterFinSplit_symm_outside S x y ⟨i, hi⟩, mergeClusterCoordinates, dif_neg hi]

/-- Linear insertion of the inside positions, with zero exterior positions. -/
def clusterInsideInsertion (S : Finset (Fin n)) : Positions S.card →L[ℝ] Positions n :=
  ContinuousLinearMap.pi fun i =>
    if hi : i ∈ S then ContinuousLinearMap.proj (clusterInsideIndex S ⟨i, hi⟩) else 0

@[simp]
theorem clusterInsideInsertion_apply_inside (S : Finset (Fin n))
    (x : Positions S.card) (i : S) :
    clusterInsideInsertion S x i = x (clusterInsideIndex S i) := by
  simp only [clusterInsideInsertion, ContinuousLinearMap.pi_apply, dif_pos i.property,
    ContinuousLinearMap.proj_apply]

@[simp]
theorem clusterInsideInsertion_apply_outside (S : Finset (Fin n))
    (x : Positions S.card) (i : {i : Fin n // i ∉ S}) :
    clusterInsideInsertion S x i = 0 := by
  simp only [clusterInsideInsertion, ContinuousLinearMap.pi_apply, dif_neg i.property,
    ContinuousLinearMap.zero_apply]

theorem electronicClusterFinSplit_symm_affine (S : Finset (Fin n))
    (x : Positions S.card) (y : Positions (n - S.card)) :
    (electronicClusterFinSplit S).symm (x, y) =
      clusterInsideInsertion S x + (electronicClusterFinSplit S).symm (0, y) := by
  funext i
  by_cases hi : i ∈ S
  · rw [Pi.add_apply, electronicClusterFinSplit_symm_inside S x y ⟨i, hi⟩,
      clusterInsideInsertion_apply_inside S x ⟨i, hi⟩,
      electronicClusterFinSplit_symm_inside S 0 y ⟨i, hi⟩, Pi.zero_apply, add_zero]
  · rw [Pi.add_apply, electronicClusterFinSplit_symm_outside S x y ⟨i, hi⟩,
      clusterInsideInsertion_apply_outside S x ⟨i, hi⟩,
      electronicClusterFinSplit_symm_outside S 0 y ⟨i, hi⟩, zero_add]

/-- Freeze the exterior positions and the exterior spin state. -/
def sliceClusterSpinor (S : Finset (Fin n)) (ψ : Spinor n)
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) : Spinor S.card :=
  fun s x => ψ ((electronicClusterSpinSplit S).symm (s, t))
    ((electronicClusterFinSplit S).symm (x, y))

theorem sliceClusterSpinor_smooth (S : Finset (Fin n)) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) (s : Spins S.card) :
    ContDiff ℝ ∞ (sliceClusterSpinor S ψ t y s) ∧ HasCompactSupport (sliceClusterSpinor S ψ t y s) := by
  obtain ⟨hs, hc⟩ := hψ ((electronicClusterSpinSplit S).symm (s, t))
  refine ⟨?_, ?_⟩
  · have hmap : (fun x : Positions S.card => (electronicClusterFinSplit S).symm (x, y)) =
        (fun x => clusterInsideInsertion S x + (electronicClusterFinSplit S).symm (0, y)) :=
      funext fun x => electronicClusterFinSplit_symm_affine S x y
    change ContDiff ℝ ∞
      (ψ ((electronicClusterSpinSplit S).symm (s, t)) ∘
        fun x => (electronicClusterFinSplit S).symm (x, y))
    rw [hmap]
    exact hs.comp ((clusterInsideInsertion S).contDiff.add contDiff_const)
  · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isBounded
    have hsub : Function.support (sliceClusterSpinor S ψ t y s) ⊆
        closedBall (0 : Positions S.card) R := by
      intro x hx
      let z := (electronicClusterFinSplit S).symm (x, y)
      have hz := hR (subset_tsupport (ψ ((electronicClusterSpinSplit S).symm (s, t))) hx)
      change z ∈ closedBall _ R at hz
      rw [mem_closedBall_zero_iff] at hz ⊢
      have hxz : ‖x‖ ≤ ‖z‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i => by
        have hb := norm_le_pi_norm z ((clusterInsideIndex S).symm i)
        change ‖(electronicClusterFinSplit S).symm (x, y) ((clusterInsideIndex S).symm i)‖ ≤ ‖z‖ at hb
        rw [electronicClusterFinSplit_symm_inside S x y ((clusterInsideIndex S).symm i),
          Equiv.apply_symm_apply] at hb
        exact hb
      exact hxz.trans hz
    exact (isCompact_closedBall (0 : Positions S.card) R).of_isClosed_subset isClosed_closure
      (closure_minimal hsub isClosed_closedBall)

/-- Extend an inside permutation by fixing every exterior electron. -/
def clusterInsidePermutation (S : Finset (Fin n)) (p : Equiv.Perm (Fin S.card)) :
    Equiv.Perm (Fin n) :=
  Equiv.Perm.ofSubtype ((clusterInsideIndex S).symm.permCongr p)

@[simp]
theorem clusterInsidePermutation_sign (S : Finset (Fin n)) (p : Equiv.Perm (Fin S.card)) :
    (clusterInsidePermutation S p).sign = p.sign := by
  letI : Fintype {i : Fin n // i ∈ S} := Subtype.fintype (fun i : Fin n => i ∈ S)
  rw [clusterInsidePermutation, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

theorem clusterInsidePermutation_apply_inside (S : Finset (Fin n))
    (p : Equiv.Perm (Fin S.card)) (i : S) :
    clusterInsidePermutation S p i = ((clusterInsideIndex S).symm (p (clusterInsideIndex S i)) : Fin n) := by
  rw [clusterInsidePermutation, Equiv.Perm.ofSubtype_apply_coe, Equiv.permCongr_apply]
  rfl

theorem clusterInsidePermutation_apply_outside (S : Finset (Fin n))
    (p : Equiv.Perm (Fin S.card)) {i : Fin n} (hi : i ∉ S) :
    clusterInsidePermutation S p i = i :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ hi

private theorem mergeClusterCoordinates_perm {A : Type*} (S : Finset (Fin n))
    (p : Equiv.Perm (Fin S.card)) (x : Fin S.card → A) (y : Fin (n - S.card) → A) :
    mergeClusterCoordinates S (x ∘ p) y = mergeClusterCoordinates S x y ∘ clusterInsidePermutation S p := by
  funext i
  by_cases hi : i ∈ S
  · let j := (clusterInsideIndex S).symm (p (clusterInsideIndex S ⟨i, hi⟩))
    have heq : clusterInsidePermutation S p i = (j : Fin n) :=
      clusterInsidePermutation_apply_inside S p ⟨i, hi⟩
    simp only [Function.comp_apply, heq, mergeClusterCoordinates, dif_pos hi, dif_pos j.property]
    exact congrArg x ((clusterInsideIndex S).apply_symm_apply _).symm
  · simp only [Function.comp_apply, clusterInsidePermutation_apply_outside S p hi,
      mergeClusterCoordinates, dif_neg hi]

/-- Only antisymmetry under permutations supported in the selected
cluster is needed to obtain an antisymmetric slice. -/
theorem sliceClusterSpinor_antisymmetric_of_inside (S : Finset (Fin n)) {ψ : Spinor n}
    (hψ : ∀ (p : Equiv.Perm (Fin S.card)) (s : Spins n) (x : Positions n),
      ψ (s ∘ clusterInsidePermutation S p) (x ∘ clusterInsidePermutation S p) =
        ((p.sign : ℤ) : ℂ) * ψ s x)
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
    antisymmetric (sliceClusterSpinor S ψ t y) := by
  intro p s x
  have hspin :
      (electronicClusterSpinSplit S).symm (s ∘ p, t) =
        (electronicClusterSpinSplit S).symm (s, t) ∘ clusterInsidePermutation S p :=
    mergeClusterCoordinates_perm S p s t
  have hpos :
      (electronicClusterFinSplit S).symm (x ∘ p, y) =
        (electronicClusterFinSplit S).symm (x, y) ∘ clusterInsidePermutation S p := by
    simp only [electronicClusterFinSplit_symm_eq_merge, mergeClusterCoordinates_perm]
  simp only [sliceClusterSpinor, hspin, hpos, hψ]

theorem sliceClusterSpinor_antisymmetric (S : Finset (Fin n)) {ψ : Spinor n}
    (hψ : antisymmetric ψ) (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
    antisymmetric (sliceClusterSpinor S ψ t y) := by
  refine sliceClusterSpinor_antisymmetric_of_inside S (fun p s x => ?_) t y
  simpa only [clusterInsidePermutation_sign] using (hψ (clusterInsidePermutation S p) s x)

theorem sliceClusterSpinor_mem_core (S : Finset (Fin n)) (ψ : FermionFormCore n)
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
    sliceClusterSpinor S ψ.val t y ∈ FermionFormCore S.card :=
  ⟨sliceClusterSpinor_antisymmetric S ψ.property.1 t y,
    sliceClusterSpinor_smooth S ψ.property.2 t y⟩

/-- A sector cutoff preserves antisymmetry of slices in any cluster
whose electrons are assigned to the same region. -/
theorem sliceClusterSpinor_localized_mem_core {ι : Type*} (S : Finset (Fin n))
    (χ : ι → Spatial → ℝ) (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (label : Fin n → ι)
    (hlabel : ∀ i j, i ∈ S → j ∈ S → label i = label j) (ψ : FermionFormCore n)
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
    sliceClusterSpinor S (localizeSpinor (electronProductPartition χ label) ψ.val) t y ∈
      FermionFormCore S.card := by
  refine ⟨sliceClusterSpinor_antisymmetric_of_inside S ?_ t y, ?_⟩
  · intro p s x
    have hperm (i : Fin n) : label (clusterInsidePermutation S p i) = label i := by
      by_cases hi : i ∈ S
      · rw [clusterInsidePermutation_apply_inside S p ⟨i, hi⟩]
        exact hlabel _ _ ((clusterInsideIndex S).symm (p (clusterInsideIndex S ⟨i, hi⟩))).property hi
      · rw [clusterInsidePermutation_apply_outside S p hi]
    simpa only [clusterInsidePermutation_sign] using electronProductPartition_localized_perm χ label
      ψ.property.1 (clusterInsidePermutation S p) hperm s x
  · exact sliceClusterSpinor_smooth S
      (localizeSpinor_smooth (electronProductPartition_smooth χ hχ label) ψ.property.2) t y

end Isomerization
