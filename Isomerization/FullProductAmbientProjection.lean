import Isomerization.FullDecoupledProjectedWeakInverse
import Isomerization.SpinorProductTensor

open MeasureTheory Set

noncomputable section

namespace Isomerization

variable {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- The tensor span before the change to split spin-position coordinates. -/
def ambientTensorSpan (S : Finset (Fin n)) (a : I → FermionAmbientL2 S.card)
    (b : J → FermionAmbientL2 (n - S.card)) : Submodule ℂ (FermionAmbientL2 n) :=
  Submodule.span ℂ (Set.range fun ij : I × J => spinorAmbientProduct S (a ij.1) (b ij.2))

private theorem finiteDimensional_ambientTensorSpan (S : Finset (Fin n)) (a : I → FermionAmbientL2 S.card)
    (b : J → FermionAmbientL2 (n - S.card)) : FiniteDimensional ℂ (ambientTensorSpan S a b) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range (fun ij : I × J => spinorAmbientProduct S (a ij.1) (b ij.2)))

omit [Fintype I] [Fintype J] in
theorem ambientTensorSpan_map_clusterSplit (S : Finset (Fin n)) (a : I → FermionAmbientL2 S.card)
    (b : J → FermionAmbientL2 (n - S.card)) :
    (ambientTensorSpan S a b).map (spinorL2ClusterSplit S).toLinearMap =
      l2ProductTensorSpan (fun i => spinorAmbientL2ToL2 S.card (a i))
        (fun j => spinorAmbientL2ToL2 (n - S.card) (b j)) := by
  unfold ambientTensorSpan l2ProductTensorSpan
  rw [Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨ij, rfl⟩, rfl⟩
    exact ⟨ij, (spinorL2ClusterSplit_product S (a ij.1) (b ij.2)).symm⟩
  · rintro ⟨ij, rfl⟩
    exact ⟨spinorAmbientProduct S (a ij.1) (b ij.2), ⟨ij, rfl⟩,
      spinorL2ClusterSplit_product S (a ij.1) (b ij.2)⟩

/-- The physical tensor projection in unsplit ambient coordinates. -/
def ambientTensorProjection (S : Finset (Fin n)) (a : I → FermionAmbientL2 S.card)
    (b : J → FermionAmbientL2 (n - S.card)) : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n := by
  letI := finiteDimensional_ambientTensorSpan S a b
  letI : CompleteSpace (ambientTensorSpan S a b) := FiniteDimensional.complete ℂ _
  exact (ambientTensorSpan S a b).starProjection

set_option maxHeartbeats 1700000 in
/-- Splitting spin-position coordinates intertwines the two actual tensor
projections. No surjectivity of the ambient splitting map is required. -/
theorem spinorL2ClusterSplit_ambientTensorProjection (S : Finset (Fin n))
    (a : I → FermionAmbientL2 S.card) (b : J → FermionAmbientL2 (n - S.card)) (x : FermionAmbientL2 n) :
    spinorL2ClusterSplit S (ambientTensorProjection S a b x) =
      l2ProductTensorProjection (fun i => spinorAmbientL2ToL2 S.card (a i))
        (fun j => spinorAmbientL2ToL2 (n - S.card) (b j)) (spinorL2ClusterSplit S x) := by
  let P := ambientTensorSpan S a b
  let Jsplit := spinorL2ClusterSplit S
  let Q := P.map Jsplit.toLinearMap
  let a' := fun i => spinorAmbientL2ToL2 S.card (a i)
  let b' := fun j => spinorAmbientL2ToL2 (n - S.card) (b j)
  have hQ : Q = l2ProductTensorSpan a' b' := ambientTensorSpan_map_clusterSplit S a b
  letI : FiniteDimensional ℂ P := finiteDimensional_ambientTensorSpan S a b
  letI : CompleteSpace P := FiniteDimensional.complete ℂ P
  letI : FiniteDimensional ℂ (l2ProductTensorSpan a' b') := FiniteDimensional.span_of_finite ℂ
    (Set.finite_range (fun ij : I × J => l2ProductTensor (a' ij.1) (b' ij.2)))
  letI : CompleteSpace (l2ProductTensorSpan a' b') := FiniteDimensional.complete ℂ _
  letI : FiniteDimensional ℂ Q := hQ.symm ▸ (inferInstance : FiniteDimensional ℂ (l2ProductTensorSpan a' b'))
  letI : CompleteSpace Q := FiniteDimensional.complete ℂ Q
  have hProj : Q.starProjection (Jsplit x) = (l2ProductTensorSpan a' b').starProjection (Jsplit x) := by
    simp [hQ]
  change Jsplit (P.starProjection x) = (l2ProductTensorSpan a' b').starProjection (Jsplit x)
  rw [← hProj]
  exact Jsplit.map_starProjection P x

/-- The ambient projection difference is bounded by its product-coordinate
counterpart. This permits using the cutoff estimate with actual multiplication
operators on ambient spinors. -/
theorem norm_ambientTensorProjection_sub_le (S : Finset (Fin n))
    (a a' : I → FermionAmbientL2 S.card) (b b' : J → FermionAmbientL2 (n - S.card)) :
    ‖ambientTensorProjection S a b - ambientTensorProjection S a' b'‖ ≤
      ‖l2ProductTensorProjection (fun i => spinorAmbientL2ToL2 S.card (a i))
        (fun j => spinorAmbientL2ToL2 (n - S.card) (b j)) -
       l2ProductTensorProjection (fun i => spinorAmbientL2ToL2 S.card (a' i))
        (fun j => spinorAmbientL2ToL2 (n - S.card) (b' j))‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [← (spinorL2ClusterSplit S).norm_map ((ambientTensorProjection S a b - ambientTensorProjection S a' b') x)]
  simp only [ContinuousLinearMap.sub_apply, map_sub, spinorL2ClusterSplit_ambientTensorProjection]
  let G := l2ProductTensorProjection (fun i => spinorAmbientL2ToL2 S.card (a i))
      (fun j => spinorAmbientL2ToL2 (n - S.card) (b j)) -
    l2ProductTensorProjection (fun i => spinorAmbientL2ToL2 S.card (a' i))
      (fun j => spinorAmbientL2ToL2 (n - S.card) (b' j))
  change ‖G (spinorL2ClusterSplit S x)‖ ≤ ‖G‖ * ‖x‖
  simpa only [(spinorL2ClusterSplit S).norm_map] using G.le_opNorm (spinorL2ClusterSplit S x)

end Isomerization
