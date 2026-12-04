import Isomerization.GroundCutoffRangeProjection

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

private theorem sub_cutoffProjection_apply_sub_groundProjection {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K0 K : Submodule ℂ H)
    [K0.HasOrthogonalProjection] [K.HasOrthogonalProjection]
    (T : H →L[ℂ] H) (hK : K = LinearMap.range (T.comp K0.subtypeL).toLinearMap) (s : H) :
    T (s - K0.starProjection s) - K.starProjection (T (s - K0.starProjection s)) =
      T s - K.starProjection (T s) := by
  have hMem : T (K0.starProjection s) ∈ K := by
    rw [hK]
    exact ⟨⟨K0.starProjection s, K0.starProjection_apply_mem s⟩, rfl⟩
  rw [map_sub, map_sub, K.starProjection_eq_self_iff.mpr hMem]
  abel

variable {n : ℕ}

set_option maxHeartbeats 2300000 in
theorem fullProductAmbientEmbedding_mem_groundOrthogonal
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (u : fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :
    fullProductAmbientEmbedding S u.val ∈ (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂)ᗮ := by
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let Kp := twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let T := spinorL2ClusterSplit S
  have hMap : K.map T.toLinearMap = Kp := ambientTensorSpan_map_clusterSplit S _ _
  have hu : T (fullProductAmbientEmbedding S u.val) ∈ Kpᗮ := u.property
  rw [Submodule.mem_orthogonal]
  intro v hv
  have hMem : T v ∈ Kp := by
    rw [← hMap]
    exact ⟨v, hv, rfl⟩
  rw [← T.inner_map_map]
  exact (Submodule.mem_orthogonal _ _).mp hu (T v) hMem

set_option maxHeartbeats 3300000 in
/-- Passing to the isolated high source does not change the high part of its
cutoff. It also leaves its pairing with a full reduced solution unchanged. -/
theorem fullProductSourceProjection_compatibility
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (T : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n)
    (K : Submodule ℂ (FermionAmbientL2 n)) [K.HasOrthogonalProjection]
    (hK : K = LinearMap.range (T.comp (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂).subtypeL).toLinearMap)
    (s : FermionAmbientL2 n) :
    let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let P := K.starProjection
    let s0 := s - P0 s
    P0 s0 = 0 ∧ T s0 - P (T s0) = T s - P (T s) ∧
      ∀ u : fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂,
        inner ℂ s0 (fullProductAmbientEmbedding S u.val) = inner ℂ s (fullProductAmbientEmbedding S u.val) := by
  let K0 := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K0 := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K0 := FiniteDimensional.complete ℂ K0
  have hP0 := fullProductAmbientGroundProjection_eq_starProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  dsimp only
  rw [hP0]
  have hs := K0.starProjection_apply_mem s
  refine ⟨K0.starProjection_apply_eq_zero_iff.mpr (K0.sub_starProjection_mem_orthogonal s),
    sub_cutoffProjection_apply_sub_groundProjection K0 K T hK s, ?_⟩
  intro u
  have hu := fullProductAmbientEmbedding_mem_groundOrthogonal m₁ Y₁ m₂ Y₂ S hb₁ hb₂ u
  rw [inner_sub_left, (Submodule.mem_orthogonal _ _).mp hu _ hs, sub_zero]

set_option maxHeartbeats 2400000 in
theorem fullProductSourceProjection_test_cutoff
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (T : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n)
    (K : Submodule ℂ (FermionAmbientL2 n)) [K.HasOrthogonalProjection]
    (hK : K = LinearMap.range (T.comp (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂).subtypeL).toLinearMap)
    (s w : FermionAmbientL2 n) (hw : K.starProjection w = 0) :
    let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    inner ℂ w (T (s - P0 s)) = inner ℂ w (T s) := by
  let P := K.starProjection
  let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hInner (x : FermionAmbientL2 n) : inner ℂ w (x - P x) = inner ℂ w x := by
    rw [inner_sub_right, ← K.inner_starProjection_left_eq_right, hw, inner_zero_left, sub_zero]
  obtain ⟨_, hProj, _⟩ := fullProductSourceProjection_compatibility m₁ Y₁ m₂ Y₂ S hb₁ hb₂ T K hK s
  change inner ℂ w (T (s - P0 s)) = inner ℂ w (T s)
  rw [← hInner (T (s - P0 s)), hProj, hInner]

end Isomerization
