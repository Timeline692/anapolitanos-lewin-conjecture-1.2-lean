import Isomerization.AssignmentGroundProductRankOne

open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

open private spinorAmbientProduct_left_linearCombination from Isomerization.AmbientTensorSpectatorDecomposition in
open private spinorAmbientProduct_right_linearCombination from Isomerization.AssignmentGroundProductRankOne in
set_option maxHeartbeats 4000000 in
/-- The physical tensor span is determined by the two factor spans.
In particular it can be written in fixed translated ground coordinates
even when projection used the bases at the moving nuclear coordinates. -/
theorem ambientTensorSpan_le_of_factorSpans {n : ℕ} {I J I' J' : Type*} [Fintype I'] [Fintype J']
    (S : Finset (Fin n)) (a : I → FermionAmbientL2 S.card) (b : J → FermionAmbientL2 (n - S.card))
    (a' : I' → FermionAmbientL2 S.card) (b' : J' → FermionAmbientL2 (n - S.card))
    (ha : Submodule.span ℂ (Set.range a) ≤ Submodule.span ℂ (Set.range a'))
    (hb : Submodule.span ℂ (Set.range b) ≤ Submodule.span ℂ (Set.range b')) :
    ambientTensorSpan S a b ≤ ambientTensorSpan S a' b' := by
  classical
  unfold ambientTensorSpan
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have ha' : a i ∈ LinearMap.range (Fintype.linearCombination ℂ a') := by
    rw [Fintype.range_linearCombination]
    exact ha (Submodule.subset_span (Set.mem_range_self i))
  have hb' : b j ∈ LinearMap.range (Fintype.linearCombination ℂ b') := by
    rw [Fintype.range_linearCombination]
    exact hb (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨u, hu⟩ := ha'
  obtain ⟨v, hv⟩ := hb'
  dsimp only
  rw [← hu, ← hv, Fintype.linearCombination_apply, Fintype.linearCombination_apply,
    spinorAmbientProduct_left_linearCombination]
  apply Submodule.sum_mem
  intro l _
  apply Submodule.smul_mem
  rw [spinorAmbientProduct_right_linearCombination]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, k), rfl⟩)

end Isomerization
