import Isomerization.AmbientTensorSpectatorDecomposition
import Isomerization.AssignmentGroundDipoleSource
import Isomerization.IndependentMixedChargeMoments

open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem spinorAmbientProduct_right_linearCombination
    {n : ℕ} {I : Type*} [Fintype I] (S : Finset (Fin n))
    (a : FermionAmbientL2 S.card) (b : I → FermionAmbientL2 (n - S.card)) (q : I → ℂ) :
    spinorAmbientProduct S a (∑ i, q i • b i) =
      ∑ i, q i • spinorAmbientProduct S a (b i) := by
  apply (spinorL2ClusterSplit S).injective
  simp only [map_sum, map_smul, spinorL2ClusterSplit_product]
  let P := l2ProductTensorLeft (ν := spinPositionMeasure (n - S.card)) (spinorAmbientL2ToL2 S.card a)
  change P (∑ i, q i • spinorAmbientL2ToL2 _ (b i)) = ∑ i, q i • P (spinorAmbientL2ToL2 _ (b i))
  simp only [map_sum, map_smul]

private theorem exists_orthonormalSpan_euclideanCoefficients
    {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : I → H) (hu : Orthonormal ℂ u) (x : H) (hx : x ∈ Submodule.span ℂ (Set.range u)) :
    ∃ z : EuclideanSpace ℂ I, ‖z‖ = ‖x‖ ∧ (∑ i, z i • u i) = x := by
  classical
  have hRange : LinearMap.range (Fintype.linearCombination ℂ u) = Submodule.span ℂ (Set.range u) :=
    Fintype.range_linearCombination _ _
  obtain ⟨a, ha⟩ := hRange.symm ▸ hx
  rw [Fintype.linearCombination_apply] at ha
  let z : EuclideanSpace ℂ I := WithLp.toLp 2 a
  have hInner : inner ℂ x x = ∑ i, Complex.ofReal (‖a i‖ ^ 2) := by
    rw [← ha, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hu,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [mul_comm (a i), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hMass : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have hEq : ‖x‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    simpa only [Complex.re_sum, Complex.ofReal_re, hMass] using congrArg Complex.re hInner
  refine ⟨z, ?_, ha⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, hEq]
  rfl

open private spinorAmbientProduct_left_linearCombination from Isomerization.AmbientTensorSpectatorDecomposition in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6500000 in
/-- A physical product of states in the two transported ground spans
has exact rank-one coefficients in the pair expansion. The coefficient
norm is the product of the two physical norms. -/
theorem exists_assignmentGroundProductSum_rankOne_of_mem_spans
    {n : ℕ} {I J : Type*} [Fintype I] [Fintype J] (σ : Fin n → Bool) (c : Bool → Spatial) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : I → sobolevGraphClosure S.card) (v : J → sobolevGraphClosure (n - S.card)),
      let U i := (translateFermionL2 S.card (c false) (formEmbedding S.card (u i))).val
      let V j := (translateFermionL2 (n - S.card) (c true) (formEmbedding (n - S.card) (v j))).val
      Orthonormal ℂ U → Orthonormal ℂ V →
      ∀ (A : FermionAmbientL2 S.card) (B : FermionAmbientL2 (n - S.card)),
        A ∈ Submodule.span ℂ (Set.range U) → B ∈ Submodule.span ℂ (Set.range V) →
        ∃ z : EuclideanSpace ℂ (I × J), ‖z‖ = ‖A‖ * ‖B‖ ∧
          assignmentGroundProductSum σ c Finset.univ (fun i => z i) (fun i => u i.1) (fun i => v i.2) =
            spinorAmbientProduct S A B := by
  intro S u v U V hU hV A B hA hB
  obtain ⟨α, hα, hAeq⟩ := exists_orthonormalSpan_euclideanCoefficients U hU A hA
  obtain ⟨β, hβ, hBeq⟩ := exists_orthonormalSpan_euclideanCoefficients V hV B hB
  let z : EuclideanSpace ℂ (I × J) := WithLp.toLp 2 (fun i => α i.1 * β i.2)
  refine ⟨z, (norm_productCoefficient α β).trans (congrArg₂ (· * ·) hα hβ), ?_⟩
  change (∑ ij : I × J, (α ij.1 * β ij.2) • spinorAmbientProduct S (U ij.1) (V ij.2)) =
    spinorAmbientProduct S A B
  rw [← hAeq, ← hBeq, spinorAmbientProduct_left_linearCombination, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spinorAmbientProduct_right_linearCombination, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (smul_smul (α i) (β j) _).symm

end Isomerization
