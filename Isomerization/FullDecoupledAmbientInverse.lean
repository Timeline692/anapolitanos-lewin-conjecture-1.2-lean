import Isomerization.FullProductAmbientProjection
import Isomerization.FullDecoupledGroundTensor

open Set ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The isolated ground tensors in the ambient spinor coordinates. -/
def fullProductAmbientGroundSpan (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    Submodule ℂ (FermionAmbientL2 n) :=
  ambientTensorSpan S (fun i => (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val)
    (fun j => (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val)

set_option maxHeartbeats 3000000 in
/-- The ambient product ground span has a continuous form-domain lift into
the kernel of the full decoupled energy excess. -/
theorem exists_fullProductAmbientGroundLift (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    ∃ L : K →L[ℂ] fullProductFormDomain S,
      (∀ p : K, fullProductAmbientEmbedding S (L p) = p.val) ∧
      (∀ p : K, ∀ v, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v (L p) = 0) ∧
      ‖L‖ ≤ Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0) := by
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let β := E + (fullDecoupledFormShift m₁ m₂ n + 1)
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let J := fullProductAmbientEmbedding S
  let T := spinorL2ClusterSplit S
  have hLift (p : K) : ∃ u : fullProductFormDomain S, J u = p.val ∧ ∀ v, F v u = 0 := by
    have hMap : K.map T.toLinearMap = twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ :=
      ambientTensorSpan_map_clusterSplit S _ _
    have hp : T p.val ∈ twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := by
      rw [← hMap]
      exact ⟨p.val, p.property, rfl⟩
    obtain ⟨u, hu, hKer⟩ := exists_fullDecoupledGroundTensorLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hp
    exact ⟨u, T.injective hu, hKer⟩
  choose L hPhys hKer using hLift
  let A : K →ₗ[ℂ] fullProductFormDomain S :=
    { toFun := L
      map_add' := fun p q => by
        apply fullProductAmbientEmbedding_injective S
        change J (L (p + q)) = J (L p + L q)
        rw [map_add, hPhys, hPhys, hPhys]
        rfl
      map_smul' := fun a p => by
        apply fullProductAmbientEmbedding_injective S
        change J (L (a • p)) = J (a • L p)
        rw [map_smul, hPhys, hPhys]
        rfl }
  let b := Real.sqrt (2 * max β 0)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hNorm (p : K) : ‖A p‖ ≤ b * ‖p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
    change ‖L p‖ ^ 2 ≤ _
    have h := fullDecoupledAtEnergyPair_coercive m₁ Y₁ m₂ Y₂ S (L p)
    rw [fullDecoupledAtEnergyPair_shift_diag m₁ Y₁ m₂ Y₂ S E,
      hKer p (L p), Complex.zero_re, zero_add, fullProductFormMass_eq_norm_sq_ambientEmbedding, hPhys] at h
    change (1 / 2 : ℝ) * ‖L p‖ ^ 2 ≤ β * ‖p‖ ^ 2 at h
    have hβ := mul_le_mul_of_nonneg_right (le_max_left β 0) (sq_nonneg ‖p‖)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (le_max_right β 0))]
    linarith only [h, hβ]
  exact ⟨A.mkContinuous b hNorm, hPhys, hKer,
    ContinuousLinearMap.opNorm_le_bound _ hb hNorm⟩

/-- The isolated product ground projector in the physical spinor coordinates
in which the cutoffs act by scalar multiplication. -/
def fullProductAmbientGroundProjection (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n :=
  ambientTensorProjection S (fun i => (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val)
    (fun j => (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val)

theorem spinorL2ClusterSplit_fullProductAmbientGroundProjection (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (x : FermionAmbientL2 n) :
    spinorL2ClusterSplit S (fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ x) =
      fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (spinorL2ClusterSplit S x) :=
  spinorL2ClusterSplit_ambientTensorProjection S _ _ x

set_option maxHeartbeats 4000000 in
/-- The full decoupled Coulomb inverse, extended by zero on the ambient
ground span, solves the projected weak equation against every graph test.
It retains both the physical mass-gap bound and the graph-norm bound. -/
theorem exists_fullDecoupledAmbientReducedInverse_of_gap (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g : ℝ} (hg : 0 < g) (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := (fullProductAmbientEmbedding S).comp Q.subtypeL
    let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    ∃ U : FermionAmbientL2 n →L[ℂ] Q,
      (∀ f (v : fullProductFormDomain S), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v (U f).val =
        inner ℂ (fullProductAmbientEmbedding S v) (f - P f)) ∧
      ‖J.comp U‖ ≤ g⁻¹ ∧ ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹ := by
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let J := (fullProductAmbientEmbedding S).comp Q.subtypeL
  let Jp := (fullProductJointEmbedding S).comp Q.subtypeL
  let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let Pp := fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let T := spinorL2ClusterSplit S
  obtain ⟨V, hV, hPhysical, hGraph⟩ :=
    exists_fullDecoupledGroundComplement_weakInverse_of_gap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hg hGap
  let U : FermionAmbientL2 n →L[ℂ] Q := V.comp T.toContinuousLinearMap
  have hT : ‖T.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    change ‖T x‖ ≤ 1 * ‖x‖
    rw [T.norm_map, one_mul]
  refine ⟨U, ?_, ?_, ?_⟩
  · intro f v
    have h := fullDecoupledGroundComplement_weak_eq_projectedForce m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      (fun _ h => exists_fullDecoupledGroundTensorLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂ h)
      (V (T f)) (T f) (hV (T f)) v
    change fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v (U f).val =
      inner ℂ (T (fullProductAmbientEmbedding S v)) (T f - Pp (T f)) at h
    have hForce : T (f - P f) = T f - Pp (T f) := by
      rw [map_sub]
      exact congrArg (T f - ·) (spinorL2ClusterSplit_fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ f)
    rw [← hForce, T.inner_map_map] at h
    exact h
  · change ‖J.comp U‖ ≤ g⁻¹
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hg.le)
    intro f
    have hVal : ‖(J.comp U) f‖ = ‖(Jp.comp V) (T f)‖ := (T.norm_map (J (U f))).symm
    rw [hVal]
    exact ((Jp.comp V).le_opNorm (T f)).trans
      (by rw [T.norm_map]; exact mul_le_mul_of_nonneg_right hPhysical (norm_nonneg _))
  · change ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹
    calc
      _ ≤ ‖V‖ * ‖T.toContinuousLinearMap‖ := V.opNorm_comp_le _
      _ ≤ ‖V‖ * 1 := mul_le_mul_of_nonneg_left hT (norm_nonneg V)
      _ ≤ _ := by rwa [mul_one]

set_option maxHeartbeats 1300000 in
theorem exists_fullDecoupledAmbientReducedInverse (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := (fullProductAmbientEmbedding S).comp Q.subtypeL
    let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    ∃ g > 0, ∃ U : FermionAmbientL2 n →L[ℂ] Q,
      (∀ f (v : fullProductFormDomain S), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v (U f).val =
        inner ℂ (fullProductAmbientEmbedding S v) (f - P f)) ∧
      ‖J.comp U‖ ≤ g⁻¹ ∧ ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹ := by
  dsimp only
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  exact ⟨g, hg, exists_fullDecoupledAmbientReducedInverse_of_gap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hg hGap⟩

end Isomerization
