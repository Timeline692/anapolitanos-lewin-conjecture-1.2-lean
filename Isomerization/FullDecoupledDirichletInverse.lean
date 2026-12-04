import Isomerization.FullDecoupledCutoffGap
import Isomerization.FullProductMultipliers
import Isomerization.LocalizedInversePairing

open Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Physical ambient values of the supported full product graph. -/
def fullProductDirichletEmbedding (S : Finset (Fin n)) (Ω : Set (Positions n)) :
    fullProductDirichletFormDomain S Ω →L[ℂ] FermionAmbientL2 n :=
  (fullProductAmbientEmbedding S).comp (fullProductDirichletFormDomain S Ω).subtypeL

/-- Restrict the actual decoupled Coulomb form to the supported graph. -/
def fullDecoupledDirichletAtEnergyPair (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (Ω : Set (Positions n)) (E : ℝ) :
    fullProductDirichletFormDomain S Ω →L⋆[ℂ] fullProductDirichletFormDomain S Ω →L[ℂ] ℂ :=
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let j := (fullProductDirichletFormDomain S Ω).subtypeL
  ((F.flip.comp j).flip).comp j

theorem fullDecoupledDirichletAtEnergyPair_apply (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (Ω : Set (Positions n)) (E : ℝ)
    (u v : fullProductDirichletFormDomain S Ω) :
    fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E u v =
      fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u.val v.val := rfl

private theorem norm_fullProductDirichletEmbedding_apply_le (S : Finset (Fin n))
    (Ω : Set (Positions n)) (u : fullProductDirichletFormDomain S Ω) :
    ‖fullProductDirichletEmbedding S Ω u‖ ≤ ‖u‖ := by
  change ‖fullProductAmbientEmbedding S u.val‖ ≤ ‖u.val‖
  calc
    _ = ‖fullProductJointEmbedding S u.val‖ :=
      ((spinorL2ClusterSplit S).norm_map (fullProductAmbientEmbedding S u.val)).symm
    _ ≤ _ := norm_fullProductJointEmbedding_apply_le S u.val

section CoerciveKernel

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem exists_localizedHighWeakInverse_of_gaps (JD : G →L[ℂ] H) (P : H →L[ℂ] H)
    (BD : G →L⋆[ℂ] G →L[ℂ] ℂ) (hAdj : ∀ x y, conj (BD x y) = BD y x)
    (hNorm : ∀ v, ‖JD v‖ ≤ ‖v‖) {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) :
    let Q := localizedHighDomain JD P
    (∀ v : Q, γ * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re) →
    (∀ v : Q, κ * ‖v‖ ^ 2 ≤ (BD v.val v.val).re) →
    ∃ U : H →L[ℂ] Q, (∀ f (v : Q), BD v.val (U f).val = inner ℂ (JD v.val) f) ∧
      ‖(JD.comp Q.subtypeL).comp U‖ ≤ γ⁻¹ ∧ ‖U‖ ≤ κ⁻¹ := by
  let Q := localizedHighDomain JD P
  let i := Q.subtypeL
  let J := JD.comp i
  let B := ((BD.flip.comp i).flip).comp i
  dsimp only
  intro hGap hB
  have hClosed : IsClosed (Q : Set G) := isClosed_singleton.preimage (P.comp JD).continuous
  letI : CompleteSpace Q := hClosed.completeSpace_coe
  letI : InnerProductSpace ℂ Q := Submodule.innerProductSpace Q
  have hHerm (u v : Q) : conj (B u v) = B v u := hAdj u.val v.val
  have hJ : ‖J‖ ≤ 1 := J.opNorm_le_bound zero_le_one fun v => by
    rw [one_mul]
    exact hNorm v.val
  let U := coerciveWeakSolution J B hκ hB
  have hSolve (f : H) (v : Q) : B v (U f) = inner ℂ (J v) f :=
    coerciveWeakSolution_spec J B hκ hB hHerm f v
  refine ⟨U, hSolve, norm_physicalWeakInverse_le_of_massGap J B U hγ hGap hSolve, ?_⟩
  calc
    ‖U‖ ≤ ‖J‖ / κ := norm_coerciveWeakSolution_le J B hκ hB
    _ ≤ 1 / κ := div_le_div_of_nonneg_right hJ hκ.le
    _ = κ⁻¹ := one_div _

end CoerciveKernel

set_option maxHeartbeats 3000000 in
/-- Solve the supported decoupled form on the closed kernel of its physical
low projection, with both physical and graph operator norm bounds. -/
theorem exists_fullDecoupledDirichletComplement_weakInverse_of_massGap
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (Ω : Set (Positions n)) (P : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n) (E : ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    let JD := fullProductDirichletEmbedding S Ω
    let Q := localizedHighDomain JD P
    let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
    (∀ v : Q, γ * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re) →
    ∃ U : FermionAmbientL2 n →L[ℂ] Q,
      (∀ f (v : Q), BD v.val (U f).val = inner ℂ (JD v.val) f) ∧
      ‖(JD.comp Q.subtypeL).comp U‖ ≤ γ⁻¹ ∧
      ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E γ)⁻¹ := by
  let G := fullProductDirichletFormDomain S Ω
  let JD := fullProductDirichletEmbedding S Ω
  let Q := localizedHighDomain JD P
  let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
  let κ := fullDecoupledComplementCoercivity m₁ m₂ n E γ
  dsimp only
  intro hGap
  letI : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  letI : InnerProductSpace ℂ G := Submodule.innerProductSpace G
  have hκ : 0 < κ := fullDecoupledComplementCoercivity_pos m₁ m₂ n E hγ
  have hB (v : Q) : κ * ‖v‖ ^ 2 ≤ (BD v.val v.val).re := by
    have hm := hGap v
    change γ * ‖fullProductAmbientEmbedding S v.val.val‖ ^ 2 ≤
      (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v.val.val v.val.val).re at hm
    rw [← fullProductFormMass_eq_norm_sq_ambientEmbedding] at hm
    exact fullDecoupledAtEnergyPair_graph_coercive_of_massGap m₁ Y₁ m₂ Y₂ S E hγ v.val.val hm
  have hHerm (u v : G) : conj (BD u v) = BD v u :=
    fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E u.val v.val
  exact exists_localizedHighWeakInverse_of_gaps (G := G) JD P BD hHerm
    (norm_fullProductDirichletEmbedding_apply_le S Ω) hγ hκ hGap hB

set_option maxHeartbeats 3000000 in
/-- A physical low projection at distance less than one from the isolated
product ground projection yields the genuine supported reduced inverse. -/
theorem exists_fullDecoupledAtGroundDirichletComplement_weakInverse_of_gap_and_near_projection
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g : ℝ} (hg : 0 < g) (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g) :
    ∀ (Ω : Set (Positions n)) (K : Submodule ℂ (FermionAmbientL2 n)) [K.HasOrthogonalProjection]
      {η : ℝ}, 0 ≤ η → η < 1 →
      ‖fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ - K.starProjection‖ ≤ η →
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      let γ := g * (1 - η ^ 2)
      let JD := fullProductDirichletEmbedding S Ω
      let Q := localizedHighDomain JD K.starProjection
      let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
      0 < γ ∧ (∀ v : Q, γ * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re) ∧
      ∃ U : FermionAmbientL2 n →L[ℂ] Q,
        (∀ f (v : Q), BD v.val (U f).val = inner ℂ (JD v.val) f) ∧
        ‖(JD.comp Q.subtypeL).comp U‖ ≤ γ⁻¹ ∧
        ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E γ)⁻¹ := by
  intro Ω K _ η hη hη₁ hClose
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let γ := g * (1 - η ^ 2)
  let JD := fullProductDirichletEmbedding S Ω
  let Q := localizedHighDomain JD K.starProjection
  let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
  have hγ : 0 < γ :=
    mul_pos hg (sub_pos.mpr (by simpa only [one_pow] using (sq_lt_sq₀ hη zero_le_one).mpr hη₁))
  have hGapD (v : Q) : γ * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re := by
    have hZero : K.starProjection (fullProductAmbientEmbedding S v.val.val) = 0 := v.property
    have hOrth := K.starProjection_apply_eq_zero_iff.mp hZero
    have h := fullDecoupledAtGround_massGap_of_near_projection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      hg.le hGap K hη hClose v.val.val hOrth
    rw [fullProductFormMass_eq_norm_sq_ambientEmbedding] at h
    exact h
  exact ⟨hγ, hGapD, exists_fullDecoupledDirichletComplement_weakInverse_of_massGap m₁ Y₁ m₂ Y₂ S
    Ω K.starProjection E hγ hGapD⟩

set_option maxHeartbeats 3000000 in
theorem exists_fullDecoupledAtGroundDirichletComplement_weakInverse_of_near_projection
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    ∃ g > 0, ∀ (Ω : Set (Positions n)) (K : Submodule ℂ (FermionAmbientL2 n)) [K.HasOrthogonalProjection]
      {η : ℝ}, 0 ≤ η → η < 1 →
      ‖fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ - K.starProjection‖ ≤ η →
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      let γ := g * (1 - η ^ 2)
      let JD := fullProductDirichletEmbedding S Ω
      let Q := localizedHighDomain JD K.starProjection
      let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
      0 < γ ∧ (∀ v : Q, γ * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re) ∧
      ∃ U : FermionAmbientL2 n →L[ℂ] Q,
        (∀ f (v : Q), BD v.val (U f).val = inner ℂ (JD v.val) f) ∧
        ‖(JD.comp Q.subtypeL).comp U‖ ≤ γ⁻¹ ∧
        ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E γ)⁻¹ := by
  have hNear := exists_fullDecoupledAtGround_massGap_of_near_projection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  obtain ⟨g, hg, hGap⟩ := hNear
  refine ⟨g, hg, ?_⟩
  intro Ω K _ η hη hη₁ hClose
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let γ := g * (1 - η ^ 2)
  let JD := fullProductDirichletEmbedding S Ω
  let Q := localizedHighDomain JD K.starProjection
  let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
  have hγ : 0 < γ :=
    mul_pos hg (sub_pos.mpr (by simpa only [one_pow] using (sq_lt_sq₀ hη zero_le_one).mpr hη₁))
  have hGapD (v : Q) : γ * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re := by
    have hZero : K.starProjection (fullProductAmbientEmbedding S v.val.val) = 0 := v.property
    have hOrth := K.starProjection_apply_eq_zero_iff.mp hZero
    have h := hGap K hη hClose v.val.val hOrth
    rw [fullProductFormMass_eq_norm_sq_ambientEmbedding] at h
    exact h
  exact ⟨hγ, hGapD, exists_fullDecoupledDirichletComplement_weakInverse_of_massGap m₁ Y₁ m₂ Y₂ S
    Ω K.starProjection E hγ hGapD⟩

end Isomerization
