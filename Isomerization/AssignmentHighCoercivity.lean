import Isomerization.DomainBridge
import Isomerization.HighBlockSchur
import Isomerization.OccupationProductComplement

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

set_option maxHeartbeats 16000000 in
/-- The decoupled mass gap on the exact cutoff complement survives the cross
interaction and the physical energy shift. The assignment graph isometry
then gives graph coercivity for the physical Schur form on that complement. -/
theorem occupationAssignmentCutoffComplement_coercive
    {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * ρ ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ ρ)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (K₀ : Submodule ℂ (FermionAmbientL2 n)) [FiniteDimensional ℂ K₀]
    (T : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n)
    (E G : ℝ) {g : ℝ} (hg : 0 < g)
    (hSmall : clusterCrossNormBound m n d + |G - E| ≤ g / 4)
    (hGap : ∀ w : HighCellDomain S ρ c σ (cutoffRangeProjection K₀ T),
      (g / 2) * ‖HighCellEmbedding S ρ c σ w.val‖ ^ 2 ≤
        (HighCellDecoupled m Y ν S ρ c σ E w.val w.val).re) :
    let K := LinearMap.range (T.comp K₀.subtypeL).toLinearMap
    let J := HighCellEmbedding S ρ c σ
    let F := HighCellInteracting m Y hρ c q hFour σ hσ S hS G
    let α := occupationEnergyCoercivityConstant m Y n G (g / 4)
    letI : InnerProductSpace ℂ (fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ)) :=
      Submodule.innerProductSpace _
    0 < α ∧ ∀ w : physicalLowComplementFormDomain J K,
      α * ‖w‖ ^ 2 ≤ (F w.val w.val).re := by
  let K := LinearMap.range (T.comp K₀.subtypeL).toLinearMap
  let J := HighCellEmbedding S ρ c σ
  let F := HighCellInteracting m Y hρ c q hFour σ hσ S hS G
  let F₀ := HighCellDecoupled m Y ν S ρ c σ E
  let δ := clusterCrossNormBound m n d + |G - E|
  let α := occupationEnergyCoercivityConstant m Y n G (g / 4)
  letI : FiniteDimensional ℂ K := Module.Finite.range (T.comp K₀.subtypeL).toLinearMap
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  letI : InnerProductSpace ℂ (fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ)) :=
    Submodule.innerProductSpace _
  have hDomain : HighCellDomain S ρ c σ (cutoffRangeProjection K₀ T) =
      physicalLowComplementFormDomain J K := by
    change localizedHighDomain J (cutoffRangeProjection K₀ T) = _
    rw [cutoffRangeProjection_eq_starProjection]
    exact localizedHighDomain_starProjection_eq J K
  have hγ : 0 < g / 4 := by positivity
  change 0 < α ∧ ∀ w : physicalLowComplementFormDomain J K,
    α * ‖w‖ ^ 2 ≤ (F w.val w.val).re
  refine ⟨occupationEnergyCoercivityConstant_pos m Y n G hγ, fun w => ?_⟩
  let v : HighCellDomain S ρ c σ (cutoffRangeProjection K₀ T) :=
    ⟨w.val, hDomain.symm ▸ w.property⟩
  have hDec : (g / 2) * ‖J w.val‖ ^ 2 ≤ (F₀ w.val w.val).re := hGap v
  have hDiff := norm_occupationAssignmentInteracting_sub_decoupled_apply_le
    m Y ν hρ hd c q hsep hFour hY σ hσ S hS E (G - E) w.val w.val
  have hShift : E + (G - E) = G := by ring
  dsimp only at hDiff
  rw [hShift] at hDiff
  have hDiff' : ‖F w.val w.val - F₀ w.val w.val‖ ≤ δ * ‖J w.val‖ ^ 2 := by
    simpa only [pow_two, mul_assoc] using hDiff
  have hRe : (F₀ w.val w.val).re - (F w.val w.val).re ≤ δ * ‖J w.val‖ ^ 2 := by
    have h := (Complex.abs_re_le_norm (F w.val w.val - F₀ w.val w.val)).trans hDiff'
    rw [Complex.sub_re] at h
    simpa only [neg_sub] using
      (neg_le_abs ((F w.val w.val).re - (F₀ w.val w.val).re)).trans h
  have hLoss : δ * ‖J w.val‖ ^ 2 ≤ (g / 4) * ‖J w.val‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hSmall (sq_nonneg _)
  have hMass : (g / 4) * ‖J w.val‖ ^ 2 ≤ (F w.val w.val).re := by
    linarith only [hDec, hRe, hLoss]
  let j := occupationAssignmentGraphEquiv hρ hFour q σ hσ S hS
  let u := (j.symm w.val).val
  have hNorm : ‖formEmbedding n u‖ = ‖J w.val‖ :=
    occupationAssignmentGraphEquiv_symm_physicalNorm hρ c q hFour σ hσ S hS w.val
  have hMass' : (g / 4) * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n G u u).re := by
    rw [closedMass_eq_norm_sq_formEmbedding, hNorm]
    exact hMass
  have hCoercive := occupationInteractingAtEnergyPair_graph_coercive_of_massGap m Y G hγ u hMass'
  have hGraphNorm : ‖u‖ = ‖w‖ := j.symm.norm_map w.val
  rw [hGraphNorm] at hCoercive
  exact hCoercive

end Isomerization
