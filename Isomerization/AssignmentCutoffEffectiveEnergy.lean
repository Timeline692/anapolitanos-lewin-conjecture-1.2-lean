import Isomerization.AssignmentCutoffWeakSolution
import Isomerization.AssignmentSchurThreshold

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

set_option maxHeartbeats 4200000 in
/-- An effective energy estimate for the actual occupation Dirichlet bottom.
The low matrix and the high inverse are evaluated on the same physical
cutoff. The comparison uses the unit sphere of the uncut ground span. -/
theorem occupationAssignment_groundEnergy_sub_effectiveMin_le {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {ρ d R : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hR : 0 < R) (hRρ : R / 8 ≤ ρ)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * ρ ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ ρ)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hne : (dirichletTrialEnergies m Y (clusterOccupationSector ρ c q)).Nonempty)
    (K₀ : Submodule ℂ (FermionAmbientL2 n)) [FiniteDimensional ℂ K₀]
    (E : ℝ) (lowModel correctionModel : K₀ → ℂ) {r A B I M g : ℝ} (hg : 0 < g) :
    let G := closedDirichletGroundEnergy m Y (clusterOccupationSector ρ c q)
    let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R
    let T₀ := T.comp K₀.subtypeL
    let K := LinearMap.range T₀.toLinearMap
    let Ω := clusterAssignmentCell ρ c σ
    let D := fullProductDirichletFormDomain S Ω
    letI : InnerProductSpace ℂ D := Submodule.innerProductSpace _
    let JD := fullProductDirichletEmbedding S Ω
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
    let P := cutoffRangeProjection K₀ T
    let Q := HighCellDomain S ρ c σ P
    let J := HighCellCoupling S ρ c σ P
    let F := HighCellInteracting m Y hρ c q hFour σ hσ S hS G
    let F₀ := HighCellDecoupled m Y ν S ρ c σ E
    |G - E| ≤ I * r⁻¹ →
    (∀ u : K₀, ‖u‖ = 1 → |‖T₀ u‖ ^ 2 - 1| ≤ M * r⁻¹ ^ 6) →
    (∀ w : physicalLowComplementFormDomain JD K, g * ‖w‖ ^ 2 ≤ (F w.val w.val).re) →
    ∀ (L : K →L[ℂ] D), (∀ k : K, JD (L k) = k.val) →
    (∀ u : K₀, ‖u‖ = 1 →
      ‖F₀ (L (cutoffRangeMap T₀ u)) (L (cutoffRangeMap T₀ u)) + inner ℂ (T₀ u) (V (T₀ u)) - lowModel u‖ ≤
        A * r⁻¹ ^ 7) →
    ∀ (U : FermionAmbientL2 n →L[ℂ] Q), (∀ t (w : Q), F w.val (U t).val = inner ℂ (J w) t) →
    (∀ u : K₀, ‖u‖ = 1 → ∃ (p : fullProductFormDomain S) (b : FermionAmbientL2 n),
      fullProductAmbientEmbedding S p = u.val ∧
      (∀ w : fullProductFormDomain S, fullDecoupledAtEnergyPair (nuclearFragment m ν false)
        (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
        (nuclearFragmentConfiguration m Y ν true) S E w
        (fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p) =
        inner ℂ (fullProductAmbientEmbedding S w) b) ∧
      ‖inner ℂ (b + V (T₀ u)) (J (U (b + V (T₀ u)))) - correctionModel u‖ ≤ B * r⁻¹ ^ 7) →
    |G - E - sInf {a : ℝ | ∃ u : K₀, ‖u‖ = 1 ∧ a = (lowModel u - correctionModel u).re}| ≤
      (A + I * M + B) * r⁻¹ ^ 7 := by
  dsimp only
  intro hShift hMass hG L hL hLow U hU hHigh
  let G := closedDirichletGroundEnergy m Y (clusterOccupationSector ρ c q)
  let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R
  let T₀ := T.comp K₀.subtypeL
  let K := LinearMap.range T₀.toLinearMap
  let Ω := clusterAssignmentCell ρ c σ
  let D := fullProductDirichletFormDomain S Ω
  let JD := fullProductDirichletEmbedding S Ω
  let F := HighCellInteracting m Y hρ c q hFour σ hσ S hS G
  let F₀ := HighCellDecoupled m Y ν S ρ c σ E
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  letI : InnerProductSpace ℂ D := Submodule.innerProductSpace _
  letI : CompleteSpace D := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  let low (u : K₀) := F₀ (L (cutoffRangeMap T₀ u)) (L (cutoffRangeMap T₀ u)) + inner ℂ (T₀ u) (V (T₀ u))
  have hF := occupationAssignmentInteractingAtEnergyPair_hermitian m Y hρ c q hFour σ hσ S hS G
  have hGround := occupationAssignmentAtGround_formHasNormalizedZero m Y hρ c q hFour σ hσ S hS hne
  refine abs_sub_effective_min_of_cutoff_weakSolutions JD T₀ L hL F hF hGround hg hG low lowModel
    correctionModel G E hShift hMass ?_ hLow ?_
  · intro u _
    let k : K := cutoffRangeMap T₀ u
    let v := L k
    have hPhys : JD v = T₀ u := hL k
    calc
      F v v = ((E - G : ℝ) : ℂ) * ((‖JD v‖ ^ 2 : ℝ) : ℂ) + (F₀ v v + inner ℂ (JD v) (V (JD v))) :=
        occupationAssignmentInteracting_diagonal_shift m Y ν hρ hd c q hsep hFour hY σ hσ S hS E G v
      _ = _ := by rw [hPhys]
  · intro u hu
    refine Exists.elim (hHigh u hu) (fun p hData => Exists.elim hData fun b h => ?_)
    have hSolution := occupationAssignment_cutoff_weakSolution m Y ν hρ hd hR hRρ c q hsep hFour hY
      σ hσ S hS K₀ E G p u b h.1 L hL (fun v => hF v v) U hU h.2.1
    refine Exists.elim hSolution fun z hz => ⟨z, hz.1, ?_⟩
    exact (congrArg (fun a : ℂ => ‖a - correctionModel u‖ ≤ B * r⁻¹ ^ 7) hz.2).mpr h.2.2

end Isomerization
