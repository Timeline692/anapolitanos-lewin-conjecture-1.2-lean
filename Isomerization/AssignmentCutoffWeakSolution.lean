import Isomerization.CutoffSchurThreshold
import Isomerization.DomainBridge
import Isomerization.HighBlockSchur
import Isomerization.OccupationCutoffNormalizedTrial

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The scaled graph cutoff lies in the Dirichlet domain for this assignment. -/
theorem fullProductScaledGroundBallFormCutoff_mem_assignment
    (c : Bool → Spatial) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    {R ρ : ℝ} (hR : 0 < R) (hRρ : R / 8 ≤ ρ) (p : fullProductFormDomain S) :
    fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p ∈
      fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ) := by
  let centers : Positions n := fun i => if i ∈ S then c false else c true
  exact fullProductScalarMultiplier_mem_fullProductDirichletFormDomain S (scaledProductBallCutoff centers R)
    (scaledProductBallCutoff_contDiff centers R)
    (scaledProductBallCutoff_blockPerm S (c false) (c true) R)
    (scaledProductBallCutoff_norm_le_one centers R)
    ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 centers hR).1
    (clusterAssignmentCell ρ c σ) (scaledProductBallCutoff_nonzero_mem_assignment c σ S hS hR hRρ) p

set_option maxHeartbeats 1500000 in
/-- Any Dirichlet lift of a cutoff ground vector has the same graph value
as cutting off its unlocalized lift. -/
theorem fullProductDirichletLift_cutoffRangeMap_val
    (c : Bool → Spatial) (σ : Fin n → Bool) (S : Finset (Fin n))
    {R ρ : ℝ} (hR : 0 < R) (K₀ : Submodule ℂ (FermionAmbientL2 n))
    (u : K₀) (p : fullProductFormDomain S) (hp : fullProductAmbientEmbedding S p = u.val) :
    let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R
    let T₀ := T.comp K₀.subtypeL
    let K := LinearMap.range T₀.toLinearMap
    let Ω := clusterAssignmentCell ρ c σ
    ∀ (L : K →L[ℂ] fullProductDirichletFormDomain S Ω),
      (∀ k : K, fullProductDirichletEmbedding S Ω (L k) = k.val) →
      (L (cutoffRangeMap T₀ u)).val = fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p := by
  dsimp only
  intro L hL
  apply fullProductAmbientEmbedding_injective S
  exact (hL _).trans ((fullProductScaledGroundBallFormCutoff_ambient S (c false) (c true) hR p).trans
    (congrArg (ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R) hp)).symm

set_option maxHeartbeats 3000000 in
/-- Transfer a high inverse vector to the exact physical complement of the
cutoff range. Its quadratic value is the pairing of the actual kinetic and
Coulomb source with the physical high inverse. -/
theorem occupationAssignment_cutoff_weakSolution
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {ρ d R : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hR : 0 < R) (hRρ : R / 8 ≤ ρ)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * ρ ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ ρ)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (K₀ : Submodule ℂ (FermionAmbientL2 n)) [FiniteDimensional ℂ K₀]
    (E G : ℝ) (p : fullProductFormDomain S) (u : K₀) (b : FermionAmbientL2 n)
    (hp : fullProductAmbientEmbedding S p = u.val) :
    let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R
    let T₀ := T.comp K₀.subtypeL
    let K := LinearMap.range T₀.toLinearMap
    let Ω := clusterAssignmentCell ρ c σ
    let D := fullProductDirichletFormDomain S Ω
    letI : InnerProductSpace ℂ D := Submodule.innerProductSpace _
    let JD := fullProductDirichletEmbedding S Ω
    let P := cutoffRangeProjection K₀ T
    let Q := HighCellDomain S ρ c σ P
    let J := HighCellCoupling S ρ c σ P
    let F := HighCellInteracting m Y hρ c q hFour σ hσ S hS G
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
    let x := b + V (T₀ u)
    ∀ (L : K →L[ℂ] D), (∀ k : K, JD (L k) = k.val) →
      (∀ v : D, conj (F v v) = F v v) → ∀ (U : FermionAmbientL2 n →L[ℂ] Q),
        (∀ t (w : Q), F w.val (U t).val = inner ℂ (J w) t) →
        (∀ w : fullProductFormDomain S, fullDecoupledAtEnergyPair (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) S E w
          (fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p) =
          inner ℂ (fullProductAmbientEmbedding S w) b) →
        ∃ z : physicalLowComplementFormDomain JD K,
          (∀ w : physicalLowComplementFormDomain JD K, F w.val z.val = F w.val (L (cutoffRangeMap T₀ u))) ∧
          F z.val z.val = inner ℂ x (J (U x)) := by
  dsimp only
  intro L hL hF U hU hWeak
  let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R
  let T₀ := T.comp K₀.subtypeL
  let K := LinearMap.range T₀.toLinearMap
  let Ω := clusterAssignmentCell ρ c σ
  let D := fullProductDirichletFormDomain S Ω
  letI : InnerProductSpace ℂ D := Submodule.innerProductSpace _
  let JD := fullProductDirichletEmbedding S Ω
  let P := cutoffRangeProjection K₀ T
  let Q := HighCellDomain S ρ c σ P
  let J := HighCellCoupling S ρ c σ P
  let F := HighCellInteracting m Y hρ c q hFour σ hσ S hS G
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  let x := b + V (T₀ u)
  letI : FiniteDimensional ℂ K := Module.Finite.range T₀.toLinearMap
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  have hDomain : Q = physicalLowComplementFormDomain JD K := by
    change localizedHighDomain JD P = _
    rw [show P = K.starProjection from cutoffRangeProjection_eq_starProjection K₀ T]
    exact localizedHighDomain_starProjection_eq JD K
  let k := cutoffRangeMap T₀ u
  let v : fullProductDirichletFormDomain S Ω :=
    ⟨fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p,
      fullProductScaledGroundBallFormCutoff_mem_assignment c σ S hS hR hRρ p⟩
  have hPhys : JD v = T₀ u :=
    (fullProductScaledGroundBallFormCutoff_ambient S (c false) (c true) hR p).trans (congrArg T hp)
  have hLift : v = L k := by
    apply Subtype.ext
    exact (fullProductDirichletLift_cutoffRangeMap_val c σ S (ρ := ρ) hR K₀ u p hp L hL).symm
  have hMem : JD v ∈ K := hPhys.symm ▸ k.property
  let z : physicalLowComplementFormDomain JD K := ⟨(U x).val, hDomain ▸ (U x).property⟩
  have hPair : F z.val z.val = inner ℂ x (J (U x)) :=
    (hF z.val).symm.trans ((congrArg (starRingEnd ℂ) (hU x (U x))).trans (inner_conj_symm _ _))
  refine ⟨z, fun w => ?_, hPair⟩
  let wQ : Q := ⟨w.val, hDomain.symm ▸ w.property⟩
  have hSrc := occupationAssignmentInteracting_high_low_eq_physicalSource
    m Y ν hρ hd c q hsep hFour hY σ hσ S hS E (G - E) w.val v K b hMem w.property (hWeak w.val.val)
  have hShift : E + (G - E) = G := by ring
  have hForm := congrArg (fun E' => HighCellInteracting m Y hρ c q hFour σ hσ S hS E' w.val v) hShift
  calc
    F w.val z.val = inner ℂ (JD w.val) x := hU x wQ
    _ = inner ℂ (JD w.val) (b + V (JD v)) := (congrArg (fun f => inner ℂ (JD w.val) (b + V f)) hPhys).symm
    _ = F w.val v := hSrc.symm.trans hForm
    _ = F w.val (L k) := congrArg (F w.val) hLift

end Isomerization
