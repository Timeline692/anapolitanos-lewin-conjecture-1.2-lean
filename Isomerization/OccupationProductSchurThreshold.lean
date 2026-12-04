import Isomerization.OccupationProductLowSpace
import Isomerization.OccupationSchurThreshold

open Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

section

variable {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
  (σ : Fin n → Bool) (S : Finset (Fin n))

local notation "m₁" => nuclearFragment m ν false
local notation "m₂" => nuclearFragment m ν true
local notation "Y₁" => nuclearFragmentConfiguration m Y ν false
local notation "Y₂" => nuclearFragmentConfiguration m Y ν true
local notation "d₁" => Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)
local notation "d₂" => Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))

local instance productSchur_completeFormSpace (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n) :
    CompleteSpace (OccupationFormSpace R c q) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

local instance productSchur_innerProductSpace (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n) :
    InnerProductSpace ℂ (OccupationFormSpace R c q) :=
  Submodule.innerProductSpace (closedDirichletFormDomain (clusterOccupationSector R c q))

set_option maxHeartbeats 4500000 in
/-- At the actual Dirichlet occupation energy the finite Schur form obtained
from supported approximate ground tensors is nonnegative with a nonzero kernel. -/
theorem occupationProductSchur_at_ground_has_kernel
    (v : Fin d₁ → sobolevGraphClosure S.card) (w : Fin d₂ → sobolevGraphClosure (n - S.card))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {η ξ : ℝ} (hη : 0 ≤ η)
    (hA : ∀ i, ‖coulombGroundBasisJointOfBinding m₁ Y₁ hb₁ i - fermionFormJointL2 S.card (v i)‖ ≤ η)
    (hB : ∀ j, ‖coulombGroundBasisJointOfBinding m₂ Y₂ hb₂ j - fermionFormJointL2 (n - S.card) (w j)‖ ≤ ξ)
    (hS : S = electronicRegionIndices (some ∘ σ) false) {g : ℝ} (hg : 0 ≤ g)
    (hGap : ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (hv : ∀ i, v i ∈ closedDirichletFormDomain (Metric.ball (fun _ : Fin S.card => c false) R))
    (hw : ∀ j, w j ∈ closedDirichletFormDomain (Metric.ball (fun _ : Fin (n - S.card) => c true) R))
    (hne : (dirichletTrialEnergies m Y (clusterOccupationSector R c q)).Nonempty)
    (hγ : 0 < g * (1 - productCutoffErrorSq d₁ d₂ η ξ) - clusterCrossNormBound m n d -
      (closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) - clusterOccupationThreshold m Y ν q)) :
    let E := closedDirichletGroundEnergy m Y (clusterOccupationSector R c q)
    let γ := g * (1 - productCutoffErrorSq d₁ d₂ η ξ) - clusterCrossNormBound m n d -
      (E - clusterOccupationThreshold m Y ν q)
    let α := occupationEnergyCoercivityConstant m Y n E γ
    let hα := occupationEnergyCoercivityConstant_pos m Y n E hγ
    let J := occupationFormEmbedding R c q
    let F := restrictOccupationForm R c q (occupationInteractingAtEnergyPair m Y n E)
    ∃ P : Submodule ℂ (FermionHilbertL2 n), FiniteDimensional ℂ P ∧
      ∃ L : P →L[ℂ] OccupationFormSpace R c q,
        (∀ p : P, J (L p) = p.val) ∧
        ∃ hG : ∀ u : physicalLowComplementFormDomain J P,
            α * ‖u‖ ^ 2 ≤ (physicalSchurComplementPair J P F u u).re,
          let C := @physicalSchurPair (OccupationFormSpace R c q) (FermionHilbertL2 n) _
            (productSchur_innerProductSpace R c q) _ _ (productSchur_completeFormSpace R c q) J P L F α hα hG
          (∀ r p, conj (C r p) = C p r) ∧ (∀ p, 0 ≤ (C p p).re) ∧
            ∃ p : P, p ≠ 0 ∧ ∀ r : P, C r p = 0 := by
  let E := closedDirichletGroundEnergy m Y (clusterOccupationSector R c q)
  let shift := E - clusterOccupationThreshold m Y ν q
  let γ := g * (1 - productCutoffErrorSq d₁ d₂ η ξ) - clusterCrossNormBound m n d - shift
  let D := OccupationFormSpace R c q
  let j : D →ₗᵢ[ℂ] sobolevGraphClosure n :=
    (closedDirichletFormDomain (clusterOccupationSector R c q)).subtypeₗᵢ
  let F : D →L⋆[ℂ] D →L[ℂ] ℂ := restrictOccupationForm R c q (occupationInteractingAtEnergyPair m Y n E)
  let J := occupationFormEmbedding R c q
  let A (i : Fin d₁) := fermionFormJointL2 S.card (v i)
  let B (j : Fin d₂) := fermionFormJointL2 (n - S.card) (w j)
  let Q := closedTruncatedOccupationProductComplementFormDomain σ S A B R c q
  obtain ⟨P, hP, L, hL, hOrth⟩ := exists_supportedOccupationProduct_lowSpace hR hFour q σ hσ S hS v w hv hw
  letI : FiniteDimensional ℂ P := hP
  have hMass (u : physicalLowComplementFormDomain J P) :
      γ * closedMass u.val.val ≤ (occupationInteractingAtEnergyPair m Y n E u.val.val u.val.val).re := by
    have hmem : u.val.val ∈ Q := (hOrth u.val).mpr u.property
    have h := occupationInteractingAtEnergyPair_massGap_on_truncatedComplement m Y ν σ S A B
      hb₁ hb₂ hη hA hB hS hg hGap hR hd c q hσ hsep hFour hY shift u.val.val hmem
    dsimp only at h
    have hE : clusterOccupationThreshold m Y ν q + shift = E := by dsimp only [shift]; ring
    rw [hE] at h
    exact h
  have hj : range j = (closedDirichletFormDomain (clusterOccupationSector R c q) : Set (sobolevGraphClosure n)) := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hu
      exact ⟨⟨u, hu⟩, rfl⟩
  exact ⟨P, hP, L, hL, occupationSchur_at_ground_has_kernel m Y R c q hne j hj J
    (fun _ => rfl) P L hL F (fun _ _ => rfl) hγ hMass⟩

end

end Isomerization
