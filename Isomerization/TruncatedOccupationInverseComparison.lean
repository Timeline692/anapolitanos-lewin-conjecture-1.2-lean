import Isomerization.OccupationThresholdInverseComparison
import Isomerization.TruncatedOccupationProductComplement

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

/-- A common positive lower bound on both mass gaps gives a uniform
inverse-distance constant in the physical resolvent comparison. -/
theorem occupationInverseComparison_bound_le_inv_distance (m : Molecule) (n : ℕ)
    {r d g γ k L shift : ℝ} (hr : 0 < r) (hrd : r ≤ 2 * d)
    (hk : 0 < k) (hkg : k ≤ g) (hkγ : k ≤ γ) (hshift : |shift| ≤ L / r) :
    (clusterCrossNormBound m n d + |shift|) / (γ * g) ≤
      ((((n : ℝ) + (m.electrons : ℝ)) ^ 2 + L) / k ^ 2) / r := by
  let C := ((n : ℝ) + (m.electrons : ℝ)) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hδ : clusterCrossNormBound m n d ≤ C / r :=
    div_le_div_of_nonneg_left hC hr hrd
  have hsum : clusterCrossNormBound m n d + |shift| ≤ (C + L) / r := by
    rw [add_div]
    exact add_le_add hδ hshift
  have hsum₀ : 0 ≤ (C + L) / r :=
    (add_nonneg (div_nonneg hC (hr.trans_le hrd).le) (abs_nonneg _)).trans hsum
  have hden : k ^ 2 ≤ γ * g := by
    rw [pow_two]
    exact mul_le_mul hkγ hkg hk.le (hk.le.trans hkγ)
  have hk₂ : 0 < k ^ 2 := pow_pos hk _
  calc
    _ ≤ ((C + L) / r) / (γ * g) := div_le_div_of_nonneg_right hsum (hk₂.le.trans hden)
    _ ≤ ((C + L) / r) / k ^ 2 := div_le_div_of_nonneg_left hsum₀ hk₂ hden
    _ = _ := div_right_comm _ _ _

section

variable {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
  (σ : Fin n → Bool) (S : Finset (Fin n))

local notation "m₁" => nuclearFragment m ν false
local notation "m₂" => nuclearFragment m ν true
local notation "Y₁" => nuclearFragmentConfiguration m Y ν false
local notation "Y₂" => nuclearFragmentConfiguration m Y ν true
local notation "d₁" => Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)
local notation "d₂" => Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))

set_option maxHeartbeats 3000000 in
/-- The physical second resolvent identity on the same truncated product
complement, with an explicit loss of gap from the cutoff tensors. -/
theorem truncatedOccupationProductComplement_inverseComparison_of_gapAt
    (A : Fin d₁ → Lp ℂ 2 (spinPositionMeasure S.card))
    (B : Fin d₂ → Lp ℂ 2 (spinPositionMeasure (n - S.card)))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {η ξ : ℝ} (hη : 0 ≤ η)
    (hA : ∀ i, ‖coulombGroundBasisJointOfBinding m₁ Y₁ hb₁ i - A i‖ ≤ η)
    (hB : ∀ j, ‖coulombGroundBasisJointOfBinding m₂ Y₂ hb₂ j - B j‖ ≤ ξ)
    (hS : S = electronicRegionIndices (some ∘ σ) false) {g : ℝ} (hg : 0 ≤ g)
    (hGap : ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ)
    (hε : 0 < g * (1 - productCutoffErrorSq d₁ d₂ η ξ))
    (hγ : 0 < g * (1 - productCutoffErrorSq d₁ d₂ η ξ) - clusterCrossNormBound m n d - shift) :
    let g' := g * (1 - productCutoffErrorSq d₁ d₂ η ξ)
    let δ := clusterCrossNormBound m n d
    let γ := g' - δ - shift
    let E := clusterOccupationThreshold m Y ν q
    let D := closedTruncatedOccupationProductComplementFormDomain σ S A B R c q
    let J := (formEmbedding n).comp (Submodule.subtypeL D)
    let W := occupationCrossShiftOperator m Y ν hd c q hsep hY shift
    ∃ U U₀ : FermionHilbertL2 n →L[ℂ] D,
      (∀ f (v : D), occupationInteractingAtEnergyPair m Y n (E + shift) v.val (U f).val =
        inner ℂ (formEmbedding n v.val) f) ∧
      (∀ f (v : D), occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E v.val (U₀ f).val =
        inner ℂ (formEmbedding n v.val) f) ∧
      J.comp U - J.comp U₀ = -(J.comp U).comp (W.comp (J.comp U₀)) ∧
      ‖J.comp U - J.comp U₀‖ ≤ (δ + |shift|) / (γ * g') := by
  dsimp only
  apply occupationThresholdInverseComparison_of_massGaps m Y ν hd c q hsep hY _
    (isClosed_closedTruncatedOccupationProductComplementFormDomain σ S A B R c q)
    (clusterOccupationThreshold m Y ν q) shift hγ hε
  · exact fun u hu => occupationInteractingAtEnergyPair_massGap_on_truncatedComplement m Y ν σ S A B
      hb₁ hb₂ hη hA hB hS hg hGap hR hd c q hσ hsep hFour hY shift u hu
  · intro u hu
    rw [occupationDecoupledAtEnergyPair_diag_re]
    exact closedOccupationDecoupledPair_massGap_on_truncatedComplement m Y ν σ S A B
      hb₁ hb₂ hη hA hB hS hg hGap hR hd c q hσ hsep hFour hY u hu

end

end Isomerization
