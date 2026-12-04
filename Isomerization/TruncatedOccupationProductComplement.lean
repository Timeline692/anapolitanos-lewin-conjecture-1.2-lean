import Isomerization.ClusterCutoffGram
import Isomerization.OccupationProductComplement

open MeasureTheory Set
open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

section ProductSpan

variable {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The span of the elementary products of two families in physical (L^2). -/
def l2ProductTensorSpan (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν) :
    Submodule ℂ (Lp ℂ 2 (μ.prod ν)) :=
  Submodule.span ℂ (Set.range fun ij : ι × κ => l2ProductTensor (a ij.1) (b ij.2))

/-- The squared coefficient error bound for truncated product bases. -/
def productCutoffErrorSq (d₁ d₂ : ℕ) (η ξ : ℝ) : ℝ :=
  (d₁ : ℝ) * (d₂ : ℝ) * (η + ξ + η * ξ) ^ 2

theorem l2ProductTensor_innerWeight_le_of_mem_orthogonal [Fintype ι] [Fintype κ]
    (a a' : ι → Lp ℂ 2 μ) (b b' : κ → Lp ℂ 2 ν)
    (haUnit : ∀ i, ‖a i‖ = 1) (hbUnit : ∀ j, ‖b j‖ = 1)
    {η ξ : ℝ} (hη : 0 ≤ η)
    (ha : ∀ i, ‖a i - a' i‖ ≤ η) (hb : ∀ j, ‖b j - b' j‖ ≤ ξ)
    {z : Lp ℂ 2 (μ.prod ν)} (hz : z ∈ (l2ProductTensorSpan a' b')ᗮ) :
    (∑ i, ∑ j, ‖inner ℂ (l2ProductTensor (a i) (b j)) z‖ ^ 2) ≤
      productCutoffErrorSq (Fintype.card ι) (Fintype.card κ) η ξ * ‖z‖ ^ 2 := by
  have hentry (i : ι) (j : κ) :
      ‖inner ℂ (l2ProductTensor (a i) (b j)) z‖ ^ 2 ≤ (η + ξ + η * ξ) ^ 2 * ‖z‖ ^ 2 := by
    let q := l2ProductTensor (a i) (b j)
    let q' := l2ProductTensor (a' i) (b' j)
    have hq' : q' ∈ l2ProductTensorSpan a' b' := Submodule.subset_span ⟨(i, j), rfl⟩
    have hzero := (Submodule.mem_orthogonal _ _).mp hz q' hq'
    have hdist : ‖q - q'‖ ≤ η + ξ + η * ξ := by
      have h := norm_l2ProductTensor_sub_le_of_relative_errors (a i) (a' i) (b j) (b' j) hη
        (by simpa only [haUnit i, mul_one] using ha i)
        (by simpa only [hbUnit j, mul_one] using hb j)
      simpa only [norm_l2ProductTensor, haUnit i, hbUnit j, mul_one] using h
    have hinner : ‖inner ℂ q z‖ ≤ (η + ξ + η * ξ) * ‖z‖ := by
      calc
        _ = ‖inner ℂ (q - q') z‖ := by rw [inner_sub_left, hzero, sub_zero]
        _ ≤ ‖q - q'‖ * ‖z‖ := norm_inner_le_norm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hinner 2
  calc
    _ ≤ ∑ _ : ι, ∑ _ : κ, (η + ξ + η * ξ) ^ 2 * ‖z‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, productCutoffErrorSq]; ring

end ProductSpan

variable {n : ℕ}

set_option maxHeartbeats 850000 in
theorem twoFragmentGroundWeightOfBinding_le_of_orthogonal_truncated
    (mL : Molecule) (YL : Configuration mL) (mR : Molecule) (YR : Configuration mR)
    (S : Finset (Fin n))
    (hL : FragmentBindingCondition mL YL S.card) (hR : FragmentBindingCondition mR YR (n - S.card))
    (A : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace mL YL S.card)) →
      Lp ℂ 2 (spinPositionMeasure S.card))
    (B : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace mR YR (n - S.card))) →
      Lp ℂ 2 (spinPositionMeasure (n - S.card)))
    {η ξ : ℝ} (hη : 0 ≤ η)
    (hA : ∀ i, ‖coulombGroundBasisJointOfBinding mL YL hL i - A i‖ ≤ η)
    (hB : ∀ j, ‖coulombGroundBasisJointOfBinding mR YR hR j - B j‖ ≤ ξ)
    {z : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))}
    (hz : z ∈ (l2ProductTensorSpan A B)ᗮ) :
    twoFragmentGroundWeightOfBinding mL YL mR YR S hL hR z ≤ productCutoffErrorSq
      (Module.finrank ℂ (coulombHamiltonianGroundEigenspace mL YL S.card))
      (Module.finrank ℂ (coulombHamiltonianGroundEigenspace mR YR (n - S.card))) η ξ * ‖z‖ ^ 2 := by
  let a := coulombGroundBasisJointOfBinding mL YL hL
  let b := coulombGroundBasisJointOfBinding mR YR hR
  have ha : ∀ i, ‖a i‖ = 1 := (coulombGroundBasisJointOfBinding_orthonormal mL YL hL).norm_eq_one
  have hb : ∀ j, ‖b j‖ = 1 := (coulombGroundBasisJointOfBinding_orthonormal mR YR hR).norm_eq_one
  unfold twoFragmentGroundWeightOfBinding
  simpa only [Fintype.card_fin] using
    l2ProductTensor_innerWeight_le_of_mem_orthogonal a A b B ha hb hη hA hB hz

/-- The closed occupation form domain orthogonal to the truncated product
vectors in its normalized representative. -/
def closedTruncatedOccupationProductComplementFormDomain {ι κ : Type*} (σ : Fin n → Bool)
    (S : Finset (Fin n)) (A : ι → Lp ℂ 2 (spinPositionMeasure S.card))
    (B : κ → Lp ℂ 2 (spinPositionMeasure (n - S.card)))
    (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n) :
    Submodule ℂ (sobolevGraphClosure n) :=
  closedDirichletFormDomain (clusterOccupationSector R c q) ⊓
    (l2ProductTensorSpan A B)ᗮ.comap (occupationRepresentativeProductMap R c q σ S).toLinearMap

theorem isClosed_closedTruncatedOccupationProductComplementFormDomain {ι κ : Type*} (σ : Fin n → Bool)
    (S : Finset (Fin n)) (A : ι → Lp ℂ 2 (spinPositionMeasure S.card))
    (B : κ → Lp ℂ 2 (spinPositionMeasure (n - S.card)))
    (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n) :
    IsClosed (closedTruncatedOccupationProductComplementFormDomain σ S A B R c q :
      Set (sobolevGraphClosure n)) :=
  (Submodule.isClosed_topologicalClosure _).inter
    ((Submodule.isClosed_orthogonal _).preimage (occupationRepresentativeProductMap R c q σ S).continuous)

section Occupation

variable (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
  (σ : Fin n → Bool) (S : Finset (Fin n))

local notation "m₁" => nuclearFragment m ν false
local notation "m₂" => nuclearFragment m ν true
local notation "Y₁" => nuclearFragmentConfiguration m Y ν false
local notation "Y₂" => nuclearFragmentConfiguration m Y ν true
local notation "d₁" => Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)
local notation "d₂" => Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))

variable (A : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace
      (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)) →
    Lp ℂ 2 (spinPositionMeasure S.card))
  (B : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card))) →
    Lp ℂ 2 (spinPositionMeasure (n - S.card)))

variable (hb₁ : FragmentBindingCondition (nuclearFragment m ν false)
    (nuclearFragmentConfiguration m Y ν false) S.card)
  (hb₂ : FragmentBindingCondition (nuclearFragment m ν true)
    (nuclearFragmentConfiguration m Y ν true) (n - S.card))
  {η ξ : ℝ} (hη : 0 ≤ η)
  (hA : ∀ i, ‖coulombGroundBasisJointOfBinding (nuclearFragment m ν false)
    (nuclearFragmentConfiguration m Y ν false) hb₁ i - A i‖ ≤ η)
  (hB : ∀ j, ‖coulombGroundBasisJointOfBinding (nuclearFragment m ν true)
    (nuclearFragmentConfiguration m Y ν true) hb₂ j - B j‖ ≤ ξ)

include hη hA hB

set_option maxHeartbeats 1400000 in
theorem twoFragmentGroundWeightOfBinding_le_of_mem_truncatedComplement
    {R : ℝ} (hR : 0 < R) (c : Bool → Spatial)
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    {u : sobolevGraphClosure n}
    (hu : u ∈ closedTruncatedOccupationProductComplementFormDomain σ S A B R c q) :
    twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      (occupationRepresentativeProductMap R c q σ S u) ≤
      productCutoffErrorSq d₁ d₂ η ξ * closedMass u := by
  have hOrth : occupationRepresentativeProductMap R c q σ S u ∈ (l2ProductTensorSpan A B)ᗮ := hu.2
  rw [← occupationRepresentativeProductMap_norm_sq hR hFour q σ hσ S hu.1]
  exact twoFragmentGroundWeightOfBinding_le_of_orthogonal_truncated m₁ Y₁ m₂ Y₂ S hb₁ hb₂ A B
    hη hA hB hOrth

set_option maxHeartbeats 1800000 in
/-- The decoupled gap survives on the complement of clipped product tensors,
with a loss given by their coefficient error. -/
theorem closedOccupationDecoupledPair_massGap_on_truncatedComplement
    (hS : S = electronicRegionIndices (some ∘ σ) false) {g : ℝ} (hg : 0 ≤ g)
    (hGap : ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u : sobolevGraphClosure n)
    (hu : u ∈ closedTruncatedOccupationProductComplementFormDomain σ S A B R c q) :
    g * (1 - productCutoffErrorSq d₁ d₂ η ξ) * closedMass u ≤
      (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u).re -
        clusterOccupationThreshold m Y ν q * closedMass u := by
  have hDec := hGap hR hd c q hσ hsep hFour hY u hu.1
  dsimp only at hDec
  have hThreshold := clusterOccupationThreshold_bool_eq_twoFragmentEnergy m Y ν σ q hσ
  dsimp only at hThreshold
  rw [← hS] at hThreshold
  rw [← hThreshold] at hDec
  have hwt := twoFragmentGroundWeightOfBinding_le_of_mem_truncatedComplement
    m Y ν σ S A B hb₁ hb₂ hη hA hB hR c hFour q hσ hu
  refine le_trans ?_ hDec
  rw [mul_assoc, sub_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hwt _) hg

set_option maxHeartbeats 1800000 in
theorem occupationInteractingAtEnergyPair_massGap_on_truncatedComplement
    (hS : S = electronicRegionIndices (some ∘ σ) false) {g : ℝ} (hg : 0 ≤ g)
    (hGap : ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ)
    (u : sobolevGraphClosure n)
    (hu : u ∈ closedTruncatedOccupationProductComplementFormDomain σ S A B R c q) :
    let γ := g * (1 - productCutoffErrorSq d₁ d₂ η ξ) - clusterCrossNormBound m n d - shift
    let E := clusterOccupationThreshold m Y ν q + shift
    γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n E u u).re := by
  exact occupationInteractingAtEnergyPair_massGap_of_decoupled m Y ν hd c q hsep hY
    (clusterOccupationThreshold m Y ν q) (g * (1 - productCutoffErrorSq d₁ d₂ η ξ)) shift u
    (closedOccupationDecoupledPair_massGap_on_truncatedComplement
      m Y ν σ S A B hb₁ hb₂ hη hA hB hS hg hGap hR hd c q hσ hsep hFour hY u hu)

set_option maxHeartbeats 2500000 in
/-- The interacting weak inverse on the actual truncated-product complement,
with physical inverse norm bounded by the inverse surviving gap. -/
theorem exists_truncatedOccupationProductComplement_weakInverse_of_gapAt
    (hS : S = electronicRegionIndices (some ∘ σ) false) {g : ℝ} (hg : 0 ≤ g)
    (hGap : ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ)
    (hγ : 0 < g * (1 - productCutoffErrorSq d₁ d₂ η ξ) - clusterCrossNormBound m n d - shift) :
    let γ := g * (1 - productCutoffErrorSq d₁ d₂ η ξ) - clusterCrossNormBound m n d - shift
    let E := clusterOccupationThreshold m Y ν q + shift
    let Q := closedTruncatedOccupationProductComplementFormDomain σ S A B R c q
    ∃ U : FermionHilbertL2 n →L[ℂ] Q,
      (∀ f (v : Q), occupationInteractingAtEnergyPair m Y n E v.val (U f).val =
        inner ℂ (formEmbedding n v.val) f) ∧
      ‖((formEmbedding n).comp (Submodule.subtypeL Q)).comp U‖ ≤ γ⁻¹ := by
  dsimp only
  exact exists_occupationEnergy_weakInverse_of_massGap m Y _
    (isClosed_closedTruncatedOccupationProductComplementFormDomain σ S A B R c q)
    (clusterOccupationThreshold m Y ν q + shift) hγ
    (fun u hu => occupationInteractingAtEnergyPair_massGap_on_truncatedComplement m Y ν σ S A B
      hb₁ hb₂ hη hA hB hS hg hGap hR hd c q hσ hsep hFour hY shift u hu)

end Occupation

end Isomerization
