import Isomerization.OccupationProductGap
import Isomerization.ClusterOccupationInverse

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The span of the tensor products of the actual isolated ground bases. -/
def twoFragmentGroundTensorSubspaceOfBinding (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    Submodule ℂ (Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))) :=
  Submodule.span ℂ (Set.range fun ij :
    Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)) ×
      Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))) => l2ProductTensor
    (coulombGroundBasisJointOfBinding m₁ Y₁ hb₁ ij.1) (coulombGroundBasisJointOfBinding m₂ Y₂ hb₂ ij.2))

theorem twoFragmentGroundWeightOfBinding_eq_zero_of_mem_orthogonal (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {z : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))}
    (hz : z ∈ (twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂)ᗮ) :
    twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ z = 0 := by
  unfold twoFragmentGroundWeightOfBinding
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h := (Submodule.mem_orthogonal _ _).mp hz
    (l2ProductTensor (coulombGroundBasisJointOfBinding m₁ Y₁ hb₁ i) (coulombGroundBasisJointOfBinding m₂ Y₂ hb₂ j))
    (Submodule.subset_span ⟨(i, j), rfl⟩)
  simp only [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The graph-domain complement is defined using physical orthogonality of
the normalized product representative to the isolated ground tensors. -/
def closedBoundOccupationProductComplementFormDomain (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card)) : Submodule ℂ (sobolevGraphClosure n) :=
  closedDirichletFormDomain (clusterOccupationSector R c q) ⊓
    (twoFragmentGroundTensorSubspaceOfBinding (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S hb₁ hb₂)ᗮ.comap
        (occupationRepresentativeProductMap R c q σ S).toLinearMap

theorem isClosed_closedBoundOccupationProductComplementFormDomain (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card)) :
    IsClosed (closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁ hb₂ : Set (sobolevGraphClosure n)) :=
  (Submodule.isClosed_topologicalClosure _).inter
    ((Submodule.isClosed_orthogonal _).preimage (occupationRepresentativeProductMap R c q σ S).continuous)

theorem twoFragmentGroundWeightOfBinding_eq_zero_of_mem_boundOccupationProductComplement (m : Molecule)
    (Y : Configuration m) (ν : Fin m.nuclei → Bool) (R : ℝ) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card)) {u : sobolevGraphClosure n}
    (hu : u ∈ closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁ hb₂) :
    twoFragmentGroundWeightOfBinding (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S hb₁ hb₂
      (occupationRepresentativeProductMap R c q σ S u) = 0 :=
  twoFragmentGroundWeightOfBinding_eq_zero_of_mem_orthogonal _ _ _ _ S hb₁ hb₂ hu.2

def twoFragmentGroundTensorSubspace (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ m₁.electrons) (hnZ₂ : n - S.card ≤ m₂.electrons) :
    Submodule ℂ (Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))) :=
  twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁)
    (fragmentBindingCondition_of_le_charge _ _ hnZ₂)

theorem twoFragmentGroundWeight_eq_zero_of_mem_orthogonal (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ m₁.electrons) (hnZ₂ : n - S.card ≤ m₂.electrons)
    {z : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))}
    (hz : z ∈ (twoFragmentGroundTensorSubspace m₁ Y₁ m₂ Y₂ S hnZ₁ hnZ₂)ᗮ) :
    twoFragmentGroundWeight m₁ Y₁ m₂ Y₂ S hnZ₁ hnZ₂ z = 0 :=
  twoFragmentGroundWeightOfBinding_eq_zero_of_mem_orthogonal m₁ Y₁ m₂ Y₂ S
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁)
    (fragmentBindingCondition_of_le_charge _ _ hnZ₂) hz

def closedOccupationProductComplementFormDomain (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) : Submodule ℂ (sobolevGraphClosure n) :=
  closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁)
    (fragmentBindingCondition_of_le_charge _ _ hnZ₂)

theorem isClosed_closedOccupationProductComplementFormDomain (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) :
    IsClosed (closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂ : Set (sobolevGraphClosure n)) :=
  isClosed_closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁)
    (fragmentBindingCondition_of_le_charge _ _ hnZ₂)

theorem twoFragmentGroundWeight_eq_zero_of_mem_occupationProductComplement (m : Molecule)
    (Y : Configuration m) (ν : Fin m.nuclei → Bool) (R : ℝ) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) {u : sobolevGraphClosure n}
    (hu : u ∈ closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂) :
    twoFragmentGroundWeight (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S hnZ₁ hnZ₂
      (occupationRepresentativeProductMap R c q σ S u) = 0 :=
  twoFragmentGroundWeightOfBinding_eq_zero_of_mem_boundOccupationProductComplement m Y ν R c q σ S
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁)
    (fragmentBindingCondition_of_le_charge _ _ hnZ₂) hu

/-- The actual interacting Coulomb form evaluated at the reference energy `E`. -/
def occupationInteractingAtEnergyPair (m : Molecule) (Y : Configuration m) (n : ℕ) (E : ℝ) :
    sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  closedShiftedElectronicPair m Y n (nuclearRepulsion m Y - 1 - E)

theorem occupationInteractingAtEnergyPair_diag_re (m : Molecule) (Y : Configuration m) (E : ℝ)
    (u : sobolevGraphClosure n) :
    (occupationInteractingAtEnergyPair m Y n E u u).re = closedFragmentEnergyForm m Y n u - E * closedMass u := by
  rw [closedFragmentEnergyForm_eq_shifted m Y n (nuclearRepulsion m Y - 1 - E)]
  unfold occupationInteractingAtEnergyPair
  ring

/-- The graph coercivity constant at energy `E` from a positive mass gap `γ`. -/
def occupationEnergyCoercivityConstant (m : Molecule) (Y : Configuration m) (n : ℕ) (E γ : ℝ) : ℝ :=
  (2 * (1 + max (E - nuclearEnergyShift m Y n) 0 / γ))⁻¹

theorem occupationEnergyCoercivityConstant_pos (m : Molecule) (Y : Configuration m)
    (n : ℕ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ) : 0 < occupationEnergyCoercivityConstant m Y n E γ := by
  unfold occupationEnergyCoercivityConstant
  have hK : 0 ≤ max (E - nuclearEnergyShift m Y n) 0 := le_max_right _ _
  positivity

theorem occupationInteractingAtEnergyPair_graph_coercive_of_massGap (m : Molecule) (Y : Configuration m)
    (E : ℝ) {γ : ℝ} (hγ : 0 < γ) (u : sobolevGraphClosure n)
    (hgap : γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n E u u).re) :
    occupationEnergyCoercivityConstant m Y n E γ * ‖u‖ ^ 2 ≤
      (occupationInteractingAtEnergyPair m Y n E u u).re := by
  let X := (occupationInteractingAtEnergyPair m Y n E u u).re
  let β := E - nuclearEnergyShift m Y n
  let K := max β 0
  have hK : 0 ≤ K := le_max_right _ _
  have hM : 0 ≤ closedMass u := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hMass : closedMass u ≤ X / γ :=
    (le_div_iff₀ hγ).mpr (by rw [mul_comm]; exact hgap)
  have hshift : (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re = X + β * closedMass u := by
    dsimp only [X, β]
    rw [occupationInteractingAtEnergyPair_diag_re, closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n)]
    unfold nuclearEnergyShift
    ring
  have hHalf : ‖u‖ ^ 2 / 2 ≤ (1 + K / γ) * X := calc
    _ ≤ (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re :=
      ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1
    _ = X + β * closedMass u := hshift
    _ ≤ X + K * closedMass u := add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) X
    _ ≤ X + K * (X / γ) := add_le_add_left (mul_le_mul_of_nonneg_left hMass hK) X
    _ = _ := by ring
  have hden : 0 < 2 * (1 + K / γ) := by positivity
  change (2 * (1 + K / γ))⁻¹ * ‖u‖ ^ 2 ≤ X
  rw [← div_eq_inv_mul, div_le_iff₀ hden]
  linarith only [hHalf, show (1 + K / γ) * X * 2 = X * (2 * (1 + K / γ)) by ring]

theorem occupationInteractingAtEnergyPair_massGap_of_decoupled (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {R d : ℝ} (hd : 0 < d) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (E g shift : ℝ) (u : sobolevGraphClosure n)
    (hgap : g * closedMass u ≤
      (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u).re - E * closedMass u) :
    (g - clusterCrossNormBound m n d - shift) * closedMass u ≤
      (occupationInteractingAtEnergyPair m Y n (E + shift) u u).re := by
  have hcross := (abs_le.mp (abs_closedOccupationInteracting_sub_decoupled_le_mass m Y ν hd c q hsep hY
    (nuclearRepulsion m Y - 1) u)).1
  change -(clusterCrossNormBound m n d * closedMass u) ≤ closedFragmentEnergyForm m Y n u -
    (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u).re at hcross
  rw [occupationInteractingAtEnergyPair_diag_re]
  linarith only [hgap, hcross]

set_option maxHeartbeats 3500000 in
/-- A positive mass gap gives the physical weak inverse on a closed form subspace. -/
theorem exists_occupationEnergy_weakInverse_of_massGap (m : Molecule) (Y : Configuration m)
    (Q : Submodule ℂ (sobolevGraphClosure n)) (hQ : IsClosed (Q : Set (sobolevGraphClosure n)))
    (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ u ∈ Q, γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n E u u).re) :
    ∃ U : FermionHilbertL2 n →L[ℂ] Q,
      (∀ f (v : Q), occupationInteractingAtEnergyPair m Y n E v.val (U f).val = inner ℂ (formEmbedding n v.val) f) ∧
      ‖((formEmbedding n).comp (Submodule.subtypeL Q)).comp U‖ ≤ γ⁻¹ := by
  letI : CompleteSpace Q := hQ.isComplete.completeSpace_coe
  letI : InnerProductSpace ℂ Q := Submodule.innerProductSpace Q
  let J : Q →L[ℂ] FermionHilbertL2 n := (formEmbedding n).comp (Submodule.subtypeL Q)
  let F : sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ := occupationInteractingAtEnergyPair m Y n E
  let j : Q →L[ℂ] sobolevGraphClosure n := Submodule.subtypeL Q
  let B : Q →L⋆[ℂ] Q →L[ℂ] ℂ := ((F.flip.comp j).flip).comp j
  have hc := occupationEnergyCoercivityConstant_pos m Y n E hγ
  have hB (u : Q) : occupationEnergyCoercivityConstant m Y n E γ * ‖u‖ ^ 2 ≤ (B u u).re := by
    change occupationEnergyCoercivityConstant m Y n E γ * ‖u.val‖ ^ 2 ≤ (F u.val u.val).re
    exact occupationInteractingAtEnergyPair_graph_coercive_of_massGap m Y E hγ u.val (hgap u.val u.property)
  have hHerm (u v : Q) : conj (B u v) = B v u := by
    change conj (F u.val v.val) = F v.val u.val
    exact closedShiftedElectronicPair_hermitian m Y (nuclearRepulsion m Y - 1 - E) u.val v.val
  let U : FermionHilbertL2 n →L[ℂ] Q := coerciveWeakSolution J B hc hB
  have hspec (f : FermionHilbertL2 n) (v : Q) : B v (U f) = inner ℂ (J v) f :=
    coerciveWeakSolution_spec J B hc hB hHerm f v
  refine ⟨U, ?_, ?_⟩
  · intro f v
    change B v (U f) = inner ℂ (J v) f
    exact hspec f v
  change ‖J.comp U‖ ≤ γ⁻¹
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le) fun f => ?_
  let u := U f
  have hm : γ * ‖J u‖ ^ 2 ≤ (B u u).re := by
    have h := hgap u.val u.property
    rw [closedMass_eq_norm_sq_formEmbedding] at h
    exact h
  have he := congrArg Complex.re (hspec f u)
  have hUpper := (Complex.re_le_norm (inner ℂ (J u) f)).trans (norm_inner_le_norm (J u) f)
  have hnorm : γ * ‖J u‖ ^ 2 ≤ ‖J u‖ * ‖f‖ := hm.trans (he.le.trans hUpper)
  change ‖J u‖ ≤ γ⁻¹ * ‖f‖
  by_cases hzero : ‖J u‖ = 0
  · rw [hzero]
    exact mul_nonneg (inv_nonneg.mpr hγ.le) (norm_nonneg _)
  have hp : 0 < ‖J u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  rw [inv_mul_eq_div, le_div_iff₀ hγ]
  apply le_of_mul_le_mul_right _ hp
  convert hnorm using 1 <;> ring

section WeakInverse

variable (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (R : ℝ) (c : Bool → Spatial)
  (q : ElectronAllocation Bool n) (σ : Fin n → Bool) (S : Finset (Fin n))
  (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)

local notation "Q" => closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂

def occupationProductComplementEmbedding : Q →L[ℂ] FermionHilbertL2 n :=
  (formEmbedding n).comp (Submodule.subtypeL Q)

set_option maxHeartbeats 3500000 in
/-- The physical weak equation on the closed occupation complement, with the
physical inverse norm controlled by the same mass gap. -/
theorem exists_occupationProductComplement_weakInverse_of_massGap
    (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ u ∈ Q, γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n E u u).re) :
    ∃ U : FermionHilbertL2 n →L[ℂ] Q,
      (∀ f (v : Q), occupationInteractingAtEnergyPair m Y n E v.val (U f).val = inner ℂ (formEmbedding n v.val) f) ∧
      ‖(occupationProductComplementEmbedding m Y ν R c q σ S hnZ₁ hnZ₂).comp U‖ ≤ γ⁻¹ :=
  exists_occupationEnergy_weakInverse_of_massGap m Y Q
    (isClosed_closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂) E hγ hgap

end WeakInverse

set_option maxHeartbeats 1500000 in
/-- A prescribed two-fragment gap gives mass and graph coercivity of the
interacting occupation complement. -/
theorem boundOccupationProductComplement_coercive_of_gapAt (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card)) {g : ℝ}
    (hGap : ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ)
    (hγ : 0 < g - clusterCrossNormBound m n d - shift) :
    let γ := g - clusterCrossNormBound m n d - shift
    let E := clusterOccupationThreshold m Y ν q + shift
    0 < occupationEnergyCoercivityConstant m Y n E γ ∧
      ∀ u ∈ closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁ hb₂,
        γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n E u u).re ∧
          occupationEnergyCoercivityConstant m Y n E γ * ‖u‖ ^ 2 ≤
            (occupationInteractingAtEnergyPair m Y n E u u).re := by
  let γ := g - clusterCrossNormBound m n d - shift
  let E := clusterOccupationThreshold m Y ν q + shift
  refine ⟨occupationEnergyCoercivityConstant_pos m Y n E hγ, fun u hu => ?_⟩
  have hDec := hGap hR hd c q hσ hsep hFour hY u hu.1
  dsimp only at hDec
  have hThreshold := clusterOccupationThreshold_bool_eq_twoFragmentEnergy m Y ν σ q hσ
  dsimp only at hThreshold
  rw [← hS] at hThreshold
  rw [twoFragmentGroundWeightOfBinding_eq_zero_of_mem_boundOccupationProductComplement m Y ν R c q σ S hb₁ hb₂ hu,
    sub_zero, ← hThreshold] at hDec
  have hM : γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n E u u).re :=
    occupationInteractingAtEnergyPair_massGap_of_decoupled m Y ν hd c q hsep hY
      (clusterOccupationThreshold m Y ν q) g shift u hDec
  exact ⟨hM, occupationInteractingAtEnergyPair_graph_coercive_of_massGap m Y E hγ u hM⟩

set_option maxHeartbeats 1500000 in
theorem occupationProductComplement_coercive_of_gapAt (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) {g : ℝ}
    (hGap : ClosedOccupationProductGapAt m Y ν σ S hnZ₁ hnZ₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ)
    (hγ : 0 < g - clusterCrossNormBound m n d - shift) :
    let γ := g - clusterCrossNormBound m n d - shift
    let E := clusterOccupationThreshold m Y ν q + shift
    0 < occupationEnergyCoercivityConstant m Y n E γ ∧
      ∀ u ∈ closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂,
        γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n E u u).re ∧
          occupationEnergyCoercivityConstant m Y n E γ * ‖u‖ ^ 2 ≤
            (occupationInteractingAtEnergyPair m Y n E u u).re :=
  boundOccupationProductComplement_coercive_of_gapAt m Y ν σ S hS
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁)
    (fragmentBindingCondition_of_le_charge _ _ hnZ₂) hGap hR hd c q hσ hsep hFour hY shift hγ

set_option maxHeartbeats 1500000 in
/-- The physical two-fragment gap remains positive on the occupation
complement for shifts strictly below that gap minus the cross-interaction norm. -/
theorem exists_occupationProductComplement_coercive (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) :
    ∃ g > 0, ∀ {R d : ℝ} (_hR : 0 < R) (_hd : 0 < d) (c : Bool → Spatial)
      (q : ElectronAllocation Bool n), clusterAssignmentAllocation σ = q →
      ∀ (_hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)),
        (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      ∀ (_hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ),
      let γ := g - clusterCrossNormBound m n d - shift
      let E := clusterOccupationThreshold m Y ν q + shift
      0 < γ → 0 < occupationEnergyCoercivityConstant m Y n E γ ∧
        ∀ u ∈ closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂,
          γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n E u u).re ∧
            occupationEnergyCoercivityConstant m Y n E γ * ‖u‖ ^ 2 ≤
              (occupationInteractingAtEnergyPair m Y n E u u).re := by
  obtain ⟨g, hg, hGap⟩ := exists_closedOccupationDecoupledPair_gap_of_productDefect m Y ν σ S hS hnZ₁ hnZ₂
  exact ⟨g, hg, fun {_R _d} hR hd c q hσ hsep hFour hY shift hγ =>
    occupationProductComplement_coercive_of_gapAt m Y ν σ S hS hnZ₁ hnZ₂ hGap
      hR hd c q hσ hsep hFour hY shift hγ⟩

set_option maxHeartbeats 1500000 in
theorem boundOccupationProductComplement_weakInverse_of_gapAt (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card)) {g : ℝ}
    (hGap : ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ)
    (hγ : 0 < g - clusterCrossNormBound m n d - shift) :
    let γ := g - clusterCrossNormBound m n d - shift
    let E := clusterOccupationThreshold m Y ν q + shift
    let Q := closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁ hb₂
    ∃ U : FermionHilbertL2 n →L[ℂ] Q,
      (∀ f (v : Q), occupationInteractingAtEnergyPair m Y n E v.val (U f).val = inner ℂ (formEmbedding n v.val) f) ∧
      ‖((formEmbedding n).comp (Submodule.subtypeL Q)).comp U‖ ≤ γ⁻¹ := by
  dsimp only
  have hcoerc := boundOccupationProductComplement_coercive_of_gapAt m Y ν σ S hS hb₁ hb₂ hGap
    hR hd c q hσ hsep hFour hY shift hγ
  exact exists_occupationEnergy_weakInverse_of_massGap m Y _
    (isClosed_closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁ hb₂)
    (clusterOccupationThreshold m Y ν q + shift) hγ (fun u hu => (hcoerc.2 u hu).1)

set_option maxHeartbeats 1500000 in
theorem occupationProductComplement_weakInverse_of_gapAt (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) {g : ℝ}
    (hGap : ClosedOccupationProductGapAt m Y ν σ S hnZ₁ hnZ₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ)
    (hγ : 0 < g - clusterCrossNormBound m n d - shift) :
    let γ := g - clusterCrossNormBound m n d - shift
    let E := clusterOccupationThreshold m Y ν q + shift
    let Q := closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂
    ∃ U : FermionHilbertL2 n →L[ℂ] Q,
      (∀ f (v : Q), occupationInteractingAtEnergyPair m Y n E v.val (U f).val = inner ℂ (formEmbedding n v.val) f) ∧
      ‖(occupationProductComplementEmbedding m Y ν R c q σ S hnZ₁ hnZ₂).comp U‖ ≤ γ⁻¹ :=
  boundOccupationProductComplement_weakInverse_of_gapAt m Y ν σ S hS
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁)
    (fragmentBindingCondition_of_le_charge _ _ hnZ₂) hGap hR hd c q hσ hsep hFour hY shift hγ

set_option maxHeartbeats 1500000 in
/-- Weak inversion of the actual interacting form on the product orthogonal
complement, at the isolated occupation energy plus `λ`. -/
theorem exists_occupationProductComplement_weakInverse (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) :
    ∃ g > 0, ∀ {R d : ℝ} (_hR : 0 < R) (_hd : 0 < d) (c : Bool → Spatial)
      (q : ElectronAllocation Bool n), clusterAssignmentAllocation σ = q →
      ∀ (_hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)),
        (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      ∀ (_hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ),
      let γ := g - clusterCrossNormBound m n d - shift
      let E := clusterOccupationThreshold m Y ν q + shift
      let Q := closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂
      0 < γ → ∃ U : FermionHilbertL2 n →L[ℂ] Q,
        (∀ f (v : Q), occupationInteractingAtEnergyPair m Y n E v.val (U f).val = inner ℂ (formEmbedding n v.val) f) ∧
        ‖(occupationProductComplementEmbedding m Y ν R c q σ S hnZ₁ hnZ₂).comp U‖ ≤ γ⁻¹ := by
  obtain ⟨g, hg, hGap⟩ := exists_closedOccupationDecoupledPair_gap_of_productDefect m Y ν σ S hS hnZ₁ hnZ₂
  exact ⟨g, hg, fun {_R _d} hR hd c q hσ hsep hFour hY shift hγ =>
    occupationProductComplement_weakInverse_of_gapAt m Y ν σ S hS hnZ₁ hnZ₂ hGap
      hR hd c q hσ hsep hFour hY shift hγ⟩

end Isomerization
