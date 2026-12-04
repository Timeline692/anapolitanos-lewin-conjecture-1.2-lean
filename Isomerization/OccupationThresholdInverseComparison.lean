import Isomerization.OccupationProductComplement
import Isomerization.PhysicalMassResolvent

open ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

section DecoupledForm

variable (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) {R d : ℝ}
  (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
  (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
  (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)

/-- The exact decoupled occupation form with a physical energy subtracted. -/
def occupationDecoupledAtEnergyPair (E : ℝ) :
    sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1 - E)

theorem occupationDecoupledAtEnergyPair_diag_re (E : ℝ) (u : sobolevGraphClosure n) :
    (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u u).re =
      (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u).re -
        E * closedMass u := by
  simp only [occupationDecoupledAtEnergyPair, closedOccupationDecoupledPair,
    ContinuousLinearMap.sub_apply, Complex.sub_re]
  have h₀ := closedFragmentEnergyForm_eq_shifted m Y n (nuclearRepulsion m Y - 1) u
  have hE := closedFragmentEnergyForm_eq_shifted m Y n (nuclearRepulsion m Y - 1 - E) u
  linarith only [h₀, hE]

/-- The actual physical operator producing the difference of the interacting
form at shifted energy and the decoupled form at reference energy. -/
def occupationCrossShiftOperator (shift : ℝ) : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n :=
  fermionOccupationCrossOperator m Y ν hd c q hsep hY -
    (shift : ℂ) • ContinuousLinearMap.id ℂ (FermionHilbertL2 n)

theorem norm_occupationCrossShiftOperator_le (shift : ℝ) :
    ‖occupationCrossShiftOperator m Y ν hd c q hsep hY shift‖ ≤
      clusterCrossNormBound m n d + |shift| := by
  have hId : ‖(shift : ℂ) • ContinuousLinearMap.id ℂ (FermionHilbertL2 n)‖ ≤ |shift| := by
    apply ((shift : ℂ) • ContinuousLinearMap.id ℂ (FermionHilbertL2 n)).opNorm_le_bound (abs_nonneg _)
    intro f
    change ‖(shift : ℂ) • f‖ ≤ |shift| * ‖f‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  unfold occupationCrossShiftOperator
  exact (norm_sub_le (fermionOccupationCrossOperator m Y ν hd c q hsep hY)
    ((shift : ℂ) • ContinuousLinearMap.id ℂ (FermionHilbertL2 n))).trans
      (add_le_add (fermionOccupationCrossOperator_norm_le m Y ν hd c q hsep hY) hId)

set_option maxHeartbeats 1000000 in
theorem occupationInteracting_sub_decoupledAtEnergy_apply (E shift : ℝ) (u v : sobolevGraphClosure n) :
    occupationInteractingAtEnergyPair m Y n (E + shift) u v -
        occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u v =
      inner ℂ (formEmbedding n u)
        (occupationCrossShiftOperator m Y ν hd c q hsep hY shift (formEmbedding n v)) := by
  simp only [occupationInteractingAtEnergyPair, occupationDecoupledAtEnergyPair,
    closedOccupationDecoupledPair, closedShiftedElectronicPair, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, closedMassPair_eq_physical,
    smul_eq_mul, closedOccupationCrossPair_apply, occupationCrossShiftOperator, inner_sub_right,
    inner_smul_right, ContinuousLinearMap.id_apply, Complex.ofReal_sub, Complex.ofReal_add]
  ring

set_option maxHeartbeats 1000000 in
private theorem occupationDecoupledAtEnergyPair_graph_coercive_of_massGap (E : ℝ)
    {g : ℝ} (hg : 0 < g) (u : sobolevGraphClosure n)
    (hgap : g * closedMass u ≤ (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u u).re) :
    occupationEnergyCoercivityConstant m Y n (E + clusterCrossNormBound m n d) g * ‖u‖ ^ 2 ≤
      (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u u).re := by
  let X := (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u u).re
  let δ := clusterCrossNormBound m n d
  let β := E - nuclearEnergyShift m Y n
  let K := max (β + δ) 0
  let W := closedOccupationCrossPair m Y ν hd c q hsep hY
  have hK : 0 ≤ K := le_max_right _ _
  have hmass : 0 ≤ closedMass u := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hmass_le : closedMass u ≤ X / g :=
    (le_div_iff₀ hg).mpr (by rw [mul_comm]; exact hgap)
  have hW : (W u u).re ≤ δ * closedMass u := by
    rw [closedMass_eq_norm_sq_formEmbedding, pow_two, ← mul_assoc]
    exact (Complex.re_le_norm _).trans (norm_closedOccupationCrossPair_apply_le m Y ν hd c q hsep hY u u)
  have hshift : (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re =
      X + (W u u).re + β * closedMass u := by
    dsimp only [X, occupationDecoupledAtEnergyPair, closedOccupationDecoupledPair]
    simp only [ContinuousLinearMap.sub_apply, Complex.sub_re]
    change _ = (occupationInteractingAtEnergyPair m Y n E u u).re - (W u u).re +
      (W u u).re + β * closedMass u
    rw [occupationInteractingAtEnergyPair_diag_re,
      closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n)]
    dsimp only [β, nuclearEnergyShift]
    ring
  have hHalf : ‖u‖ ^ 2 / 2 ≤ (1 + K / g) * X := by
    calc
      _ ≤ (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re :=
        ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1
      _ = X + (W u u).re + β * closedMass u := hshift
      _ ≤ X + (β + δ) * closedMass u := by linarith only [hW]
      _ ≤ X + K * closedMass u :=
        add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hmass) X
      _ ≤ X + K * (X / g) := add_le_add_left (mul_le_mul_of_nonneg_left hmass_le hK) X
      _ = _ := by ring
  have hden : 0 < 2 * (1 + K / g) := by positivity
  unfold occupationEnergyCoercivityConstant
  rw [show E + clusterCrossNormBound m n d - nuclearEnergyShift m Y n = β + δ by
    dsimp only [β, δ]; ring]
  change (2 * (1 + K / g))⁻¹ * ‖u‖ ^ 2 ≤ X
  rw [← div_eq_inv_mul, div_le_iff₀ hden]
  calc
    _ ≤ 2 * ((1 + K / g) * X) := by linarith only [hHalf]
    _ = _ := by ring

end DecoupledForm

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On any common closed graph subspace, positive physical mass gaps for
the interacting and decoupled forms give the physical second resolvent
identity and its norm estimate. -/
theorem occupationThresholdInverseComparison_of_massGaps (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {R d : ℝ} (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (D : Submodule ℂ (sobolevGraphClosure n)) (hD : IsClosed (D : Set (sobolevGraphClosure n)))
    (E shift : ℝ) {γ g : ℝ} (hγ : 0 < γ) (hg : 0 < g)
    (hInter : ∀ u ∈ D, γ * closedMass u ≤ (occupationInteractingAtEnergyPair m Y n (E + shift) u u).re)
    (hDec : ∀ u ∈ D, g * closedMass u ≤ (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u u).re) :
    let J := (formEmbedding n).comp (Submodule.subtypeL D)
    let W := occupationCrossShiftOperator m Y ν hd c q hsep hY shift
    ∃ U U₀ : FermionHilbertL2 n →L[ℂ] D,
      (∀ f (v : D), occupationInteractingAtEnergyPair m Y n (E + shift) v.val (U f).val =
        inner ℂ (formEmbedding n v.val) f) ∧
      (∀ f (v : D), occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E v.val (U₀ f).val =
        inner ℂ (formEmbedding n v.val) f) ∧
      J.comp U - J.comp U₀ = -(J.comp U).comp (W.comp (J.comp U₀)) ∧
      ‖J.comp U - J.comp U₀‖ ≤ (clusterCrossNormBound m n d + |shift|) / (γ * g) := by
  let δ := clusterCrossNormBound m n d
  letI : CompleteSpace D := hD.completeSpace_coe
  letI : InnerProductSpace ℂ D := Submodule.innerProductSpace D
  let j : D →L[ℂ] sobolevGraphClosure n := Submodule.subtypeL D
  let J : D →L[ℂ] FermionHilbertL2 n := (formEmbedding n).comp j
  let F := occupationInteractingAtEnergyPair m Y n (E + shift)
  let F₀ := occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E
  let B : D →L⋆[ℂ] D →L[ℂ] ℂ := ((F.flip.comp j).flip).comp j
  let B₀ : D →L⋆[ℂ] D →L[ℂ] ℂ := ((F₀.flip.comp j).flip).comp j
  let W := occupationCrossShiftOperator m Y ν hd c q hsep hY shift
  obtain ⟨U, hU, _⟩ := exists_occupationEnergy_weakInverse_of_massGap m Y D hD (E + shift) hγ hInter
  let c₀ := occupationEnergyCoercivityConstant m Y n (E + δ) g
  have hc₀ : 0 < c₀ := occupationEnergyCoercivityConstant_pos m Y n (E + δ) hg
  have hB₀ (u : D) : c₀ * ‖u‖ ^ 2 ≤ (B₀ u u).re :=
    occupationDecoupledAtEnergyPair_graph_coercive_of_massGap m Y ν hd c q hsep hY E hg _
      (hDec u.val u.property)
  have hHerm₀ (u v : D) : conj (B₀ u v) = B₀ v u :=
    closedOccupationDecoupledPair_hermitian m Y ν hd c q hsep hY _ u.val v.val
  let U₀ : FermionHilbertL2 n →L[ℂ] D := coerciveWeakSolution J B₀ hc₀ hB₀
  have hSolve (f : FermionHilbertL2 n) (v : D) : B v (U f) = inner ℂ (J v) f := hU f v
  have hSolve₀ (f : FermionHilbertL2 n) (v : D) : B₀ v (U₀ f) = inner ℂ (J v) f :=
    coerciveWeakSolution_spec J B₀ hc₀ hB₀ hHerm₀ f v
  have hMass (u : D) : γ * ‖J u‖ ^ 2 ≤ (B u u).re := by
    have h := hInter u.val u.property
    rw [closedMass_eq_norm_sq_formEmbedding] at h
    exact h
  have hMass₀ (u : D) : g * ‖J u‖ ^ 2 ≤ (B₀ u u).re := by
    have h := hDec u.val u.property
    rw [closedMass_eq_norm_sq_formEmbedding] at h
    exact h
  have hDiff (v u : D) : B v u - B₀ v u = inner ℂ (J v) (W (J u)) :=
    occupationInteracting_sub_decoupledAtEnergy_apply m Y ν hd c q hsep hY E shift v.val u.val
  exact ⟨U, U₀, hU, hSolve₀,
    physicalWeakInverse_sub_eq_of_mass_formDifference J B B₀ U U₀ W hγ hMass hSolve hSolve₀ hDiff,
    norm_physicalWeakInverse_sub_le_of_mass_formDifference J B B₀ U U₀ W hγ hg
      (norm_occupationCrossShiftOperator_le m Y ν hd c q hsep hY shift) hMass hMass₀ hSolve hSolve₀ hDiff⟩

set_option maxHeartbeats 1500000 in
/-- At a strictly bound occupation threshold the interacting and decoupled
weak inverses have the physical mass-gap estimate on the full product
orthogonal complement. -/
theorem boundOccupationProductComplement_inverseComparison_of_gapAt (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card))
    {g : ℝ} (hg : 0 < g) (hGap : ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hσ : clusterAssignmentAllocation σ = q)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ)
    (hγ : 0 < g - clusterCrossNormBound m n d - shift) :
    let δ := clusterCrossNormBound m n d
    let γ := g - δ - shift
    let E := clusterOccupationThreshold m Y ν q
    let D := closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁ hb₂
    let J := (formEmbedding n).comp (Submodule.subtypeL D)
    let W := occupationCrossShiftOperator m Y ν hd c q hsep hY shift
    ∃ U U₀ : FermionHilbertL2 n →L[ℂ] D,
      (∀ f (v : D), occupationInteractingAtEnergyPair m Y n (E + shift) v.val (U f).val =
        inner ℂ (formEmbedding n v.val) f) ∧
      (∀ f (v : D), occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E v.val (U₀ f).val =
        inner ℂ (formEmbedding n v.val) f) ∧
      J.comp U - J.comp U₀ = -(J.comp U).comp (W.comp (J.comp U₀)) ∧
      ‖J.comp U - J.comp U₀‖ ≤ (δ + |shift|) / (γ * g) := by
  let E := clusterOccupationThreshold m Y ν q
  let D := closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁ hb₂
  have hD : IsClosed (D : Set (sobolevGraphClosure n)) :=
    isClosed_closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁ hb₂
  have hM := (boundOccupationProductComplement_coercive_of_gapAt m Y ν σ S hS hb₁ hb₂ hGap
    hR hd c q hσ hsep hFour hY shift hγ).2
  have hDec (u : sobolevGraphClosure n) (hu : u ∈ D) :
      g * closedMass u ≤ (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u u).re := by
    have h := hGap hR hd c q hσ hsep hFour hY u hu.1
    dsimp only at h
    have hThreshold := clusterOccupationThreshold_bool_eq_twoFragmentEnergy m Y ν σ q hσ
    dsimp only at hThreshold
    rw [← hS] at hThreshold
    rw [twoFragmentGroundWeightOfBinding_eq_zero_of_mem_boundOccupationProductComplement
      m Y ν R c q σ S hb₁ hb₂ hu, sub_zero, ← hThreshold] at h
    rw [occupationDecoupledAtEnergyPair_diag_re]
    exact h
  exact occupationThresholdInverseComparison_of_massGaps m Y ν hd c q hsep hY D hD E shift hγ hg
    (fun u hu => (hM u hu).1) hDec

end Isomerization
