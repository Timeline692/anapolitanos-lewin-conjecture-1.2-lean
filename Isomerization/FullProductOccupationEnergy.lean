import Isomerization.FullDecoupledForm
import Isomerization.FullProductOccupationIso
import Isomerization.OccupationThresholdInverseComparison

open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem diagonal_smul_re {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L⋆[ℂ] H →L[ℂ] ℂ) (a : ℂ) (u : H) :
    (B (a • u) (a • u)).re = ‖a‖ ^ 2 * (B u u).re := by
  simp only [ContinuousLinearMap.map_smulₛₗ, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change (a * (conj a * B u u)).re = _
  rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

set_option maxHeartbeats 2200000 in
/-- The shifted physical decoupled energy is preserved under normalized
restriction from the closed occupation sector to the assignment cell. -/
theorem occupationAssignmentGraphEquiv_decoupledAtEnergyPair_diag_re
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (E : ℝ) (u : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
    let F := fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S E
    (F (L u).val (L u).val).re = (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u.val u.val).re := by
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let G := occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E
  change (F (L u).val (L u).val).re = (G u.val u.val).re
  have hF : Continuous (fun z : fullProductFormDomain S => (F z z).re) :=
    Complex.continuous_re.comp (F.continuous.clm_apply continuous_id)
  have hG : Continuous (fun z : sobolevGraphClosure n => (G z z).re) :=
    Complex.continuous_re.comp (G.continuous.clm_apply continuous_id)
  refine (occupationSupportedCoreToClosed_denseRange R c q).induction_on u
    (isClosed_eq (hF.comp (continuous_subtype_val.comp L.continuous))
      (hG.comp continuous_subtype_val)) ?_
  intro ψ
  let ζ := (occupationAssignmentCoreRestriction hR hFour q σ S hS ψ).val
  let N : ℝ := occupationAssignmentCellCount q
  have hN : 0 < N := Nat.cast_pos.mpr (occupationAssignmentCellCount_pos q σ hσ)
  let b : ℂ := (Real.sqrt N : ℂ)
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN).ne'
  let z : FullProductFormCore S := b⁻¹ • ζ
  have hζ : ζ.val = b • occupationAssignmentComponent R c σ ψ.val.val :=
    occupationAssignmentCoreRestriction_val hR hFour q σ S hS ψ
  have hz : z.val = occupationAssignmentComponent R c σ ψ.val.val := by
    change b⁻¹ • ζ.val = _
    rw [hζ, smul_smul, inv_mul_cancel₀ hb, one_smul]
  have hNorm : ‖b‖ ^ 2 = N := by
    dsimp only [b]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hN.le]
  have hζeq : ζ = b • z := by
    change ζ = b • (b⁻¹ • ζ)
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
  have hCore := fullDecoupledAtEnergyPair_core_diag m₁ Y₁ m₂ Y₂ S E z
  rw [hz] at hCore
  have hOcc := closedOccupationDecoupledPair_core_diag_eq_assignmentEnergy m Y ν hR hd c q hsep hFour hY
    σ hσ ψ.val ψ.property
  rw [← hS] at hOcc
  have hMass := occupationAssignmentComponent_mass_eq hR hFour q ψ.val ψ.property σ hσ
  change (F (occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
      (occupationSupportedCoreToClosed R c q ψ)).val
      (occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
        (occupationSupportedCoreToClosed R c q ψ)).val).re =
    (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E
      (occupationSupportedCoreToClosed R c q ψ).val (occupationSupportedCoreToClosed R c q ψ).val).re
  rw [occupationAssignmentGraphEquiv_core, fullProductSupportedCoreToClosed_val, occupationSupportedCoreToClosed_val]
  change (F (fullProductCoreToClosure S ζ) (fullProductCoreToClosure S ζ)).re = _
  rw [hζeq, map_smul, diagonal_smul_re, hNorm, hCore, occupationDecoupledAtEnergyPair_diag_re,
    hOcc, closedMass_core, hMass]
  change N * (decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S (occupationAssignmentComponent R c σ ψ.val.val) -
    E * mass (occupationAssignmentComponent R c σ ψ.val.val)) =
    N * decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S (occupationAssignmentComponent R c σ ψ.val.val) -
      E * (N * mass (occupationAssignmentComponent R c σ ψ.val.val))
  ring

theorem occupationAssignmentGraphEquiv_mass
    {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    fullProductFormMass S (occupationAssignmentGraphEquiv hR hFour q σ hσ S hS u).val =
      closedMass u.val := by
  let v := (occupationAssignmentGraphEquiv hR hFour q σ hσ S hS u).val
  calc
    fullProductFormMass S v = ‖spinorL2ClusterSplit S (fullProductAmbientEmbedding S v)‖ ^ 2 := by
      rw [(spinorL2ClusterSplit S).norm_map, fullProductFormMass_eq_norm_sq_ambientEmbedding]
    _ = ‖occupationRepresentativeProductMap R c q σ S u.val‖ ^ 2 := by
      rw [occupationAssignmentGraphEquiv_representative hR hFour q σ hσ S hS u]
    _ = closedMass u.val := occupationRepresentativeProductMap_norm_sq hR hFour q σ hσ S u.property

set_option maxHeartbeats 2800000 in
/-- The assignment graph isometry intertwines both sesquilinear forms,
including mixed matrix elements and arbitrary physical energy shifts. -/
theorem occupationAssignmentGraphEquiv_decoupledAtEnergyPair
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (E : ℝ) (u v : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
    let F := fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S E
    F (L u).val (L v).val = occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u.val v.val := by
  let OD := closedDirichletFormDomain (clusterOccupationSector R c q)
  let PD := fullProductDirichletFormDomain S (clusterAssignmentCell R c σ)
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let G := occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E
  let I := (Submodule.subtypeL PD).comp L.toContinuousLinearEquiv.toContinuousLinearMap
  let J := Submodule.subtypeL OD
  let K := ((F.flip.comp I).flip).comp I - ((G.flip.comp J).flip).comp J
  have hK (x y : OD) : conj (K x y) = K y x := by
    change conj (F (L x).val (L y).val - G x.val y.val) =
      F (L y).val (L x).val - G y.val x.val
    have hF : conj (F (L x).val (L y).val) = F (L y).val (L x).val :=
      fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E (L x).val (L y).val
    have hG : conj (G x.val y.val) = G y.val x.val :=
      closedOccupationDecoupledPair_hermitian m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1 - E) x.val y.val
    rw [map_sub, hF, hG]
  have hDiag (x : OD) : (K x x).re = 0 := by
    change (F (L x).val (L x).val - G x.val x.val).re = 0
    rw [Complex.sub_re]
    exact sub_eq_zero.mpr (occupationAssignmentGraphEquiv_decoupledAtEnergyPair_diag_re
      m Y ν hR hd c q hsep hFour hY σ hσ S hS E x)
  exact sub_eq_zero.mp (hermitianForm_pair_eq_zero_of_diag_zero K hK
    (fun x => (hDiag x).ge) v u (hDiag v))

end Isomerization
