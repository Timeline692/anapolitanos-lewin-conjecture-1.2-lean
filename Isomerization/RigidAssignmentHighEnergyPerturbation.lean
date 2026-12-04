import Isomerization.GroundKineticFamily
import Isomerization.RigidDecoupledCutoffEnergy
import Isomerization.RigidProductGroundCutoff

open scoped ComplexConjugate ContDiff

noncomputable section
namespace Isomerization

private theorem rigid_groundFinrank_pos (m : Molecule) (Y : Configuration m) {n : ℕ}
    (hn : n ≤ m.electrons) : 0 < Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n) := by
  let K := coulombHamiltonianGroundEigenspace m Y n
  letI : FiniteDimensional ℂ K := finiteDimensional_coulombHamiltonianGroundEigenspace_of_le_charge m Y hn
  obtain ⟨f, hf, hfG⟩ := coulombHamiltonian_groundEigen_of_le_charge m Y hn
  have hfK : f ∈ K := hfG
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨b, hb, hbf⟩ := Module.finrank_eq_zero_iff.mp h (⟨f, hfK⟩ : K)
  have hzero : b • f = 0 := congrArg Subtype.val hbf
  have hfzero : f = 0 := calc
    f = b⁻¹ • (b • f) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
    _ = 0 := by rw [hzero, smul_zero]
  simp only [hfzero, norm_zero, zero_ne_one] at hf

set_option maxHeartbeats 4000000 in
/-- One separation threshold and one inverse-distance constant control the
actual occupation-energy perturbation under independent rigid motions. -/
theorem exists_assignmentHighEnergyPerturbation_rigid_uniform
    {n : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons)
    {g : ℝ} (hg : 0 < g) :
    ∃ I r₀ : ℝ, 0 ≤ I ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
      (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ),
      r₀ ≤ r → ‖e‖ = 1 → c true - c false = r • e →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10) →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false)
        (rotateConfiguration (nuclearFragment m ν false) A Z₁) →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true)
        (rotateConfiguration (nuclearFragment m ν true) B Z₂) →
      let q := clusterAssignmentAllocation σ
      let δ := clusterCrossNormBound m n (r / 2) + |closedDirichletGroundEnergy m Y
        (clusterOccupationSector (r / 10) c q) - clusterOccupationThreshold m Y ν q|
      δ ≤ g / 4 ∧ δ ≤ I * r⁻¹ := by
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  obtain ⟨K, _, hTail⟩ := exists_fullProductAmbientGroundSpan_scaledCutoff_invRadius_rigid_uniform
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  obtain ⟨a, M, ha, hM, hCutoffEnergy⟩ :=
    exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_excess_le_rigid_uniform
      m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  let I := 2 * ((n : ℝ) + (m.electrons : ℝ)) ^ 2 + 4 * M
  let r₀ := max 5 (max (2 * K / (4 / 5)) (2 * I / (g / 2)))
  refine ⟨I, r₀, by dsimp only [I]; positivity, ?_⟩
  intro A B c Y e r hr he hSep hNuc hY₁ hY₂
  let T : ℝ := (4 / 5) * r
  have hr₅ : (5 : ℝ) ≤ r := (le_max_left _ _).trans hr
  have hrPos : 0 < r := (by norm_num : (0 : ℝ) < 5).trans_le hr₅
  have hT : 0 < T := mul_pos (by norm_num) hrPos
  have hTρ : T / 8 ≤ r / 10 := by dsimp only [T]; ring_nf; rfl
  have hKT : 2 * K ≤ T := by
    have h := (le_max_left (2 * K / (4 / 5)) (2 * I / (g / 2))).trans ((le_max_right 5 _).trans hr)
    exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 4 / 5)).mp h
  have hLarge : 2 * I / (g / 2) ≤ r := (le_max_right _ _).trans ((le_max_right 5 _).trans hr)
  obtain ⟨hρ, hd, hFar, hFour, _⟩ := clusterAssignment_tenth_geometry c e hrPos he hSep
  let q := clusterAssignmentAllocation σ
  let Y₁ := translate m₁ (c false) (rotateConfiguration m₁ A Z₁)
  let Y₂ := translate m₂ (c true) (rotateConfiguration m₂ B Z₂)
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
  let i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)) :=
    ⟨0, rigid_groundFinrank_pos m₁ Y₁ hZ₁⟩
  let j : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))) :=
    ⟨0, rigid_groundFinrank_pos m₂ Y₂ hZ₂⟩
  obtain ⟨p, hp⟩ := exists_fullProductGroundBasisFamilyLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let J := fullProductAmbientEmbedding S
  let v := p (i, j)
  let vT := fullProductScaledGroundBallFormCutoff S (c false) (c true) hT v
  have hvNorm : ‖J v‖ = 1 := by
    change ‖fullProductAmbientEmbedding S (p (i, j))‖ = 1
    rw [hp, ← (spinorL2ClusterSplit S).norm_map, spinorL2ClusterSplit_product, norm_l2ProductTensor,
      LinearIsometry.norm_map, LinearIsometry.norm_map]
    have h₁ : ‖(coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val‖ = 1 :=
      (coulombGroundBasisVectorOfBinding_orthonormal m₁ Y₁ hb₁).norm_eq_one i
    have h₂ : ‖(coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val‖ = 1 :=
      (coulombGroundBasisVectorOfBinding_orthonormal m₂ Y₂ hb₂).norm_eq_one j
    exact (congrArg₂ (fun x y : ℝ => x * y) h₁ h₂).trans (one_mul _)
  have hvGround : J v ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ :=
    Submodule.subset_span ⟨(i, j), (hp (i, j)).symm⟩
  have hClose : ‖J vT - J v‖ ≤ 1 / 2 := by
    have h := hTail A B (c false) (c true) hT hb₁ hb₂ ⟨J v, hvGround⟩
    change ‖ambientScaledProductBallCutoff (productTranslationVector S (c false) (c true)) T (J v) -
      J v‖ ≤ (K / T) * ‖J v‖ at h
    rw [hvNorm, mul_one] at h
    change ‖fullProductAmbientEmbedding S vT - J v‖ ≤ _
    dsimp only [vT]
    rw [fullProductScaledGroundBallFormCutoff_ambient]
    exact h.trans ((div_le_iff₀ hT).2 (by linarith only [hKT]))
  let t : ℝ := ‖J vT‖
  have htHalf : 1 / 2 ≤ t := by
    have h := norm_sub_le (J vT) (J vT - J v)
    rw [sub_sub_cancel, hvNorm] at h
    linarith only [h, hClose]
  have ht : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le htHalf
  let d : ℂ := ↑t⁻¹
  have hdNorm : ‖d‖ = t⁻¹ := by
    simp only [d, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  have hdSq : ‖d‖ ^ 2 ≤ 4 := by
    have hInv : t⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ ht]
      linarith only [htHalf]
    rw [hdNorm]
    nlinarith only [mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hInv), hInv]
  let centers := productTranslationVector S (c false) (c true)
  let f := scaledProductBallCutoff centers T
  let Ω := clusterAssignmentCell (r / 10) c σ
  have hvMem : vT ∈ fullProductDirichletFormDomain S Ω :=
    fullProductScalarMultiplier_mem_fullProductDirichletFormDomain S f
      (scaledProductBallCutoff_contDiff centers T)
      (scaledProductBallCutoff_blockPerm S (c false) (c true) T)
      (scaledProductBallCutoff_norm_le_one centers T)
      ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 centers hT).1 Ω
      (scaledProductBallCutoff_nonzero_mem_assignment c σ S rfl hT hTρ) v
  let p₁ : fullProductDirichletFormDomain S Ω := d • ⟨vT, hvMem⟩
  let L := occupationAssignmentGraphEquiv hρ hFour q σ rfl S rfl
  let u := L.symm p₁
  have hL : L u = p₁ := L.apply_symm_apply _
  have hNorm : ‖J p₁.val‖ = 1 := by
    change ‖J (d • vT)‖ = 1
    rw [map_smul, norm_smul, hdNorm]
    exact inv_mul_cancel₀ ht.ne'
  have hMass := occupationAssignmentGraphEquiv_mass hρ hFour q σ rfl S rfl u
  rw [hL, fullProductFormMass_eq_norm_sq_ambientEmbedding, hNorm, one_pow] at hMass
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let w₁ := coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i
  let w₂ := coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ j
  have hProd : J v = spinorAmbientProduct S (formEmbedding S.card w₁).val
      (formEmbedding (n - S.card) w₂).val := by
    dsimp only [w₁, w₂]
    rw [formEmbedding_coulombGroundBasisFormOfBinding, formEmbedding_coulombGroundBasisFormOfBinding]
    exact hp (i, j)
  have hTrialEnergy : (F vT vT).re ≤ M / r := by
    have hCut : (F vT vT).re ≤ M / T ^ 2 * Real.exp (-a * T) :=
      hCutoffEnergy A B (c false) (c true) hT w₁ w₂ v
        (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i)
        (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ j) hProd
    have hSq : r ≤ T ^ 2 := by
      have hTwo : 2 ≤ T := by dsimp only [T]; linarith only [hr₅]
      have hTwice : r ≤ 2 * T := by dsimp only [T]; linarith only [hrPos]
      exact hTwice.trans ((mul_le_mul_of_nonneg_right hTwo hT.le).trans_eq (pow_two T).symm)
    have hExp : Real.exp (-a * T) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha.le hT.le])
    exact hCut.trans ((mul_le_of_le_one_right (div_nonneg hM (sq_nonneg T)) hExp).trans
      (div_le_div_of_nonneg_left hM hrPos hSq))
  have hE : clusterOccupationThreshold m Y ν q = E := by
    have h := clusterOccupationThreshold_bool_eq_twoFragmentEnergy m Y ν σ q rfl
    dsimp only at h
    rw [hY₁, hY₂] at h
    exact h
  have hDiag := occupationAssignmentGraphEquiv_decoupledAtEnergyPair_diag_re m Y ν hρ hd c q
    hFar hFour hNuc σ rfl S rfl (clusterOccupationThreshold m Y ν q) u
  dsimp only at hDiag
  rw [hL, hY₁, hY₂, hE] at hDiag
  have hTrial : (occupationDecoupledAtEnergyPair m Y ν hd c q hFar hNuc
      (clusterOccupationThreshold m Y ν q) u.val u.val).re ≤ (4 * M) / r := by
    rw [hE, ← hDiag]
    change (F (d • vT) (d • vT)).re ≤ _
    have hSmul : (F (d • vT) (d • vT)).re = ‖d‖ ^ 2 * (F vT vT).re := by
      simp only [ContinuousLinearMap.map_smulₛₗ, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      change (d * (conj d * F vT vT)).re = _
      rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
    rw [hSmul, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hTrialEnergy (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hdSq (div_nonneg hM hrPos.le))
  have hBound := clusterPerturbation_trueEnergy_tenth_le m Y ν hrPos c q hFar hFour hNuc
    u.val u.property hMass.symm (show 0 ≤ 4 * M by positivity) (half_pos hg) hTrial
  exact ⟨(hBound.2.2 hLarge).trans_eq (by ring), hBound.2.1⟩

end Isomerization
