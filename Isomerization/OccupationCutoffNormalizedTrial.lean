import Isomerization.FullProductCutoffGroundResidual
import Isomerization.FullProductOccupationEnergy
import Isomerization.OccupationScaledCutoff
import Isomerization.OccupationSchurScales
import Isomerization.GroundCutoffAndSourceRates

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 950000 in
/-- A supported cutoff product with physical norm at least one half supplies
an actual unit-mass Dirichlet trial, with at most twice its weak residual. -/
theorem exists_occupationNormalizedTrial_of_supported_weakResidual
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * ρ ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ ρ)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (E : ℝ) (p : fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ))
    (hp : (1 / 2 : ℝ) ≤ ‖fullProductAmbientEmbedding S p.val‖)
    (b : FermionAmbientL2 n) {ε : ℝ} (hε : ‖b‖ ≤ ε)
    (hWeak : ∀ w, fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S E w p.val =
        inner ℂ (fullProductAmbientEmbedding S w) b) :
    ∃ u : sobolevGraphClosure n,
      u ∈ closedDirichletFormDomain (clusterOccupationSector ρ c q) ∧ closedMass u = 1 ∧
      (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u u).re ≤ 2 * ε := by
  let J := fullProductAmbientEmbedding S
  let L := occupationAssignmentGraphEquiv hρ hFour q σ hσ S hS
  let F := fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
    (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S E
  let t : ℝ := ‖J p.val‖
  have ht : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hp
  let a : ℂ := ↑t⁻¹
  let p₁ := a • p
  let u := L.symm p₁
  have hL : L u = p₁ := L.apply_symm_apply _
  have ha : ‖a‖ = t⁻¹ := by
    simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le)]
  have hNorm : ‖J p₁.val‖ = 1 := by
    change ‖J (a • p.val)‖ = 1
    rw [map_smul, norm_smul, ha]
    exact inv_mul_cancel₀ ht.ne'
  have hMass := occupationAssignmentGraphEquiv_mass hρ hFour q σ hσ S hS u
  rw [hL, fullProductFormMass_eq_norm_sq_ambientEmbedding, hNorm, one_pow] at hMass
  refine ⟨u.val, u.property, hMass.symm, ?_⟩
  have hPair : F p₁.val p₁.val = inner ℂ (J p₁.val) (a • b) := by
    change F p₁.val (a • p.val) = _
    rw [map_smul, hWeak, inner_smul_right, smul_eq_mul]
  have hDiag := occupationAssignmentGraphEquiv_decoupledAtEnergyPair_diag_re m Y ν hρ hd c q
    hsep hFour hY σ hσ S hS E u
  dsimp only at hDiag
  rw [← hDiag, hL, hPair]
  have hInv : t⁻¹ ≤ 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ ht).2
    linarith only [show (1 / 2 : ℝ) ≤ t from hp]
  calc
    _ ≤ ‖inner ℂ (J p₁.val) (a • b)‖ := Complex.re_le_norm _
    _ ≤ ‖J p₁.val‖ * ‖a • b‖ := norm_inner_le_norm _ _
    _ ≤ 2 * ε := by
      rw [hNorm, one_mul, norm_smul, ha]
      exact mul_le_mul hInv hε (norm_nonneg _) (by norm_num)

set_option maxHeartbeats 1600000 in
/-- The actual wide cutoff of a unit product, using the assignment-cell
support estimate, yields a normalized occupation trial. -/
theorem exists_occupationNormalizedTrial_of_groundCutoff_weakResidual
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {ρ d R : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (hR : 0 < R) (hRρ : R / 8 ≤ ρ)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * ρ ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ ρ)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (E : ℝ) (p : fullProductFormDomain S) (hp : ‖fullProductAmbientEmbedding S p‖ = 1)
    (b : FermionAmbientL2 n) {ε : ℝ} (hε : ‖b‖ ≤ ε) :
    let J := fullProductAmbientEmbedding S
    let pR := fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p
    ‖J pR - J p‖ ≤ 1 / 2 →
    (∀ w, fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S E w pR =
        inner ℂ (J w) b) →
    ∃ u : sobolevGraphClosure n,
      u ∈ closedDirichletFormDomain (clusterOccupationSector ρ c q) ∧ closedMass u = 1 ∧
      (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u u).re ≤ 2 * ε := by
  intro J pR hClose hWeak
  let centers : Positions n := fun i => if i ∈ S then c false else c true
  let f := scaledProductBallCutoff centers R
  let Ω := clusterAssignmentCell ρ c σ
  have hsupp : ∀ x, f x ≠ 0 → x ∈ Ω :=
    scaledProductBallCutoff_nonzero_mem_assignment c σ S hS hR hRρ
  have hMem : pR ∈ fullProductDirichletFormDomain S Ω :=
    fullProductScalarMultiplier_mem_fullProductDirichletFormDomain S f
      (scaledProductBallCutoff_contDiff centers R)
      (scaledProductBallCutoff_blockPerm S (c false) (c true) R)
      (scaledProductBallCutoff_norm_le_one centers R)
      ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 centers hR).1 Ω hsupp p
  let v : fullProductDirichletFormDomain S Ω := ⟨pR, hMem⟩
  have hNorm : (1 / 2 : ℝ) ≤ ‖J pR‖ := by
    have h := norm_sub_le (J pR) (J pR - J p)
    rw [sub_sub_cancel, hp] at h
    linarith only [h, hClose]
  exact exists_occupationNormalizedTrial_of_supported_weakResidual m Y ν hρ hd c q hsep hFour hY
    σ hσ S hS E v hNorm b hε hWeak

set_option maxHeartbeats 1800000 in
/-- A concrete basis product supplies an actual unit-mass trial of fourth
order excess at the occupation threshold. Its constants are chosen before
the two translations and before choosing the product basis vector. -/
theorem exists_occupationBasisCutoffTrial_inv_fourth
    (m : Molecule) (ν : Fin m.nuclei → Bool) (S : Finset (Fin n))
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial)
    {r : ℝ}, 5 ≤ r → 2 * B ≤ (4 / 5 : ℝ) * r → ‖e‖ = 1 → c true - c false = r • e →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10) →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      ∀ (q : ElectronAllocation Bool n) (σ : Fin n → Bool), clusterAssignmentAllocation σ = q →
      S = electronicRegionIndices (some ∘ σ) false →
      let m₁ := nuclearFragment m ν false
      let m₂ := nuclearFragment m ν true
      let Y₁ := translate m₁ (c false) Z₁
      let Y₂ := translate m₂ (c true) Z₂
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
        (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)))
        (j : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))))
        (p : fullProductFormDomain S),
        fullProductAmbientEmbedding S p = spinorAmbientProduct S
          (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val
          (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val →
        ∃ u : sobolevGraphClosure n,
          u ∈ closedDirichletFormDomain (clusterOccupationSector (r / 10) c q) ∧ closedMass u = 1 ∧
          ∀ (hd : 0 < r / 2)
            (hsep : Pairwise fun a b => 2 * (r / 10) + r / 2 ≤ dist (c a) (c b))
            (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10),
          (occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY
            (clusterOccupationThreshold m Y ν q) u u).re ≤ A * r⁻¹ ^ 4 := by
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  obtain ⟨a, M, ha, hM, hResidual⟩ :=
    exists_fullProductScaledGroundCutoff_exponential_weakResidual m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  obtain ⟨B, hB, hCut⟩ :=
    exists_fullProductAmbientGroundSpan_scaledCutoff_invRadius m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  let K := 6 * M / (a ^ 3 * (4 / 5 : ℝ) ^ 4)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨2 * K, B, by positivity, hB, ?_⟩
  intro Y c e r hr₅ hBR he hDist hY hY₁ hY₂ q σ hσ hS
  dsimp only
  intro hb₁ hb₂ i j p hp
  let Y₁ := translate m₁ (c false) Z₁
  let Y₂ := translate m₂ (c true) Z₂
  let T := (4 / 5 : ℝ) * r
  let J := fullProductAmbientEmbedding S
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 5).trans_le hr₅
  have hT : 0 < T := by dsimp only [T]; positivity
  have hT₄ : 4 ≤ T := by dsimp only [T]; linarith only [hr₅]
  have hTρ : T / 8 ≤ r / 10 := by dsimp only [T]; ring_nf; rfl
  have hGeo := clusterAssignment_tenth_geometry c e hr he hDist
  have hρ := hGeo.1
  have hd := hGeo.2.1
  have hsep := hGeo.2.2.1
  have hFour := hGeo.2.2.2.1
  have hNorm : ‖J p‖ = 1 := by
    change ‖fullProductAmbientEmbedding S p‖ = 1
    rw [hp, ← (spinorL2ClusterSplit S).norm_map, spinorL2ClusterSplit_product, norm_l2ProductTensor,
      LinearIsometry.norm_map, LinearIsometry.norm_map]
    have h₁ : ‖(coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val‖ = 1 :=
      (coulombGroundBasisVectorOfBinding_orthonormal m₁ Y₁ hb₁).norm_eq_one i
    have h₂ : ‖(coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val‖ = 1 :=
      (coulombGroundBasisVectorOfBinding_orthonormal m₂ Y₂ hb₂).norm_eq_one j
    exact (congrArg₂ (fun a b : ℝ => a * b) h₁ h₂).trans (one_mul _)
  have hpK : J p ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ :=
    Submodule.subset_span ⟨(i, j), hp.symm⟩
  let k : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := ⟨J p, hpK⟩
  have hClose : ‖J (fullProductScaledGroundBallFormCutoff S (c false) (c true) hT p) - J p‖ ≤ 1 / 2 := by
    have hh := hCut (c false) (c true) hT hb₁ hb₂ k
    change ‖ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) T (J p) - J p‖
      ≤ (B / T) * ‖J p‖ at hh
    rw [hNorm, mul_one] at hh
    have hhalf : B / T ≤ 1 / 2 := (div_le_iff₀ hT).2 (by linarith only [show 2 * B ≤ T from hBR])
    change ‖fullProductAmbientEmbedding S (fullProductScaledGroundBallFormCutoff S (c false) (c true) hT p) - J p‖ ≤ _
    rw [fullProductScaledGroundBallFormCutoff_ambient]
    exact hh.trans hhalf
  obtain ⟨b, hb, hWeak⟩ := hResidual (c false) (c true) hT hT₄ hb₁ hb₂ i j p hp
  have hb' : ‖b‖ ≤ K * r⁻¹ ^ 4 :=
    hb.trans (scaledCutoff_kineticResidual_le_inv_fourth ha hM hr (by norm_num) (le_rfl : (4 / 5 : ℝ) * r ≤ T))
  have hE : clusterOccupationThreshold m Y ν q = E := by
    have hh := clusterOccupationThreshold_bool_eq_twoFragmentEnergy m Y ν σ q hσ
    dsimp only at hh
    rw [← hS, hY₁, hY₂] at hh
    exact hh
  have hWeak' (w : fullProductFormDomain S) :
      fullDecoupledAtEnergyPair m₁ (nuclearFragmentConfiguration m Y ν false)
        m₂ (nuclearFragmentConfiguration m Y ν true) S (clusterOccupationThreshold m Y ν q) w
        (fullProductScaledGroundBallFormCutoff S (c false) (c true) hT p) = inner ℂ (J w) b := by
    change fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S (clusterOccupationThreshold m Y ν q) w
      (fullProductScaledGroundBallFormCutoff S (c false) (c true) hT p) = _
    rw [hY₁, hY₂, hE]
    exact hWeak w
  obtain ⟨u, hu, hm, hTrial⟩ := exists_occupationNormalizedTrial_of_groundCutoff_weakResidual
    m Y ν hρ hd hT hTρ c q hsep hFour hY σ hσ S hS (clusterOccupationThreshold m Y ν q)
    p hNorm b hb' hClose hWeak'
  exact ⟨u, hu, hm, fun _ _ _ => hTrial.trans_eq (by ring)⟩

end Isomerization

