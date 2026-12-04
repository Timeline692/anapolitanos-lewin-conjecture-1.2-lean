import Isomerization.LabelledCoulombForceCancellation
import Isomerization.NeutralCoulombSource
import Isomerization.FragmentTranslationDirichletSectorContinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Filter MeasureTheory Set
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

/-- The directional derivative of one inverse-distance term has a uniform
first-order error around the monopole derivative on the separated ray. -/
theorem abs_radialCoulombForce_add_inv_sq_le (e z : Spatial) (he : ‖e‖ = 1) {r : ℝ}
    (hr : 0 < r) (hz : ‖z‖ ≤ r / 2) :
    |radialCoulombForce e (r • e + z) + 1 / r ^ 2| ≤ 48 * ‖z‖ / r ^ 3 := by
  let t := ‖r • e + z‖
  let w := ‖z‖
  let I := ⟪e, z⟫_ℝ
  have hUnit : ‖r • e‖ = r := by simp [norm_smul, he, Real.norm_eq_abs, abs_of_pos hr]
  have hDiff : |t - r| ≤ w := by
    rw [← hUnit]
    simpa only [t, w, add_sub_cancel_left] using abs_norm_sub_norm_le (r • e + z) (r • e)
  have hHalf : r / 2 ≤ t := by linarith only [neg_abs_le (t - r), hDiff, hz]
  have hUpper : t ≤ 3 * r / 2 := by linarith only [le_abs_self (t - r), hDiff, hz]
  have ht : 0 < t := (by positivity : 0 < r / 2).trans_le hHalf
  have hI : |I| ≤ w := by simpa only [I, w, he, one_mul] using abs_real_inner_le_norm e z
  have hInner : ⟪e, r • e + z⟫_ℝ = r + I := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have hFrac : radialCoulombForce e (r • e + z) + 1 / r ^ 2 =
      (t ^ 3 - (r + I) * r ^ 2) / (t ^ 3 * r ^ 2) := by
    rw [radialCoulombForce, hInner, zpow_neg]
    change -(r + I) * (t ^ 3)⁻¹ + 1 / r ^ 2 = _
    field_simp
    ring
  have hPoly : t ^ 2 + t * r + r ^ 2 ≤ 5 * r ^ 2 := by
    have hSquare := pow_le_pow_left₀ ht.le hUpper 2
    have hProd := mul_le_mul_of_nonneg_right hUpper hr.le
    nlinarith only [hSquare, hProd, sq_nonneg r]
  have hNumerator : |t ^ 3 - (r + I) * r ^ 2| ≤ 6 * r ^ 2 * w := by
    rw [show t ^ 3 - (r + I) * r ^ 2 = (t - r) * (t ^ 2 + t * r + r ^ 2) - I * r ^ 2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ t ^ 2 + t * r + r ^ 2 by positivity),
      abs_of_nonneg (sq_nonneg r)]
    have hFirst := mul_le_mul hDiff hPoly (by positivity : 0 ≤ t ^ 2 + t * r + r ^ 2) (norm_nonneg z)
    have hSecond := mul_le_mul_of_nonneg_right hI (sq_nonneg r)
    nlinarith only [hFirst, hSecond]
  rw [hFrac, abs_div, abs_of_pos (show 0 < t ^ 3 * r ^ 2 by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < t ^ 3 * r ^ 2)).mpr
  refine hNumerator.trans ?_
  calc
    _ = (48 * ‖z‖ / r ^ 3) * ((r / 2) ^ 3 * r ^ 2) := by
      dsimp only [w]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hHalf 3) (sq_nonneg r)) (by positivity)

section Charges

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open private abs_signedChargeCrossSum_sub_le_uniform from Isomerization.NeutralCoulombSource in
/-- The full signed outward derivative differs from the signed monopole
derivative by an explicit bound in the relative support radius. -/
theorem abs_labelledCoulombCrossForce_add_monopole_le
    (e : Spatial) (he : ‖e‖ = 1) (q : ι → ℝ) (p : κ → ℝ) (u : ι → Spatial) (v : κ → Spatial)
    {r η : ℝ} (hr : 0 < r) (hηSmall : η ≤ 1 / 4)
    (hu : ∀ i, ‖u i‖ ≤ η * r) (hv : ∀ j, ‖v j‖ ≤ η * r) :
    |labelledCoulombCrossForce e (r • e) q p u v + (∑ i, q i) * (∑ j, p j) / r ^ 2| ≤
      (96 * η / r ^ 2) * absChargeSum q * absChargeSum p := by
  have hK (i j) : |radialCoulombForce e (r • e + (v j - u i)) - -(1 / r ^ 2)| ≤ 96 * η / r ^ 2 := by
    have hSize : ‖v j - u i‖ ≤ 2 * η * r := (norm_sub_le _ _).trans (by linarith only [hu i, hv j])
    have hHalf : ‖v j - u i‖ ≤ r / 2 := hSize.trans (by
      nlinarith only [mul_le_mul_of_nonneg_right hηSmall hr.le])
    rw [sub_neg_eq_add]
    refine (abs_radialCoulombForce_add_inv_sq_le e (v j - u i) he hr hHalf).trans ?_
    calc
      _ ≤ 48 * (2 * η * r) / r ^ 3 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSize (by norm_num)) (by positivity)
      _ = _ := by field_simp; ring
  have h := abs_signedChargeCrossSum_sub_le_uniform q p u v
    (fun z => radialCoulombForce e (r • e + z)) (fun _ => -(1 / r ^ 2)) hK
  have hMonopole : signedChargeCrossSum q p u v (fun _ => -(1 / r ^ 2)) =
      -((∑ i, q i) * (∑ j, p j) / r ^ 2) := by
    simp only [signedChargeCrossSum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hMonopole, sub_neg_eq_add] at h
  exact h

/-- Differentiate the literal signed Coulomb ray at any positive radius
whose two labelled charge lists lie in sufficiently small relative balls. -/
theorem hasDerivAt_signedChargeCrossSum_radial
    (e : Spatial) (he : ‖e‖ = 1) (q : ι → ℝ) (p : κ → ℝ) (u : ι → Spatial) (v : κ → Spatial)
    {r η : ℝ} (hr : 0 < r) (hηSmall : η ≤ 1 / 4)
    (hu : ∀ i, ‖u i‖ ≤ η * r) (hv : ∀ j, ‖v j‖ ≤ η * r) :
    HasDerivAt (fun s : ℝ => signedChargeCrossSum q p u v (fun z => ‖s • e + z‖⁻¹))
      (labelledCoulombCrossForce e (r • e) q p u v) r := by
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  let z := v j - u i
  have hSize : ‖z‖ ≤ r / 2 := (norm_sub_le _ _).trans (by
    nlinarith only [hu i, hv j, mul_le_mul_of_nonneg_right hηSmall hr.le])
  have hNonzero : z + r • e ≠ 0 := by
    intro h
    have hz : z = -(r • e) := eq_neg_of_add_eq_zero_left h
    rw [hz, norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hr] at hSize
    linarith only [hSize, hr]
  simpa only [z, add_comm] using (hasDerivAt_inverseNorm_radialLine e z hNonzero).const_mul (q i * p j)

/-- For an attractive charge product, an inward displacement lowers the
literal signed Coulomb kernel by a quantitative amount, uniformly over all
positions in the prescribed separated support balls. -/
theorem signedChargeCrossSum_radial_descent
    (e : Spatial) (he : ‖e‖ = 1) (q : ι → ℝ) (p : κ → ℝ) (u : ι → Spatial) (v : κ → Spatial)
    {a b η γ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hη : 0 ≤ η) (hηSmall : η ≤ 1 / 4) (hγ : 0 < γ)
    (hAttract : 96 * η * absChargeSum q * absChargeSum p + γ ≤ -((∑ i, q i) * (∑ j, p j)))
    (hu : ∀ i, ‖u i‖ ≤ η * a) (hv : ∀ j, ‖v j‖ ≤ η * a) :
    (γ / b ^ 2) * (b - a) ≤
      signedChargeCrossSum q p u v (fun z => ‖b • e + z‖⁻¹) -
        signedChargeCrossSum q p u v (fun z => ‖a • e + z‖⁻¹) := by
  let f (r : ℝ) := signedChargeCrossSum q p u v (fun z => ‖r • e + z‖⁻¹)
  have hU (r) (hr : r ∈ Icc a b) i : ‖u i‖ ≤ η * r :=
    (hu i).trans (mul_le_mul_of_nonneg_left hr.1 hη)
  have hV (r) (hr : r ∈ Icc a b) j : ‖v j‖ ≤ η * r :=
    (hv j).trans (mul_le_mul_of_nonneg_left hr.1 hη)
  have hD (r) (hr : r ∈ Icc a b) : HasDerivAt f (labelledCoulombCrossForce e (r • e) q p u v) r :=
    hasDerivAt_signedChargeCrossSum_radial e he q p u v (ha.trans_le hr.1) hηSmall (hU r hr) (hV r hr)
  refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := f)
    (fun r hr => (hD r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hD r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  intro r hri
  have hr : r ∈ Icc a b := interior_subset hri
  have hrPos := ha.trans_le hr.1
  rw [(hD r hr).deriv]
  have hErr := abs_labelledCoulombCrossForce_add_monopole_le e he q p u v hrPos hηSmall (hU r hr) (hV r hr)
  have hLow := (neg_abs_le _).trans' (neg_le_neg hErr)
  have hScale := div_le_div_of_nonneg_right hAttract (sq_nonneg r)
  simp only [div_mul_eq_mul_div, add_div, neg_div] at hScale hLow
  refine (div_le_div_of_nonneg_left hγ.le (by positivity) (pow_le_pow_left₀ hrPos.le hr.2 2)).trans ?_
  linarith only [hLow, hScale]

end Charges

/-- The actual charged two-fragment kernel has the signed monopole
radial derivative up to the relative support-radius error. -/
theorem hasDerivAt_bodyFrameCrossKernelSum_radial_with_monopole_error
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (e : Spatial) (he : ‖e‖ = 1) {k₁ k₂ : ℕ} (x : Positions k₁) (y : Positions k₂)
    {r η : ℝ} (hr : 0 < r) (hηSmall : η ≤ 1 / 4)
    (hx : ∀ i, ‖bodyFrameChargePosition m ν false Z₁ x i‖ ≤ η * r)
    (hy : ∀ j, ‖bodyFrameChargePosition m ν true Z₂ y j‖ ≤ η * r) :
    let F := bodyFrameCoulombCrossForce m ν Z₁ Z₂ e (r • e) x y
    HasDerivAt (fun s : ℝ => bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun z => ‖s • e + z‖⁻¹) (x, y)) F r ∧
    |F + (((nuclearFragment m ν false).electrons : ℝ) - k₁) *
      (((nuclearFragment m ν true).electrons : ℝ) - k₂) / r ^ 2| ≤
      (96 * η / r ^ 2) * (((nuclearFragment m ν false).electrons : ℝ) + k₁) *
        (((nuclearFragment m ν true).electrons : ℝ) + k₂) := by
  refine ⟨hasDerivAt_signedChargeCrossSum_radial e he _ _ _ _ hr hηSmall hx hy, ?_⟩
  simpa only [fragmentPointCharge_sum, absChargeSum_fragmentPointCharge] using
    abs_labelledCoulombCrossForce_add_monopole_le e he
      (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
      (bodyFrameChargePosition m ν false Z₁ x) (bodyFrameChargePosition m ν true Z₂ y) hr hηSmall hx hy

private theorem clusterCrossCoulomb_eq_bodyFrame_radial
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) (r : ℝ) (hSep : c true - c false = r • e)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    {k₁ k₂ : ℕ} (x : Positions k₁) (y : Positions k₂) :
    clusterCrossCoulomb m Y ν (x + fun _ => c false) (y + fun _ => c true) =
      bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun z => ‖r • e + z‖⁻¹) (x, y) := by
  rw [clusterCrossCoulomb_signedChargeCrossSum m Y ν _ _ (c false) (c true), hSep]
  change clusterCrossKernelSum m Y ν (c false) (c true) _ _ _ = _
  rw [clusterCrossKernelSum_eq_bodyFrameCrossKernelSum m Y ν Z₁ Z₂ c hY₁ hY₂
    (fun z => ‖r • e + z‖⁻¹) (x + fun _ => c false, y + fun _ => c true)]
  simp only [add_sub_cancel_right]

/-- Exact inward decrease of the physical cross potential between two
rigid layouts with the same body configurations and electronic coordinates. -/
theorem clusterCrossCoulomb_radial_descent
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ b, Configuration (nuclearFragment m ν b)) (Y₀ Y₁ : Configuration m)
    (c₀ c₁ : Bool → Spatial) (e : Spatial) (he : ‖e‖ = 1)
    {k₁ k₂ : ℕ} (x : Positions k₁) (y : Positions k₂)
    {a b η γ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hη : 0 ≤ η) (hηSmall : η ≤ 1 / 4) (hγ : 0 < γ)
    (hSep₀ : c₀ true - c₀ false = a • e) (hSep₁ : c₁ true - c₁ false = b • e)
    (hY₀ : ∀ j, nuclearFragmentConfiguration m Y₀ ν j = translate (nuclearFragment m ν j) (c₀ j) (Z j))
    (hY₁ : ∀ j, nuclearFragmentConfiguration m Y₁ ν j = translate (nuclearFragment m ν j) (c₁ j) (Z j))
    (hAttract : 96 * η * (((nuclearFragment m ν false).electrons : ℝ) + k₁) *
      (((nuclearFragment m ν true).electrons : ℝ) + k₂) + γ ≤
      -((((nuclearFragment m ν false).electrons : ℝ) - k₁) *
        (((nuclearFragment m ν true).electrons : ℝ) - k₂)))
    (hx : ∀ i, ‖bodyFrameChargePosition m ν false (Z false) x i‖ ≤ η * a)
    (hy : ∀ j, ‖bodyFrameChargePosition m ν true (Z true) y j‖ ≤ η * a) :
    (γ / b ^ 2) * (b - a) ≤
      clusterCrossCoulomb m Y₁ ν (x + fun _ => c₁ false) (y + fun _ => c₁ true) -
        clusterCrossCoulomb m Y₀ ν (x + fun _ => c₀ false) (y + fun _ => c₀ true) := by
  rw [clusterCrossCoulomb_eq_bodyFrame_radial m ν (Z false) (Z true) Y₀ c₀ e a hSep₀ (hY₀ false) (hY₀ true),
    clusterCrossCoulomb_eq_bodyFrame_radial m ν (Z false) (Z true) Y₁ c₁ e b hSep₁ (hY₁ false) (hY₁ true)]
  exact signedChargeCrossSum_radial_descent e he (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
    _ _ ha hab hη hηSmall hγ
    (by simpa only [fragmentPointCharge_sum, absChargeSum_fragmentPointCharge] using hAttract) hx hy

open private fragmentTotalPotential_translate from Isomerization.FragmentTranslation in
/-- The full physical multiplication potential inherits the ionic descent
when both electronic groups and their nuclei move rigidly with their centres. -/
theorem clusterTotalCoulombPotential_radial_descent {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (S : Finset (Fin n))
    (Z : ∀ b, Configuration (nuclearFragment m ν b)) (Y₀ Y₁ : Configuration m)
    (c₀ c₁ : Bool → Spatial) (e : Spatial) (he : ‖e‖ = 1)
    (x : Positions S.card) (y : Positions (n - S.card))
    {a b η γ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hη : 0 ≤ η) (hηSmall : η ≤ 1 / 4) (hγ : 0 < γ)
    (hSep₀ : c₀ true - c₀ false = a • e) (hSep₁ : c₁ true - c₁ false = b • e)
    (hY₀ : ∀ j, nuclearFragmentConfiguration m Y₀ ν j = translate (nuclearFragment m ν j) (c₀ j) (Z j))
    (hY₁ : ∀ j, nuclearFragmentConfiguration m Y₁ ν j = translate (nuclearFragment m ν j) (c₁ j) (Z j))
    (hAttract : 96 * η * (((nuclearFragment m ν false).electrons : ℝ) + S.card) *
      (((nuclearFragment m ν true).electrons : ℝ) + (n - S.card : ℕ)) + γ ≤
      -((((nuclearFragment m ν false).electrons : ℝ) - S.card) *
        (((nuclearFragment m ν true).electrons : ℝ) - (n - S.card : ℕ))))
    (hx : ∀ i, ‖bodyFrameChargePosition m ν false (Z false) x i‖ ≤ η * a)
    (hy : ∀ j, ‖bodyFrameChargePosition m ν true (Z true) y j‖ ≤ η * a) :
    let X (c : Bool → Spatial) := (electronicClusterFinSplit S).symm (x + fun _ => c false, y + fun _ => c true)
    (γ / b ^ 2) * (b - a) ≤
      (nuclearRepulsion m Y₁ + fragmentElectronicPotential m Y₁ (X c₁)) -
        (nuclearRepulsion m Y₀ + fragmentElectronicPotential m Y₀ (X c₀)) := by
  dsimp only
  rw [clusterCoulombPotential_split m Y₁ ν S, clusterCoulombPotential_split m Y₀ ν S,
    hY₀ false, hY₀ true, hY₁ false, hY₁ true]
  simp only [fragmentTotalPotential_translate]
  simpa only [add_sub_add_left_eq_sub] using clusterCrossCoulomb_radial_descent m ν Z Y₀ Y₁ c₀ c₁ e he x y
    ha hab hη hηSmall hγ hSep₀ hSep₁ hY₀ hY₁ hAttract hx hy

set_option maxHeartbeats 4500000 in
/-- A uniform pointwise gain of the physical Coulomb potential on a fixed
occupation sector gives the same mass-weighted gain in the frozen energy. -/
theorem exists_le_closedFragmentTranslationEnergyExpectation_sub_of_sector_coulomb_gain :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ s < r / 8, ∀ (c y₀ y₁ : Bool → Spatial),
      (∑ a, ‖y₀ a‖) ≤ r / (2 * C) → (∑ a, ‖y₁ a‖) ≤ r / (2 * C) →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      ∀ (m : Molecule) (Y : Configuration m) (q : ElectronAllocation Bool m.electrons) (D : ℝ),
      (∀ x ∈ clusterOccupationClosedSector s c q,
        D ≤ fragmentTranslationCoulombPotential m Y r c y₁ x -
          fragmentTranslationCoulombPotential m Y r c y₀ x) →
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector s c q),
      D * closedMass u ≤ closedFragmentTranslationEnergyExpectation m Y r c y₁ u -
        closedFragmentTranslationEnergyExpectation m Y r c y₀ u := by
  obtain ⟨C₀, hC₀, hPair⟩ := exists_closedCoulomb_pair_affineLine_integral_derivatives (A := Bool)
  let C := C₀ + 1
  refine ⟨C, by dsimp only [C]; positivity,
    fun r hr s hs c y₀ y₁ hy₀ hy₁ hSep m Y q D hGain u hu => ?_⟩
  let S := clusterOccupationClosedSector s c q
  let W (p : Spins m.electrons) (x : Positions m.electrons) := ‖u.val (p, none) x‖ ^ 2
  let P (z : Bool → Spatial) := fragmentTranslationCoulombPotential m Y r c z
  have hWE (p : Spins m.electrons) : Integrable (W p) := spinorL2_integrable_norm_sq (u.val (p, none))
  have hPairInt (z : Bool → Spatial) (hz : (∑ a, ‖z a‖) ≤ r / (2 * C))
      (p : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :
      Integrable (fun x => fragmentTranslationInvDistance r c z (moleculeCoulombPosition m Y i x)
        (moleculeCoulombPosition m Y j x) * W p x) := by
    have hSmall : (∑ a, ‖z a‖) < r / (2 * C₀) := hz.trans_lt
      (div_lt_div_of_pos_left hr (by positivity) (by dsimp only [C]; linarith))
    have ht : (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r C₀ z (0 : Bool → Spatial) := by
      simpa only [fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero] using hSmall
    simpa only [zero_smul, add_zero] using (hPair r hr c z 0 m Y u p i j 0 ht).1
  have hInt (z : Bool → Spatial) (hz : (∑ a, ‖z a‖) ≤ r / (2 * C)) (p : Spins m.electrons) :
      Integrable (fun x => P z x * W p x) := by
    simp only [P, fragmentTranslationCoulombPotential_eq_labelled_sum, Finset.sum_mul, mul_assoc]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (hPairInt z hz p i j).const_mul _
  have hOff (p : Spins m.electrons) : ∀ᵐ x : Positions m.electrons ∂volume, x ∉ S → u.val (p, none) x = 0 :=
    (ae_restrict_iff' (clusterOccupationClosedSector_isClosed s c q).measurableSet.compl).mp
      (closedDirichletFormDomain_massEntry_ae_zero_of_subset (clusterOccupationClosedSector_isClosed s c q).measurableSet
        (clusterOccupationSector_subset_closedSector s c q) hu p)
  have hLE (p : Spins m.electrons) : ∀ᵐ x : Positions m.electrons ∂volume,
      D * W p x ≤ (P y₁ x - P y₀ x) * W p x := by
    filter_upwards [hOff p] with x hx
    by_cases hIn : x ∈ S
    · exact mul_le_mul_of_nonneg_right (hGain x hIn) (sq_nonneg _)
    · simp only [W, hx hIn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]
  have hDiff (p : Spins m.electrons) : Integrable (fun x => (P y₁ x - P y₀ x) * W p x) := by
    simpa only [sub_mul] using (hInt y₁ hy₁ p).sub (hInt y₀ hy₀ p)
  have hK := closedFragmentTranslationKineticExpectation_eq_of_mem_occupationSector r hr c y₁ y₀ hSep hs q hu
  unfold closedFragmentTranslationEnergyExpectation
  rw [hK, add_sub_add_left_eq_sub, closedMass_eq_integral]
  change D * (∑ p, ∫ x, W p x) ≤ (∑ p, ∫ x, P y₁ x * W p x) - (∑ p, ∫ x, P y₀ x * W p x)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← integral_const_mul, ← integral_sub (hInt y₁ hy₁ p) (hInt y₀ hy₀ p)]
  simpa only [sub_mul] using integral_mono_ae ((hWE p).const_mul D) (hDiff p) (hLE p)

end Isomerization
