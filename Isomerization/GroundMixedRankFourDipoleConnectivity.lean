import Isomerization.GroundMixedRankFourDipole
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity
import Isomerization.GroundMixedOctupoleQuadrupoleCubicMoments
import Isomerization.RelativeFrameSublevelLift

open MeasureTheory InnerProductSpace
open scoped BigOperators Gradient InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

/-- A nonzero fixed harmonic quartic paired in its source frame with a
nonzero independently rotating dipole has path-connected strict attraction. -/
theorem isPathConnected_of_rankFourDipole_source_coefficient
    (axis₀ : UnitSpatialSphere) (P : Spatial → ℝ)
    (hP : ∃ p : MvPolynomial (Fin 3) ℝ, p.IsHomogeneous 4 ∧ ∀ x : Spatial, p.eval (fun i => x i) = P x)
    (hTrace : ∀ x, (spatialHessianMatrix P x).trace = 0) (hPn : P ≠ 0)
    (d : Spatial) (hd : d ≠ 0) (J : SpatialSO3 × SpatialSO3 → ℝ)
    (hJ : ∀ U V, J (U, V) = ⟪∇ (exteriorHomogeneousPotential 4 P) (axis axis₀ U⁻¹).val,
      toIsometry (U⁻¹ * V) d⟫_ℝ) :
    IsPathConnected {p | J p < 0} := by
  obtain ⟨p, hp, hEval⟩ := hP
  obtain ⟨A, hA⟩ := homogeneous_spatial_polynomial_is_diagonal_tensor p hp
  have hDiag : (fun x : Spatial => A (fun _ => x)) = P :=
    funext fun x => (hA x).trans (hEval x)
  have hdPos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let δ : UnitSpatialSphere := ⟨‖d‖⁻¹ • d, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hdPos.ne']⟩
  have hScale : d = ‖d‖ • δ.val := by
    change d = ‖d‖ • (‖d‖⁻¹ • d)
    rw [smul_smul, mul_inv_cancel₀ hdPos.ne', one_smul]
  have hPath := isPathConnected_dipoleFrames_exteriorHarmonicTensor A
    (hDiag ▸ hPn) (hDiag ▸ hTrace) axis₀ δ
  dsimp only at hPath
  rw [hDiag] at hPath
  convert hPath using 1
  ext ⟨U, V⟩
  have hAxis : axis (axis δ (U⁻¹ * V)) U = axis δ V := by
    rw [← axis_mul, mul_inv_cancel_left]
  have hTarget : toIsometry (U⁻¹ * V) d = ‖d‖ • (axis δ (U⁻¹ * V)).val := by
    change toIsometry (U⁻¹ * V) d = ‖d‖ • toIsometry (U⁻¹ * V) δ.val
    rw [← map_smul]
    exact congrArg (fun x => toIsometry (U⁻¹ * V) x) hScale
  have hPairing :
      J (U, V) = ‖d‖ * ⟪toIsometry U (∇ (exteriorHomogeneousPotential 4 P) (axis axis₀ U⁻¹).val),
        (axis δ V).val⟫_ℝ := by
    rw [hJ, hTarget, real_inner_smul_right]
    rw [← congrArg Subtype.val hAxis]
    rw [show (axis (axis δ (U⁻¹ * V)) U).val =
      toIsometry U (axis δ (U⁻¹ * V)).val from rfl, (toIsometry U).inner_map_map]
  simp only [Set.mem_setOf_eq, hPairing]
  constructor
  · intro h
    by_contra! hNonneg
    exact (not_lt_of_ge (mul_nonneg hdPos.le hNonneg)) h
  · exact mul_neg_of_pos_of_neg hdPos

private theorem continuousOn_gradient_exteriorQuartic
    (P : Spatial → ℝ) (hP : ContDiff ℝ 1 P) :
    ContinuousOn (∇ (exteriorHomogeneousPotential 4 P)) {x | x ≠ 0} := by
  let F := exteriorHomogeneousPotential 4 P
  have hF : ContDiffOn ℝ 1 F {x | x ≠ 0} := by
    intro x hx
    have hR : ContDiffAt ℝ 1 (fun y : Spatial => ‖y‖ ^ ((-9 : ℤ) : ℝ)) x :=
      (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
    have hR' : ContDiffAt ℝ 1 (fun y : Spatial => ‖y‖ ^ (-9 : ℤ)) x := by
      simpa only [Real.rpow_intCast] using hR
    exact (hR'.mul hP.contDiffAt).contDiffWithinAt
  change ContinuousOn ((toDual ℝ Spatial).symm ∘ fderiv ℝ F) {x | x ≠ 0}
  exact (toDual ℝ Spatial).symm.continuous.comp_continuousOn
    (hF.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl)

set_option maxHeartbeats 1000000 in
/-- The exact source-frame coefficient depends continuously on the two
labelled rotations. This only uses smoothness of the quartic profile. -/
theorem continuous_of_rankFourDipole_source_coefficient
    (axis₀ : UnitSpatialSphere) (P : Spatial → ℝ) (hP : ContDiff ℝ 1 P)
    (d : Spatial) (J : SpatialSO3 × SpatialSO3 → ℝ)
    (hJ : ∀ U V, J (U, V) = ⟪∇ (exteriorHomogeneousPotential 4 P) (axis axis₀ U⁻¹).val,
      toIsometry (U⁻¹ * V) d⟫_ℝ) :
    Continuous J := by
  let G (e : UnitSpatialSphere) := ∇ (exteriorHomogeneousPotential 4 P) e.val
  have hG : Continuous G := by
    refine (continuousOn_gradient_exteriorQuartic P hP).comp_continuous continuous_subtype_val ?_
    intro e
    have h : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
    exact norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  let D (W : SpatialSO3) := toIsometry W d
  have hPair : Continuous (fun W : SpatialSO3 => (W, d)) :=
    continuous_id.prodMk continuous_const
  have hD : Continuous D := by
    change Continuous ((fun p : SpatialSO3 × Spatial => toIsometry p.1 p.2) ∘
      (fun W : SpatialSO3 => (W, d)))
    exact continuous_action.comp hPair
  let K (p : UnitSpatialSphere × SpatialSO3) := ⟪G p.1, D p.2⟫_ℝ
  have hK : Continuous K := Continuous.inner (𝕜 := ℝ)
    (hG.comp continuous_fst) (hD.comp continuous_snd)
  have hFormula : J = K ∘ relativeFrameAngles axis₀ := funext fun p => hJ p.1 p.2
  rw [hFormula]
  exact hK.comp (continuous_relativeFrameAngles axis₀)

private theorem continuous_bodyFrameChargePosition_rankFour (m : Molecule)
    (ν : Fin m.nuclei → Bool) (b : Bool) (Z : Configuration (nuclearFragment m ν b))
    {k : ℕ} (l : FragmentChargeIndex m ν b k) :
    Continuous (fun x : Positions k => bodyFrameChargePosition m ν b Z x l) := by
  cases l with
  | inl l => exact continuous_const
  | inr l => exact continuous_apply l

private theorem measurable_mixedFragmentDensity_rankFour
    {k : ℕ} {i a : Type*} [Fintype i] [Fintype a]
    (u : i → sobolevGraphClosure k) (z : a → i → ℂ) (α : a → ℝ) :
    Measurable (fun p : Positions k => ∑ h, α h * fragmentCoefficientDensity u (z h) p) := by
  refine Finset.measurable_sum _ fun h _ => measurable_const.mul ?_
  unfold fragmentCoefficientDensity
  exact Finset.measurable_sum _ fun s _ =>
    (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Lp.stronglyMeasurable ((u i).val (s, none))).measurable).norm.pow_const 2

/-- The absolute fourth moment at each physical charge position is finite
for the independent mixture of isolated fragment ground states. -/
theorem integrable_mixedBodyFrameChargePosition_fourth_of_ground
    {k : ℕ} {i a : Type*} [Fintype i] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool) (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : i → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → i → ℂ) (α : a → ℝ) (l : FragmentChargeIndex m ν b k) :
    Integrable (fun p : Positions k => ‖∑ h, α h * fragmentCoefficientDensity u (z h) p‖ *
      ‖bodyFrameChargePosition m ν b Z p l‖ ^ 4) := by
  let K (x : Positions k) : ℝ := ‖bodyFrameChargePosition m ν b Z x l‖ ^ 4
  let C := 1 + ‖Z.val‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hK : Continuous K := (continuous_bodyFrameChargePosition_rankFour m ν b Z l).norm.pow _
  have hGrowth (x : Positions k) : ‖K x‖ ≤ C ^ 4 * (1 + ‖x‖) ^ 4 := by
    have hNorm : ‖bodyFrameChargePosition m ν b Z x l‖ ≤ C * (1 + ‖x‖) := by
      cases l with
      | inl j =>
        change ‖Z.val j‖ ≤ C * (1 + ‖x‖)
        dsimp only [C]
        nlinarith only [norm_le_pi_norm Z.val j, norm_nonneg x, norm_nonneg Z.val,
          mul_nonneg (norm_nonneg Z.val) (norm_nonneg x)]
      | inr j =>
        change ‖x j‖ ≤ C * (1 + ‖x‖)
        dsimp only [C]
        nlinarith only [norm_le_pi_norm x j, norm_nonneg Z.val,
          mul_nonneg (norm_nonneg Z.val) (norm_nonneg x)]
    rw [show ‖K x‖ = ‖bodyFrameChargePosition m ν b Z x l‖ ^ 4 from Real.norm_of_nonneg (by
      dsimp only [K]; positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hNorm _
  have h := (integrable_mixedFragmentCoefficientDensity_smul_of_ground
    (nuclearFragment m ν b) Z hk hNe u hu z α K hK (pow_nonneg hC _) 4 hGrowth).norm
  have hEq (p : Positions k) :
      ‖(∑ h, α h * fragmentCoefficientDensity u (z h) p) • K p‖ =
      ‖∑ h, α h * fragmentCoefficientDensity u (z h) p‖ * ‖bodyFrameChargePosition m ν b Z p l‖ ^ 4 := by
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ K p from pow_nonneg (norm_nonneg _) _)]
  simpa only [hEq] using h

section Ensemble

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false))
  (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ)

local notation "m₁" => nuclearFragment m ν false
local notation "m₂" => nuclearFragment m ν true
local notation "f₁" => (fun x : Positions S.card => ∑ h, α h * fragmentCoefficientDensity u (z h) x)
local notation "f₂" => (fun x : Positions (n - S.card) => ∑ h, β h * fragmentCoefficientDensity v (w h) x)
local notation "cubic₁" => (fun x : Positions S.card =>
  chargeOctupoleTensor (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁ x))
local notation "P₁" => mixedChargeHexadecapolarPolynomial volume (fragmentPointCharge m ν false)
  (bodyFrameChargePosition m ν false Z₁ (k := S.card)) f₁
local notation "d₂" => (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x)
local notation "Quintic" => mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β

set_option maxHeartbeats 10000000 in
/-- At all independent proper rotations the quantum fifth coefficient equals
the source-frame quartic exterior gradient paired with the transported dipole.
All moment integrability follows from isolated ground-state bounds. -/
theorem mixedProductBodyFrameQuintic_eq_rankFourDipole_source
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hC₁ : (mixedSpatialSymmetricCubic volume f₁ cubic₁).polynomial = 0)
    (hD₁ : (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x) = 0)
    (hQ₁ : (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0)
    (U V : SpatialSO3) :
    Quintic axis₀ (U, V) = ⟪∇ (exteriorHomogeneousPotential 4 P₁) (axis axis₀ U⁻¹).val,
      toIsometry (U⁻¹ * V) d₂⟫_ℝ := by
  let E := axis axis₀ U⁻¹
  let W := U⁻¹ * V
  let Z := rotateConfiguration m₂ (toIsometry W) Z₂
  let vr (j : j) := rotateClosedForm (n - S.card) (toIsometry W) (v j)
  let g (x : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity vr (w h) x
  have he : ‖E.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using E.property
  have hvr (j : j) : IsClosedFragmentGroundMinimizer m₂ Z _ (vr j) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ Z₂ (toIsometry W) (v j) (hv j)
  have hIntD₁ : Integrable (fun p => f₁ p • bodyFrameChargeDipole m ν false Z₁ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z₁ S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₁ Z₁ h₁ hN₁.le u hu z α _ hCont hB 1 hGrowth
  have hIntD₂ : Integrable (fun p => g p • bodyFrameChargeDipole m ν true Z p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₂ Z h₂ hN₂.le vr hvr w β _ hCont hB 1 hGrowth
  have hIntQ₁ : Integrable (fun p => f₁ p • bodyFrameChargeQuadrupole m ν false Z₁ p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z₁ S.card
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₁ Z₁ h₁ hN₁.le u hu z α _ hCont hB 2 hGrowth
  have hIntQ₂ : Integrable (fun p => g p • bodyFrameChargeQuadrupole m ν true Z p) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ :=
      continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z (n - S.card)
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₂ Z h₂ hN₂.le vr hvr w β _ hCont hB 2 hGrowth
  have hCov := (bodyFrameMixedDipoleQuadrupole_rotate m ν true Z₂ h₂ hN₂.le v hv w β W).1
  calc
    _ = _ := mixedProductBodyFrameQuintic_source m ν Z₁ Z₂ S u v z w α β axis₀ U V
    _ = _ := bodyFrameMultipoleMatrixCoefficient_mixedProduct_rankFourDipole m ν Z₁ Z S u vr z w α β
      E.val he hN₁ hN₂
      (fun ab s => integrable_bodyFrameQuintic_product_of_ground m ν Z₁ Z S u vr
        h₁ h₂ hN₁.le hN₂.le hu hvr (z ab.1) (w ab.2) E.val s)
      hIntD₁ hIntD₂ hIntQ₁ hIntQ₂
      (integrable_mixedOctupoleSourceTensor_of_ground m ν true Z h₂ hN₂.le vr hvr w β E.val)
      (measurable_mixedFragmentDensity_rankFour u z α) (measurable_mixedFragmentDensity_rankFour vr w β)
      (integrable_mixedBodyFrameChargePosition_fourth_of_ground m ν false Z₁ h₁ hN₁.le u hu z α)
      (integrable_mixedBodyFrameChargePosition_fourth_of_ground m ν true Z h₂ hN₂.le vr hvr w β)
      (integrable_mixedBodyFrameChargeOctupoleSlice_of_ground m ν false Z₁ h₁ hN₁.le u hu z α)
      hC₁ hD₁ hQ₁
    _ = _ := congrArg (fun d => ⟪∇ (exteriorHomogeneousPotential 4 P₁) E.val, d⟫_ℝ) hCov

set_option maxHeartbeats 6000000 in
/-- The actual strict negative orientation set of neutral independent
quantum mixtures in the quartic–dipole branch is path connected. -/
theorem isPathConnected_mixedProductGroundQuintic_rankFourDipole
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hC₁ : (mixedSpatialSymmetricCubic volume f₁ cubic₁).polynomial = 0)
    (hD₁ : (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x) = 0)
    (hQ₁ : (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0)
    (hP₁ : P₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    IsPathConnected {p | Quintic axis₀ p < 0} := by
  obtain ⟨p, hp, hEval, hTrace⟩ := exists_mixedChargeHexadecapolarMvPolynomial volume
    (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁ (k := S.card)) f₁
    (fun l => (continuous_bodyFrameChargePosition_rankFour m ν false Z₁ l).measurable)
    (measurable_mixedFragmentDensity_rankFour u z α)
    (integrable_mixedBodyFrameChargePosition_fourth_of_ground m ν false Z₁ h₁ hN₁.le u hu z α)
  exact isPathConnected_of_rankFourDipole_source_coefficient axis₀ P₁ ⟨p, hp, hEval⟩ hTrace hP₁ d₂ hd₂
    (Quintic axis₀) (mixedProductBodyFrameQuintic_eq_rankFourDipole_source m ν Z₁ Z₂ S
      u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hC₁ hD₁ hQ₁)

set_option maxHeartbeats 6000000 in
/-- The actual weighted fifth coefficient is continuous on the full
labelled rotation space in the quartic–dipole branch. -/
theorem continuous_mixedProductGroundQuintic_rankFourDipole
    (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (m₁).electrons) (hN₂ : n - S.card = (m₂).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v j))
    (hC₁ : (mixedSpatialSymmetricCubic volume f₁ cubic₁).polynomial = 0)
    (hD₁ : (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x) = 0)
    (hQ₁ : (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x) = 0) :
    Continuous (Quintic axis₀) := by
  obtain ⟨p, hp, hEval, _⟩ := exists_mixedChargeHexadecapolarMvPolynomial volume
    (fragmentPointCharge m ν false) (bodyFrameChargePosition m ν false Z₁ (k := S.card)) f₁
    (fun l => (continuous_bodyFrameChargePosition_rankFour m ν false Z₁ l).measurable)
    (measurable_mixedFragmentDensity_rankFour u z α)
    (integrable_mixedBodyFrameChargePosition_fourth_of_ground m ν false Z₁ h₁ hN₁.le u hu z α)
  obtain ⟨A, hA⟩ := homogeneous_spatial_polynomial_is_diagonal_tensor p hp
  have hDiag : (fun x : Spatial => A (fun _ => x)) = P₁ :=
    funext fun x => (hA x).trans (hEval x)
  have hSmooth : ContDiff ℝ 1 P₁ := by
    rw [← hDiag]
    exact A.contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)
  exact continuous_of_rankFourDipole_source_coefficient axis₀ P₁ hSmooth d₂ (Quintic axis₀)
    (mixedProductBodyFrameQuintic_eq_rankFourDipole_source m ν Z₁ Z₂ S
      u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hC₁ hD₁ hQ₁)

end Ensemble

end Isomerization
