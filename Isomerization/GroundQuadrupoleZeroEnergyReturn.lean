import Isomerization.GroundQuadrupoleEnergyReturn
import Isomerization.GroundQuarticAngularExit

open Set
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxHeartbeats 4200000 in
/-- The buffered exit from a zero of the actual leading quadrupole coefficient
connects the original strict endpoint to the prescribed product-reference endpoint. -/
theorem joinedIn_groundQuadrupole_zero_productReference_at_fixed_endpoints
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card)
    (v : b → sobolevGraphClosure (n - S.card)) (z : a × b → ℂ) (hz : z ≠ 0)
    (L R : M →ₗ[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hA : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hB : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R v).PosDef)
    (hDipole₁ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false Z₁)
      (fun i : a × b => u i.1) z z)
    (hDipole₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true Z₂)
      (fun i : a × b => v i.2) 1 1)
    (Q P : M) (hQS : Qᵀ = Q) (hQT : Q.trace = 0) (hPS : Pᵀ = P) (hPT : P.trace = 0)
    (hQ : 0 < L Q) (hP : 0 < R P)
    {rMin : ℝ} (Y : Ici rMin × Frames → Configuration m) (hY : Continuous Y)
    (D C₁ C₂ C₆ : ℝ) (r₀ r₁ : Ici rMin) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val)
    (U₀ U₁ : Frames) (margin : Frames → ℝ) (hMargin : Continuous margin) :
    let H (U : Frames) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i.1))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i.2)) z z thirdAxis.val 4).re
    let Pref (U : Frames) :=
      coulombQuadrupoleBilinear thirdAxis.val (rotateQuadrupole U.1 Q) (rotateQuadrupole U.2 P)
    H U₀ = 0 → margin U₀ < 0 → margin U₀ + C₆ / r₀.val < 0 →
      Pref U₁ < 0 → Pref U₁ + C₂ / r₁.val < 0 →
      (∀ r : Ici rMin, 1 ≤ r.val → ∀ U,
        r.val ^ (6 : ℕ) * (groundEnergy m (Y (r, U)) - D) ≤ r.val * H U + margin U + C₆ / r.val) →
      (∀ r : Ici rMin, 1 ≤ r.val → ∀ U,
        r.val ^ (5 : ℕ) * (groundEnergy m (Y (r, U)) - D) ≤ H U + C₁ / r.val) →
      (∀ r : Ici rMin, 1 ≤ r.val → ∀ U,
        r.val ^ (5 : ℕ) * (groundEnergy m (Y (r, U)) - D) ≤ Pref U + C₂ / r.val) →
      JoinedIn {Z : Configuration m | groundEnergy m Z < D} (Y (r₀, U₀)) (Y (r₁, U₁)) := by
  intro H Pref hZero hMarginNeg hEndpoint₀ hReference hEndpoint₁ hBound₆ hBound₁ hBound₂
  have he : ‖thirdAxis.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property
  have hNonzero : ∃ U, H U ≠ 0 := groundRotatedQuartic_nonzero_of_compressed_quadrupole_tests
    m ν Z₁ Z₂ S u v z hz L R h₁ h₂ hNeutral₁ hNeutral₂ hu hv hA hB hDipole₁ hDipole₂
  obtain ⟨V, RExit, hV, _, hExit⟩ := exists_joinedIn_lift_of_groundQuarticAngular_zero
    (ι := a × b) m ν Z₁ Z₂ S (fun i => u i.1) (fun i => v i.2) z z thirdAxis.val he h₁ h₂
    hNeutral₁ hNeutral₂ (fun i => hu i.1) (fun i => hv i.2) hDipole₁ hDipole₂
    Y hY (groundEnergy m) D C₆ margin hMargin U₀ hMarginNeg hZero hNonzero hBound₆
  have hV' : H V < 0 := hV
  let sVal := max (max r₀.val RExit) ((C₁ + 1) / (-H V))
  have hS₀ : r₀.val ≤ sVal := (le_max_left _ _).trans (le_max_left _ _)
  have hSExit : RExit ≤ sVal := (le_max_right _ _).trans (le_max_left _ _)
  let s : Ici rMin := ⟨sVal, r₀.property.trans hS₀⟩
  have hs : 1 ≤ s.val := hr₀.trans hS₀
  have hEndpointV : H V + C₁ / s.val < 0 := by
    have hScale : C₁ + 1 ≤ s.val * (-H V) :=
      (div_le_iff₀ (neg_pos.mpr hV')).mp (le_max_right _ _)
    have hError : C₁ / s.val < -H V :=
      (div_lt_iff₀ (zero_lt_one.trans_le hs)).mpr (by linarith only [hScale, mul_comm s.val (-H V)])
    linarith only [hError]
  have hRay₀ := strictRadialRay_of_endpoint_powerBound
    (fun r => groundEnergy m (Y (r, U₀))) D (margin U₀) C₆ 6 hMarginNeg hr₀ hEndpoint₀
    (fun r hr => by simpa only [hZero, mul_zero, zero_add] using hBound₆ r hr U₀)
  have hRayV := strictRadialRay_of_endpoint_powerBound
    (fun r => groundEnergy m (Y (r, V))) D (H V) C₁ 5 hV' hs hEndpointV (fun r hr => hBound₁ r hr V)
  have hRay₁ := strictRadialRay_of_endpoint_powerBound
    (fun r => groundEnergy m (Y (r, U₁))) D (Pref U₁) C₂ 5 hReference hr₁ hEndpoint₁
    (fun r hr => hBound₂ r hr U₁)
  have hRadial : JoinedIn {Z : Configuration m | groundEnergy m Z < D} (Y (r₀, U₀)) (Y (s, U₀)) := by
    have hSelf : r₀.val ≤ r₀.val := le_rfl
    have hI : IsPathConnected (Ici r₀.val) := (convex_Ici r₀.val).isPathConnected ⟨r₀.val, hSelf⟩
    have hConnected : IsPathConnected {r : Ici rMin | r₀.val ≤ r.val} :=
      hI.preimage_coe (Ici_subset_Ici.mpr r₀.property)
    exact ((hConnected.joinedIn r₀ hSelf s hS₀).map
      (hY.comp (continuous_id.prodMk continuous_const))).mono
      (fun _ ⟨r, hr, hEq⟩ => hEq ▸ hRay₀ r hr)
  have hReturn := joinedIn_groundQuadrupole_productReference_at_fixed_endpoints
    m ν Z₁ Z₂ S u v z hz L R h₁ h₂ hNeutral₁ hNeutral₂ hu hv hA hB hDipole₁ hDipole₂
    Q P hQS hQT hPS hPT hQ hP Y hY D C₁ C₂ s r₁ V U₁ hV' hReference hBound₁ hBound₂ hRayV hRay₁
  exact hRadial.trans ((hExit s hSExit).trans hReturn)

end Isomerization
