import Isomerization.GroundQuadrupoleEnergyReturn
import Isomerization.GroundMixedQuadrupoleProductConnectivity

open MeasureTheory Set
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6500000 in
/-- The separated-test quadrupole splice at the third axis holds for the
literal mixed reference coefficient, with independently chosen entrance
and reference families on the same neutral fragments. -/
theorem joinedIn_groundMixedQuadrupoleReference_of_positive_tests
    {n : ℕ} {a b i j c d : Type*} [Fintype a] [Fintype b] [Fintype i] [Fintype j] [Fintype c] [Fintype d]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (ψ : a × b → ℂ) (hψ : ψ ≠ 0) (L R : M →ₗ[ℝ] ℝ)
    (f : i → sobolevGraphClosure S.card) (g : j → sobolevGraphClosure (n - S.card))
    (z : c → i → ℂ) (w : d → j → ℂ) (α : c → ℝ) (β : d → ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u l))
    (hv : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v l))
    (hf : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (f l))
    (hg : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (g l))
    (hA : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hB : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R v).PosDef)
    (hDipole₁ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false Z₁)
      (fun l : a × b => u l.1) ψ ψ)
    (hDipole₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true Z₂)
      (fun l : a × b => v l.2) 1 1)
    (hMeanDipole₁ : (∫ x, (∑ l, α l * fragmentCoefficientDensity f (z l) x) •
      bodyFrameChargeDipole m ν false Z₁ x) = 0)
    (hMeanDipole₂ : (∫ x, (∑ l, β l * fragmentCoefficientDensity g (w l) x) •
      bodyFrameChargeDipole m ν true Z₂ x) = 0)
    (hMean₁ : 0 < L (∫ x, (∑ l, α l * fragmentCoefficientDensity f (z l) x) •
      bodyFrameChargeQuadrupole m ν false Z₁ x))
    (hMean₂ : 0 < R (∫ x, (∑ l, β l * fragmentCoefficientDensity g (w l) x) •
      bodyFrameChargeQuadrupole m ν true Z₂ x))
    {rMin : ℝ} (Y : Ici rMin × Frames → Configuration m) (hY : Continuous Y)
    (D C₁ C₂ : ℝ) (r₀ r₁ : Ici rMin) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val) (U₀ U₁ : Frames) :
    let H (U : Frames) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry Z₁)
      (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry Z₂) S
      (fun l : a × b => rotateClosedForm S.card U.1.toIsometry (u l.1))
      (fun l : a × b => rotateClosedForm (n - S.card) U.2.toIsometry (v l.2))
      ψ ψ thirdAxis.val 4).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S f g z w α β 4 thirdAxis
    H U₀ < 0 → P U₁ < 0 → H U₀ + C₁ / r₀.val < 0 → P U₁ + C₂ / r₁.val < 0 →
    (∀ r : Ici rMin, 1 ≤ r.val → ∀ U, r.val ^ 5 * (groundEnergy m (Y (r, U)) - D) ≤ H U + C₁ / r.val) →
    (∀ r : Ici rMin, 1 ≤ r.val → ∀ U, r.val ^ 5 * (groundEnergy m (Y (r, U)) - D) ≤ P U + C₂ / r.val) →
    JoinedIn {W | groundEnergy m W < D} (Y (r₀, U₀)) (Y (r₁, U₁)) := by
  intro H P hEntrance hRef hEnd₀ hEnd₁ hBound₁ hBound₂
  let A := ∫ x, (∑ l, α l * fragmentCoefficientDensity f (z l) x) • bodyFrameChargeQuadrupole m ν false Z₁ x
  let B := ∫ x, (∑ l, β l * fragmentCoefficientDensity g (w l) x) • bodyFrameChargeQuadrupole m ν true Z₂ x
  have hA' := mixedBodyFrameChargeQuadrupole_transpose_trace m ν false Z₁ h₁ hN₁.le f hf z α
  have hB' := mixedBodyFrameChargeQuadrupole_transpose_trace m ν true Z₂ h₂ hN₂.le g hg w β
  have hPhysical (U : Frames) :
      P U = coulombQuadrupoleBilinear thirdAxis.val (rotateQuadrupole U.1 A) (rotateQuadrupole U.2 B) :=
    mixedProductBodyFrameCoefficient_four_eq_quadrupolePair m ν Z₁ Z₂ S f g z w α β thirdAxis
      h₁ h₂ hN₁ hN₂ hf hg hMeanDipole₁ hMeanDipole₂ U
  have hRay₀ := strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (Y (r, U₀)))
    D (H U₀) C₁ 5 hEntrance hr₀ hEnd₀ (fun r hr => hBound₁ r hr U₀)
  have hRay₁ := strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (Y (r, U₁)))
    D (P U₁) C₂ 5 hRef hr₁ hEnd₁ (fun r hr => hBound₂ r hr U₁)
  refine joinedIn_groundQuadrupole_productReference_at_fixed_endpoints m ν Z₁ Z₂ S u v ψ hψ L R
    h₁ h₂ hN₁ hN₂ hu hv hA hB hDipole₁ hDipole₂ A B hA'.1 hA'.2 hB'.1 hB'.2 hMean₁ hMean₂
    Y hY D C₁ C₂ r₀ r₁ U₀ U₁ hEntrance ?_ hBound₁ ?_ hRay₀ hRay₁
  · simpa only [← hPhysical U₁] using hRef
  · intro r hr U
    simpa only [← hPhysical U] using hBound₂ r hr U

end Isomerization
