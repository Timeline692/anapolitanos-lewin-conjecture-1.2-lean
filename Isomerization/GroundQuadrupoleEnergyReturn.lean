import Isomerization.GroundQuadrupoleComparison
import Isomerization.AngularSublevelLift
import Isomerization.ProductQuadrupoleConnectivity

open Set
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxHeartbeats 3600000 in
/-- Return to a prescribed product-quadrupole endpoint in the true Coulomb sublevel.
The two bounds use the same physical energy at their common orientation. -/
theorem joinedIn_groundQuadrupole_productReference_at_fixed_endpoints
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
    (D C₁ C₂ : ℝ) (r₀ r₁ : Ici rMin) (U₀ U₁ : Frames) :
    let H (U : Frames) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i.1))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i.2)) z z thirdAxis.val 4).re
    let Pref (U : Frames) :=
      coulombQuadrupoleBilinear thirdAxis.val (rotateQuadrupole U.1 Q) (rotateQuadrupole U.2 P)
    H U₀ < 0 → Pref U₁ < 0 →
      (∀ r : Ici rMin, 1 ≤ r.val → ∀ U,
        r.val ^ (5 : ℕ) * (groundEnergy m (Y (r, U)) - D) ≤ H U + C₁ / r.val) →
      (∀ r : Ici rMin, 1 ≤ r.val → ∀ U,
        r.val ^ (5 : ℕ) * (groundEnergy m (Y (r, U)) - D) ≤ Pref U + C₂ / r.val) →
      (∀ r : Ici rMin, r₀.val ≤ r.val → groundEnergy m (Y (r, U₀)) < D) →
      (∀ r : Ici rMin, r₁.val ≤ r.val → groundEnergy m (Y (r, U₁)) < D) →
      JoinedIn {Z : Configuration m | groundEnergy m Z < D} (Y (r₀, U₀)) (Y (r₁, U₁)) := by
  intro H Pref hInitial hReference hBound₁ hBound₂ hRay₀ hRay₁
  let F := coulombQuadrupoleBilinear thirdAxis.val
  have hQn : Q ≠ 0 := fun h => by simp [h] at hQ
  have hPn : P ≠ 0 := fun h => by simp [h] at hP
  have hReferenceConnected : IsPathConnected {U | Pref U < 0} := by
    simpa only [Pref, jointQuadrupoleAngular, Fintype.sum_unique] using
      isPathConnected_productQuadrupole_negative thirdAxis Q P hQS hQT hQn hPS hPT hPn
  obtain ⟨W, hLeft, hPrefW⟩ := groundRotatedQuartic_exists_productReferenceNegative
    m ν Z₁ Z₂ S u v z hz L R h₁ h₂ hNeutral₁ hNeutral₂ hu hv hA hB hDipole₁ hDipole₂
    Q P hQS hQT hPS hPT hQ hP U₀ hInitial
  have hRight : JoinedIn {U | Pref U < 0} W U₁ :=
    hReferenceConnected.joinedIn W hPrefW U₁ hReference
  have he : ‖thirdAxis.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property
  obtain ⟨A, B, hAS, hAT, hBS, hBT, hAngular⟩ :=
    bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_joint_of_ground (ι := a × b)
      m ν Z₁ Z₂ S (fun i => u i.1) (fun i => v i.2) z z thirdAxis.val he h₁ h₂
      hNeutral₁ hNeutral₂ (fun i => hu i.1) (fun i => hv i.2) hDipole₁ hDipole₂
  have hH : Continuous H := by
    have hEq : H = jointQuadrupoleAngular F A B := funext hAngular
    rw [hEq]
    exact (jointQuadrupoleAngular_flowEigenfunction F A B hAS hAT hBS hBT).continuous_f
  have hPref : Continuous Pref := by
    have hEq : Pref = jointQuadrupoleAngular F (fun _ : Unit => Q) (fun _ : Unit => P) := by
      funext U
      simp only [Pref, F, jointQuadrupoleAngular, Fintype.sum_unique]
    rw [hEq]
    exact (jointQuadrupoleAngular_flowEigenfunction F (fun _ : Unit => Q) (fun _ : Unit => P)
      (fun _ => hQS) (fun _ => hQT) (fun _ => hPS) (fun _ => hPT)).continuous_f
  exact joinedIn_lift_of_multipoleBounds_at_fixed_endpoints Y hY (groundEnergy m) D hH hPref
    hLeft hRight C₁ C₂ 5 5 hBound₁ hBound₂ r₀ r₁ hRay₀ hRay₁

end Isomerization
