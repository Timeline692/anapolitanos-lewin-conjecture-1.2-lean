import Isomerization.GroundLowerMomentComparison
import Isomerization.AngularSublevelLift
import Isomerization.ProductQuadrupoleConnectivity

open Set
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxHeartbeats 2800000 in
/-- A negative physical lower-order orientation can return to a prescribed
negative product-quadrupole endpoint through the strict true-energy sublevel.
The normalized lower and reference bounds can have different powers. -/
theorem joinedIn_groundLowerMoment_productReference_at_fixed_endpoints
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (hk : k = 2 ∨ k = 3)
    (Q P : M) (hQS : Qᵀ = Q) (hQT : Q.trace = 0) (hQ : Q ≠ 0)
    (hPS : Pᵀ = P) (hPT : P.trace = 0) (hP : P ≠ 0)
    {rMin : ℝ} (Y : Ici rMin × Frames → Configuration m) (hY : Continuous Y)
    (D C₁ C₂ : ℝ) (r₀ r₁ : Ici rMin) (U₀ U₁ : Frames) :
    let H (U : Frames) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' thirdAxis.val k).re
    let Pref (U : Frames) :=
      coulombQuadrupoleBilinear thirdAxis.val (rotateQuadrupole U.1 Q) (rotateQuadrupole U.2 P)
    H U₀ < 0 → Pref U₁ < 0 →
      (∀ r : Ici rMin, 1 ≤ r.val → ∀ U,
        r.val ^ (k.val + 1) * (groundEnergy m (Y (r, U)) - D) ≤ H U + C₁ / r.val) →
      (∀ r : Ici rMin, 1 ≤ r.val → ∀ U,
        r.val ^ (5 : ℕ) * (groundEnergy m (Y (r, U)) - D) ≤ Pref U + C₂ / r.val) →
      (∀ r : Ici rMin, r₀.val ≤ r.val → groundEnergy m (Y (r, U₀)) < D) →
      (∀ r : Ici rMin, r₁.val ≤ r.val → groundEnergy m (Y (r, U₁)) < D) →
      JoinedIn {Z : Configuration m | groundEnergy m Z < D} (Y (r₀, U₀)) (Y (r₁, U₁)) := by
  intro H Pref hInitial hReference hBound₁ hBound₂ hRay₀ hRay₁
  obtain ⟨W, hLeft, hPrefW⟩ := groundRotatedLowerMoment_exists_productReferenceNegative
    m ν Z₁ Z₂ S u v z z' h₁ h₂ hNeutral₁ hNeutral₂ hu hv k hk Q P hQS hQT hQ hPS hPT hP U₀ hInitial
  have hReferenceConnected : IsPathConnected {U | Pref U < 0} := by
    simpa only [Pref, jointQuadrupoleAngular, Fintype.sum_unique] using
      isPathConnected_productQuadrupole_negative thirdAxis Q P hQS hQT hQ hPS hPT hP
  have hRight : JoinedIn {U | Pref U < 0} W U₁ :=
    hReferenceConnected.joinedIn W hPrefW U₁ hReference
  have he : ‖thirdAxis.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property
  have hH : Continuous H := by
    rcases hk with rfl | rfl
    · exact (bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground
        m ν Z₁ Z₂ S u v z z' thirdAxis.val h₁ h₂ hNeutral₁ hNeutral₂ hu hv).continuous_f
    · exact (bodyFrameMultipoleMatrixCoefficient_third_flowEigenfunction_of_ground
        m ν Z₁ Z₂ S u v z z' thirdAxis.val he h₁ h₂ hNeutral₁ hNeutral₂ hu hv).continuous_f
  have hPref : Continuous Pref := by
    let F := coulombQuadrupoleBilinear thirdAxis.val
    have hEq : Pref = jointQuadrupoleAngular F (fun _ : Unit => Q) (fun _ : Unit => P) := by
      funext U
      simp only [Pref, F, jointQuadrupoleAngular, Fintype.sum_unique]
    rw [hEq]
    exact (jointQuadrupoleAngular_flowEigenfunction F (fun _ : Unit => Q) (fun _ : Unit => P)
      (fun _ => hQS) (fun _ => hQT) (fun _ => hPS) (fun _ => hPT)).continuous_f
  exact joinedIn_lift_of_multipoleBounds_at_fixed_endpoints Y hY (groundEnergy m) D hH hPref
    hLeft hRight C₁ C₂ (k.val + 1) 5 hBound₁ hBound₂ r₀ r₁ hRay₀ hRay₁

end Isomerization
