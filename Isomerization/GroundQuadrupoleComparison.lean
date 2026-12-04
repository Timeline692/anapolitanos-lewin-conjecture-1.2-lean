import Isomerization.GroundQuadrupoleSeparatedTest
import Isomerization.JointQuadrupoleComparison

open Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise ComplexOrder

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxHeartbeats 3600000 in
/-- A common positive separated test transfers the negative component of the actual
rotated quartic coefficient to a negative orientation of a product reference. The
reference tensors can be mixed-state means on the original ground spaces. -/
theorem groundRotatedQuartic_exists_productReferenceNegative
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card)
    (v : b → sobolevGraphClosure (n - S.card))
    (z : a × b → ℂ) (hz : z ≠ 0)
    (L R : M →ₗ[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hA : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hB : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R v).PosDef)
    (hDipoleZ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false Z₁)
      (fun i : a × b => u i.1) z z)
    (hDipole₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true Z₂)
      (fun i : a × b => v i.2) 1 1)
    (Q P : M) (hQS : Qᵀ = Q) (hQT : Q.trace = 0) (hPS : Pᵀ = P) (hPT : P.trace = 0)
    (hQ : 0 < L Q) (hP : 0 < R P) (U₀ : Frames) :
    let H (U : Frames) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i.1))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i.2)) z z thirdAxis.val 4).re
    H U₀ < 0 → ∃ U, JoinedIn {V | H V < 0} U₀ U ∧
      coulombQuadrupoleBilinear thirdAxis.val (rotateQuadrupole U.1 Q) (rotateQuadrupole U.2 P) < 0 := by
  intro H hInitial
  let A := bodyFrameJointQuadrupoleLeft m ν Z₁ S (fun i : a × b => u i.1) z z
  let B := bodyFrameJointQuadrupoleRight m ν Z₂ S (fun i : a × b => v i.2)
  let F := coulombQuadrupoleBilinear thirdAxis.val
  have he : ‖thirdAxis.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property
  obtain ⟨hAS, hAT, hBS, hBT, hJoint⟩ :=
    bodyFrameQuadrupoleExpectation_eq_joint_moments_of_ground (ι := a × b) m ν Z₁ Z₂ S
      (fun i => u i.1) (fun i => v i.2) z z thirdAxis.val he h₁ h₂ hNeutral₁.le hNeutral₂.le
      (fun i => hu i.1) (fun i => hv i.2)
  have hTest : 0 < ∑ l, L (A l) * R (B l) :=
    bodyFrameJointQuadrupole_separatedTest_pos_of_compressed m ν Z₁ Z₂ S u v z hz L R
      h₁ h₂ hNeutral₁.le hNeutral₂.le hu hv hA hB
  have hFull :=
    bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_expectation_of_ground (ι := a × b)
      m ν Z₁ Z₂ S (fun i => u i.1) (fun i => v i.2) z z thirdAxis.val he h₁ h₂
      hNeutral₁ hNeutral₂ (fun i => hu i.1) (fun i => hv i.2) hDipoleZ hDipole₂
  have hH : H = jointQuadrupoleAngular F A B :=
    funext fun U => (hFull U).trans (hJoint U)
  rw [hH] at hInitial ⊢
  have hRef : 0 < ∑ _ : Unit, L Q * R P := by simpa using mul_pos hQ hP
  obtain ⟨U, hU, hNegRef⟩ := exists_bothNegative_on_component_of_common_positiveTests
    A B (fun _ : Unit => Q) (fun _ : Unit => P)
    hAS hAT hBS hBT (fun _ => hQS) (fun _ => hQT) (fun _ => hPS) (fun _ => hPT)
    L R hTest hRef U₀ hInitial
  exact ⟨U, hU, by simpa only [jointQuadrupoleAngular, Fintype.sum_unique] using hNegRef⟩

end Isomerization
