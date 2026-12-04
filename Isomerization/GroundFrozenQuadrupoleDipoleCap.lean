import Isomerization.GroundLeftDipoleCapCompression
import Isomerization.GroundLeftHigherMomentCapCompression
import Isomerization.GroundCompressedLowerMomentCancellation
import Isomerization.GroundLeftBasisCoulombCompression
import Isomerization.GroundIsometricBasisCombination
import Isomerization.GroundMaximalMomentPositiveTests
import Isomerization.GroundNeutralRayleighLeadingSign
import Isomerization.GroundQuadrupoleTestKernel
import Isomerization.TensorKernelCoordinateCompression

open Metric Set
open scoped BigOperators ComplexOrder Matrix Kronecker

noncomputable section
namespace Isomerization

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
/-- A frozen neutral entrance for maximal orders two and one supplies a
negative dipole trial or a negative cubic trial in the left dipole kernel. -/
theorem exists_negative_groundTrial_on_frozen_cap_of_maximal_orders_two_one
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i))
    (hOrth : Orthonormal ℂ (fun i => formEmbedding S.card (u i)))
    (hMax : ∀ μ : GroundCoefficientMixture a,
      (∀ e ∈ complexNullCone, ∀ d < 2, μ.axialMoment m ν false Z₁ u e d = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν false Z₁ u e 2 ≠ 0)
    (ρ : GroundCoefficientMixture a) (hρ : ∀ e ∈ complexNullCone, ρ.axialMoment m ν false Z₁ u e 1 = 0)
    (d : Fin 3 → ℝ)
    (hD : (bodyFrameDipoleGroundPencil m ν true Z₂ 1 v (fun i => (d i : ℂ))).PosDef)
    {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty)
    (z : EuclideanSpace ℂ (a × b)) (hz : ‖z‖ = 1)
    (dispersion : UnitSpatialSphere → ℂ) (C T : ℝ) :
    let U (i : a × b) := u i.1
    let J (i : a × b) := v i.2
    let Dipole := bodyFrameDipoleCartesianGroundMatrix m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u
    (∀ r > T, ∀ e ∈ V, assignmentNeutralRayleighValue m ν Z₁ Z₂ S U J e.val r
      (fun _ => dispersion e) z + C * r⁻¹ ^ 7 ≤ 0) →
    (∃ e ∈ V, ∃ w : a × b → ℂ,
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U J w w e.val 2).re < 0) ∨
    (∃ (k : ℕ) (W : Matrix a (Fin k) ℂ), Wᴴ * W = 1 ∧ (∀ i, Dipole i * W = 0) ∧
      let uK (i : Fin k) := ∑ j, W j i • u j
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (uK i)) ∧
      ∃ e ∈ V, ∃ w : Fin k × b → ℂ,
        (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S (fun i : Fin k × b => uK i.1)
          (fun i => v i.2) w w e.val 3).re < 0) := by
  classical
  intro U J Dipole hCap
  have hSign (e : UnitSpatialSphere) (he : e ∈ V) (k : Fin 4)
      (hLow : ∀ j < k, neutralRayleighCoefficient m ν Z₁ Z₂ S U J e.val z (dispersion e) j = 0) :=
    neutralRayleighCoefficient_nonpositive_of_exterior_trial
      m ν Z₁ Z₂ S U J e.val z (dispersion e) C T k hLow (fun r hr => hCap r hr e he)
  have hSecond (e : UnitSpatialSphere) (he : e ∈ V) :
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U J
        (fun i => z i) (fun i => z i) e.val 2).re ≤ 0 := by
    have h := hSign e he 0 (fun j hj => (Fin.not_lt_zero j hj).elim)
    simpa only [neutralRayleighCoefficient, show (0 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using h
  rcases negative_groundDipole_trial_or_left_cartesian_slices_zero_on_cap
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv d hD hV hVne (fun i => z i) hSecond with hNeg | hKernel
  · exact Or.inl hNeg
  obtain ⟨k, W, w, hW, hDipole, hLift⟩ := exists_leftKronecker_mulVec_eq_of_common_kernel
    Dipole (fun i => z i) (fun i j => hKernel j i)
  let uK (i : Fin k) := ∑ j, W j i • u j
  have hFamily (i : Fin k) : uK i = ∑ j, W j i • u j := rfl
  have huK : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (uK i) :=
    (orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
      (nuclearFragment m ν false) Z₁ u W hW hu hOrth).2
  have hLow (e : Fin 3 → ℂ) (_ : e ∈ complexNullCone) (j : ℕ) (hj : j < 2) :
      bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e j uK = 0 :=
    bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_dipoleKernel m ν false Z₁ u uK W
      h₁ hN₁ hu huK hFamily hDipole 1 e j hj
  let UK (i : Fin k × b) := uK i.1
  let JK (i : Fin k × b) := v i.2
  have hTransfer (e : UnitSpatialSphere) (j : Fin 6) :
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S UK JK w w e.val j).re =
        (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U J (fun i => z i) (fun i => z i) e.val j).re := by
    have h := bodyFrameMultipoleMatrixCoefficient_real_eq_of_left_basisCombination m ν Z₁ Z₂
      S 1 1 u uK v W hFamily h₁ h₂ hN₁.le hN₂.le hu huK hv w j e.val
      (mem_sphere_zero_iff_norm.mp e.property)
    simpa only [rotateConfiguration_one, rotateClosedForm_one, hLift] using h
  have hZero (e : UnitSpatialSphere) :
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U J (fun i => z i) (fun i => z i) e.val 2).re = 0 := by
    rw [← hTransfer]
    have h := bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_left_axial_matrices
      m ν Z₁ Z₂ S 1 1 uK v h₁ h₂ hN₁.le hN₂ huK hv 2 w e.val
      (mem_sphere_zero_iff_norm.mp e.property) hLow
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using h
  have hThird (e : UnitSpatialSphere) (he : e ∈ V) :
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S UK JK w w e.val 3).re ≤ 0 := by
    rw [hTransfer]
    have h := hSign e he 1 (fun j hj => by
      obtain rfl : j = 0 := Fin.ext (by omega)
      simpa only [neutralRayleighCoefficient, show (0 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using hZero e)
    simpa only [neutralRayleighCoefficient, show (1 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using h
  rcases negative_groundCubic_trial_or_left_quadrupole_slices_zero_on_cap m ν Z₁ Z₂ S uK v
    h₁ h₂ hN₁.le hN₂ huK hv d hD hV hVne w hLow hThird with hNeg | hQKernel
  · exact Or.inr ⟨k, W, hW, hDipole, huK, hNeg⟩
  obtain ⟨L, hQ, _⟩ := exists_common_quadrupole_test_of_maximal_axial_order_two m ν false Z₁
    u h₁ hN₁ hu uK W hW hFamily hDipole hMax ρ hρ
  have hSlices (j : b) : (fun i => w (i, j)) = 0 :=
    eq_zero_of_compressedQuadrupoleTest_posDef_of_coordinate_kernel m ν false Z₁
      uK h₁ hN₁.le huK L (fun i => w (i, j)) hQ (fun l => hQKernel j l.1 l.2)
  have hw : w = 0 := funext fun ij => congrFun (hSlices ij.2) ij.1
  rw [hw, Matrix.mulVec_zero] at hLift
  have hZ : z = 0 := PiLp.ext fun i => (congrFun hLift i).symm
  rw [hZ, norm_zero] at hz
  exact (zero_ne_one hz).elim

end Isomerization
