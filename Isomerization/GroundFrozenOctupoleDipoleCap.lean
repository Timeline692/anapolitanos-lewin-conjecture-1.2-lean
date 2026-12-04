import Isomerization.GroundLeftDipoleCapCompression
import Isomerization.GroundLeftHigherMomentCapCompression
import Isomerization.GroundCompressedLowerMomentCancellation
import Isomerization.GroundLeftBasisCoulombCompression
import Isomerization.GroundIsometricBasisCombination
import Isomerization.GroundCubicRestrictedPositiveTest
import Isomerization.GroundNeutralRayleighLeadingSign
import Isomerization.TensorKernelCoordinateCompression

open Metric Set
open scoped BigOperators ComplexOrder Matrix Kronecker

noncomputable section
namespace Isomerization

open private quadrupoleCoordinateTest from Isomerization.GroundQuadrupoleMomentSeparation in
open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 30000000 in
/-- A frozen neutral entrance for maximal orders three and one supplies a
negative quadratic, cubic, or quartic trial. The latter two trials retain the
corresponding lower moment cancellations on their compressed ground families. -/
theorem exists_negative_groundTrial_on_frozen_cap_of_maximal_orders_three_one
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
      (∀ e ∈ complexNullCone, ∀ d < 3, μ.axialMoment m ν false Z₁ u e d = 0) →
      ∃ e ∈ complexNullCone, μ.axialMoment m ν false Z₁ u e 3 ≠ 0)
    (ρ : GroundCoefficientMixture a)
    (hρ : ∀ e ∈ complexNullCone, ∀ d < 3, ρ.axialMoment m ν false Z₁ u e d = 0)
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
          (fun i => v i.2) w w e.val 3).re < 0) ∨
    (∃ (k : ℕ) (W : Matrix a (Fin k) ℂ), Wᴴ * W = 1 ∧ (∀ i, Dipole i * W = 0) ∧
      (∀ l, Wᴴ * compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν false Z₁) u l * W = 0) ∧
      let uK (i : Fin k) := ∑ j, W j i • u j
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (uK i)) ∧
      ∃ e ∈ V, ∃ w : Fin k × b → ℂ,
        (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S (fun i : Fin k × b => uK i.1)
          (fun i => v i.2) w w e.val 4).re < 0) := by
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
  · exact Or.inr (Or.inl ⟨k, W, hW, hDipole, huK, hNeg⟩)
  let Q := bodyFrameChargeQuadrupole m ν false Z₁ (k := S.card)
  let Quad := compressedFragmentQuadrupoleCoordinates Q uK
  obtain ⟨s, N, t, hN, hQuad, hLiftN⟩ := exists_leftKronecker_mulVec_eq_of_common_kernel
    Quad w (fun l j => hQKernel j l.1 l.2)
  let K := W * N
  have hK : Kᴴ * K = 1 := by
    rw [show Kᴴ * K = Nᴴ * (Wᴴ * W) * N by simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc],
      hW, Matrix.mul_one, hN]
  have hDipoleK (l : Fin 3) : Dipole l * K = 0 := by
    rw [show K = W * N from rfl, ← Matrix.mul_assoc, hDipole, Matrix.zero_mul]
  have hQuadK (l : Fin 3 × Fin 3) : Kᴴ * compressedFragmentQuadrupoleCoordinates Q u l * K = 0 := by
    have hComp : Quad l = Wᴴ * compressedFragmentQuadrupoleCoordinates Q u l * W :=
      compressedFragmentQuadrupoleTest_basisCombination m ν false Z₁ u uK W hFamily h₁ hN₁.le hu
        (quadrupoleCoordinateTest l)
    rw [show Kᴴ * compressedFragmentQuadrupoleCoordinates Q u l * K =
          Nᴴ * (Wᴴ * compressedFragmentQuadrupoleCoordinates Q u l * W) * N by
          simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc],
      ← hComp, Matrix.mul_assoc, hQuad, Matrix.mul_zero]
  have hLiftK : (K ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ t = (fun i => z i) := by
    rw [show K ⊗ₖ (1 : Matrix b b ℂ) = (W ⊗ₖ (1 : Matrix b b ℂ)) * (N ⊗ₖ (1 : Matrix b b ℂ)) by
          simpa only [Matrix.one_mul] using Matrix.mul_kronecker_mul W N (1 : Matrix b b ℂ) 1,
      ← Matrix.mulVec_mulVec, hLiftN, hLift]
  let uK' (i : Fin s) := ∑ j, K j i • u j
  have hFamilyK (i : Fin s) : uK' i = ∑ j, K j i • u j := rfl
  have huK' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (uK' i) :=
    (orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
      (nuclearFragment m ν false) Z₁ u K hK hu hOrth).2
  have hLowK (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) (j : ℕ) (hj : j < 3) :
      bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e j uK' = 0 :=
    bodyFrameComplexAxialGroundMatrix_below_three_eq_zero_of_lower_compressions m ν false Z₁ u uK' K
      h₁ hN₁ hu huK' hFamilyK hDipoleK hQuadK 1 e he j hj
  let UL (i : Fin s × b) := uK' i.1
  let JL (i : Fin s × b) := v i.2
  have hTransferK (e : UnitSpatialSphere) (j : Fin 6) :
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S UL JL t t e.val j).re =
        (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U J (fun i => z i) (fun i => z i) e.val j).re := by
    have h := bodyFrameMultipoleMatrixCoefficient_real_eq_of_left_basisCombination m ν Z₁ Z₂
      S 1 1 u uK' v K hFamilyK h₁ h₂ hN₁.le hN₂.le hu huK' hv t j e.val
      (mem_sphere_zero_iff_norm.mp e.property)
    simpa only [rotateConfiguration_one, rotateClosedForm_one, hLiftK] using h
  have hZeroK (e : UnitSpatialSphere) (j : Fin 6) (hj : j.val ≤ 3) :
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U J
        (fun i => z i) (fun i => z i) e.val j).re = 0 := by
    rw [← hTransferK]
    have h := bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_left_axial_matrices
      m ν Z₁ Z₂ S 1 1 uK' v h₁ h₂ hN₁.le hN₂ huK' hv j t e.val
      (mem_sphere_zero_iff_norm.mp e.property) (fun e he l hl => hLowK e he l (hl.trans_le hj))
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using h
  have hFourth (e : UnitSpatialSphere) (he : e ∈ V) :
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S UL JL t t e.val 4).re ≤ 0 := by
    rw [hTransferK]
    have h := hSign e he 2 (fun j hj => by
      have hlt : j.val < 2 := hj
      have hne : j ≠ 3 := ne_of_lt (hj.trans (by decide : (2 : Fin 4) < 3))
      simpa only [neutralRayleighCoefficient, if_neg hne, sub_zero] using
        hZeroK e j.succ.succ (by change j.val + 1 + 1 ≤ 3; omega))
    simpa only [neutralRayleighCoefficient, show (2 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using h
  rcases negative_groundQuartic_trial_or_left_octupole_slices_zero_on_cap m ν Z₁ Z₂ S uK' v
    h₁ h₂ hN₁.le hN₂ huK' hv d hD hV hVne t hLowK hFourth with hNeg | hCubicKernel
  · exact Or.inr (Or.inr ⟨s, K, hK, hDipoleK, hQuadK, huK', hNeg⟩)
  obtain ⟨c, hPos, _⟩ := exists_common_cubic_test_of_maximal_axial_order_three
    m ν false Z₁ u uK' K h₁ hN₁ hu huK' hK hFamilyK hDipoleK hQuadK hMax ρ hρ
  have hSlices (j : b) : (fun i => t (i, j)) = 0 := by
    by_contra hNe
    have h := hPos.re_dotProduct_pos hNe
    have hKill : (∑ l : Fin 3 × Fin 3 × Fin 3, c l •
        bodyFrameSTFCubicGroundMatrix m ν false Z₁ 1 uK' l.1 l.2.1 l.2.2) *ᵥ (fun i => t (i, j)) = 0 := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, hCubicKernel, smul_zero, Finset.sum_const_zero]
    change 0 < (star (fun i => t (i, j)) ⬝ᵥ
      (∑ l : Fin 3 × Fin 3 × Fin 3, c l •
        bodyFrameSTFCubicGroundMatrix m ν false Z₁ 1 uK' l.1 l.2.1 l.2.2) *ᵥ (fun i => t (i, j))).re at h
    rw [hKill, dotProduct_zero, Complex.zero_re] at h
    exact (lt_irrefl _) h
  have ht : t = 0 := funext fun ij => congrFun (hSlices ij.2) ij.1
  rw [ht, Matrix.mulVec_zero] at hLiftK
  have hZ : z = 0 := PiLp.ext fun i => (congrFun hLiftK i).symm
  rw [hZ, norm_zero] at hz
  exact (zero_ne_one hz).elim

end Isomerization
