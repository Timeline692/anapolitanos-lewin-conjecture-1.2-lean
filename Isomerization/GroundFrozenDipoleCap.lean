import Isomerization.CapTwoDefinitePencils
import Isomerization.GroundCapAxialMoments
import Isomerization.GroundComplexCoulombDirectionMatrix
import Isomerization.GroundDipoleQuadraticNullFactor
import Isomerization.GroundNeutralRayleighLeadingSign
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity

open Metric MvPolynomial Set
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Kronecker

noncomputable section
namespace Isomerization

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 12500000 in
/-- If both fragments have a positive definite dipole test, every frozen
physical cap with a sixth-order margin contains a direction admitting a
normalized vector with a strictly negative physical dipole–dipole term. -/
theorem exists_negative_groundDipole_trial_on_frozen_cap
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i))
    (d₁ d₂ : UnitSpatialSphere)
    (hD₁ : (bodyFrameDipoleGroundPencil m ν false Z₁ 1 u (fun i => (d₁.val i : ℂ))).PosDef)
    (hD₂ : (bodyFrameDipoleGroundPencil m ν true Z₂ 1 v (fun i => (d₂.val i : ℂ))).PosDef)
    {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty)
    (z : EuclideanSpace ℂ (a × b)) (hz : ‖z‖ = 1)
    (dispersion : UnitSpatialSphere → ℂ) (C T δ : ℝ) (hδ : 0 < δ) :
    let U (i : a × b) := u i.1
    let W (i : a × b) := v i.2
    (∀ r > T, ∀ e ∈ V,
      assignmentNeutralRayleighValue m ν Z₁ Z₂ S U W e.val r (fun _ => dispersion e) z +
        C * r⁻¹ ^ 7 ≤ -(δ / r ^ (6 : ℕ))) →
    ∃ e ∈ V, ∃ w : EuclideanSpace ℂ (a × b), ‖w‖ = 1 ∧
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U W (fun i => w i) (fun i => w i) e.val 2).re < 0 := by
  classical
  intro U W hCap
  let A := bodyFrameDipoleGroundPencil m ν false Z₁ 1 u
  let B := bodyFrameDipoleGroundPencil m ν true Z₂ 1 v
  let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 U W 2
  let P (e : UnitSpatialSphere) := K.map (eval fun i => (e.val i : ℂ))
  have hU (i : a × b) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (U i) :=
    hu i.1
  have hW (i : a × b) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (W i) :=
    hv i.2
  have hCone (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) : K.map (eval e) = (-3 : ℂ) • (A e ⊗ₖ B e) := by
    refine Matrix.ext fun i j => ?_
    have hStar : star (Pi.single i 1 : a × b → ℂ) = (Pi.single i 1 : a × b → ℂ) := by
      funext p
      simp [Pi.single_apply, Pi.star_apply, apply_ite (starRingEnd ℂ)]
    have hRaw := bodyFrameComplexCoulombCoefficient_two_of_ground_eq_kroneckerDipoles
      m ν Z₁ Z₂ S 1 1 u v (Pi.single i 1) (Pi.single j 1) e he h₁ h₂ hN₁ hN₂ hu hv
    dsimp only at hRaw
    rw [bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν false Z₁ 1 h₁ hN₁.le u hu,
      bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν true Z₂ 1 h₂ hN₂.le v hv,
      hStar, Matrix.mulVec_single_one, single_one_dotProduct] at hRaw
    exact (eval_bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S 1 1 U W
      h₁ h₂ hN₁.le hN₂.le hU hW _ _ 2 e).trans hRaw
  have hEq (e : UnitSpatialSphere) (w : a × b → ℂ) :
      star w ⬝ᵥ P e *ᵥ w = bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U W w w e.val 2 := by
    change star w ⬝ᵥ (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 U W 2).map
      (eval fun i => (e.val i : ℂ)) *ᵥ w = _
    rw [bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S 1 1 U W
      h₁ h₂ hN₁.le hN₂.le hU hW]
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using
      bodyFrameComplexCoulombCoefficient_of_unit m ν Z₁ Z₂ S 1 1 U W w w
        e.val (mem_sphere_zero_iff_norm.mp e.property) 2
  have hFrozen (e : UnitSpatialSphere) (he : e ∈ V) :
      (star (fun i => z i) ⬝ᵥ P e *ᵥ (fun i => z i)).re ≤ 0 := by
    rw [hEq]
    have hTrial (r : ℝ) (hr : r > max T 1) := (hCap r ((le_max_left _ _).trans_lt hr) e he).trans
      (neg_nonpos.mpr (div_nonneg hδ.le (pow_nonneg (zero_le_one.trans ((le_max_right _ _).trans hr.le)) _)))
    have h := neutralRayleighCoefficient_nonpositive_of_exterior_trial
      m ν Z₁ Z₂ S U W e.val z (dispersion e) C (max T 1) 0
      (fun j hj => (Fin.not_lt_zero j hj).elim) hTrial
    simpa only [neutralRayleighCoefficient, show (0 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using h
  have hz₀ : (fun i => z i) ≠ 0 := by
    intro h
    have hZ : z = 0 := PiLp.ext fun i => congrFun h i
    rw [hZ, norm_zero] at hz
    exact zero_ne_one hz
  obtain ⟨e, he, w, hw⟩ := exists_negative_cap_expectation_of_two_definite_pencils K 2
    (bodyFrameGroundComplexCoulombMatrix_isHomogeneous m ν Z₁ Z₂ S 1 1 U W 2)
    A B (bodyFrameDipoleGroundPencil_isHermitian_real m ν false Z₁ 1 u)
    (bodyFrameDipoleGroundPencil_isHermitian_real m ν true Z₂ 1 v) d₁.val d₂.val hD₁ hD₂ (-3)
    (by norm_num) hCone hV hVne (fun i => z i) hz₀
    (fun e _ => bodyFrameGroundComplexCoulombMatrix_isHermitian_of_unit m ν Z₁ Z₂ S 1 1 U W
      h₁ h₂ hN₁.le hN₂.le hU hW 2 e.val (mem_sphere_zero_iff_norm.mp e.property))
    hFrozen
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  let f : EuclideanSpace ℂ (a × b) := WithLp.toLp 2 w
  have hf : 0 < ‖f‖ := norm_pos_iff.mpr (fun h => hw₀ (congrArg (WithLp.ofLp) h))
  let t : ℝ := ‖f‖⁻¹
  let normalized := (t : ℂ) • f
  have ht : 0 < t := inv_pos.mpr hf
  have hn : ‖normalized‖ = 1 := by
    change ‖(t : ℂ) • f‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ hf.ne'
  refine ⟨e, he, normalized, hn, ?_⟩
  rw [← hEq e (fun i => normalized i)]
  change (star ((t : ℂ) • w) ⬝ᵥ P e *ᵥ ((t : ℂ) • w)).re < 0
  rw [Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_neg_of_pos_of_neg ht (mul_neg_of_pos_of_neg ht hw)

end Isomerization
