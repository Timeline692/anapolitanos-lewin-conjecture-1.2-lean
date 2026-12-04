import Isomerization.GroundCubicCapBlockDecomposition
import Isomerization.GroundQuadraticCapMatrix
import Isomerization.CapHomogeneousContinuation

open Metric MvPolynomial Set
open scoped BigOperators Matrix Kronecker ComplexOrder InnerProductSpace

noncomputable section
namespace Isomerization

set_option warningAsError true

section

variable {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

local notation "A₁" => bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 u
local notation "B₁" => bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ 1 v
local notation "f" => (fun p : a × b => u (Prod.fst p))
local notation "g" => (fun p : a × b => v (Prod.snd p))
local notation "K[" k "]" => bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 f g k
local notation "H[" k "]" => (fun (e : UnitSpatialSphere) (w : a × b → ℂ) =>
  Complex.re (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S f g w w (Subtype.val e) k))

include h₁ h₂ hN₁ hN₂ hu hv in
/-- Nonnegative actual trial expectations on a cap give a positive
physical polynomial matrix there. A nonpositive frozen expectation
then forces annihilation on every complex direction. -/
theorem groundIdentityCap_psd_and_mulVec_eq_zero_of_actual_expectations
    (k : Fin 6) {O : Set UnitSpatialSphere} (hO : IsOpen O) (hOne : O.Nonempty)
    (z : a × b → ℂ) (hNo : ∀ e ∈ O, ∀ w, 0 ≤ H[k] e w) (hFrozen : ∀ e ∈ O, H[k] e z ≤ 0) :
    (∀ e ∈ O, (K[k].map (eval fun i => (e.val i : ℂ))).PosSemidef) ∧
    ∀ e : Fin 3 → ℂ, K[k].map (eval e) *ᵥ z = 0 := by
  have hEval (e : UnitSpatialSphere) (w : a × b → ℂ) :
      (star w ⬝ᵥ K[k].map (eval fun i => (e.val i : ℂ)) *ᵥ w).re = H[k] e w :=
    congrArg Complex.re (bodyFrameGroundComplexCoulombMatrix_identity_expectation_eq_actual
      m ν Z₁ Z₂ S f g h₁ h₂ hN₁.le hN₂.le (fun i => hu i.1) (fun i => hv i.2) k w w e)
  have hPos (e : UnitSpatialSphere) (he : e ∈ O) :
      (K[k].map (eval fun i => (e.val i : ℂ))).PosSemidef := by
    have hHerm : (K[k].map (eval fun i => (e.val i : ℂ))).IsHermitian :=
      bodyFrameGroundComplexCoulombMatrix_isHermitian_of_unit m ν Z₁ Z₂ S 1 1 f g h₁ h₂ hN₁.le hN₂.le
        (fun p => hu p.1) (fun p => hv p.2) k e.val (mem_sphere_zero_iff_norm.mp e.property)
    exact ⟨hHerm, fun w => RCLike.nonneg_iff.mpr
      ⟨(hNo e he w).trans_eq (hEval e w).symm, hHerm.im_star_dotProduct_mulVec_self w⟩⟩
  refine ⟨hPos, cap_homogeneous_mulVec_eq_zero K[k] k.val ?_ hO hOne z hPos ?_⟩
  · exact bodyFrameGroundComplexCoulombMatrix_isHomogeneous m ν Z₁ Z₂ S 1 1 f g k
  · exact fun e he => (hEval e z).trans_le (hFrozen e he)

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
include h₁ h₂ hN₁ hN₂ hu hv in
set_option maxHeartbeats 6500000 in
/-- A zero physical Coulomb operator on the cone vanishes on every
complex direction in the identity frames. -/
theorem bodyFrameGroundComplexCoulombMatrix_identity_eq_zero_of_nullCone
    (k : Fin 6) (hCone : ∀ e ∈ complexNullCone, K[k].map (eval e) = 0) :
    ∀ e : Fin 3 → ℂ, K[k].map (eval e) = 0 := by
  have hDiag (e : UnitSpatialSphere) (w : a × b → ℂ) : H[k] e w = 0 := by
    have hNull (d : Fin 3 → ℂ) (hd : d ∈ complexNullCone) :
        bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S 1 1 f g w w d k = 0 := by
      have h := bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S 1 1 f g
        h₁ h₂ hN₁.le hN₂.le (fun p => hu p.1) (fun p => hv p.2) w w k d
      rw [hCone d hd, Matrix.zero_mulVec, dotProduct_zero] at h
      exact h.symm
    have h := bodyFrameMultipoleMatrixCoefficient_real_eq_sum_of_nullCone_diagonal_expansion
      m ν Z₁ Z₂ S 1 1 f g w (fun _ : Fin 0 => w) (fun _ : Fin 0 => 0) k
      h₁ h₂ hN₁.le hN₂.le (fun p => hu p.1) (fun p => hv p.2)
      (fun d hd => by simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hNull d hd)
      e.val (mem_sphere_zero_iff_norm.mp e.property)
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, rotateConfiguration_one, rotateClosedForm_one] using h
  intro e
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.zero_mulVec]
  exact (groundIdentityCap_psd_and_mulVec_eq_zero_of_actual_expectations
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv k isOpen_univ ⟨SpatialSO3.thirdAxis, mem_univ _⟩
    (Pi.single j 1) (fun x _ w => (hDiag x w).ge) (fun x _ => (hDiag x _).le)).2 e

include h₁ h₂ hN₁ hN₂ hu hv in
/-- One identically zero dipole family makes the entire quadratic
Coulomb coefficient vanish. -/
theorem groundQuadratic_identity_eq_zero_of_one_zero_dipole
    (hZero : (∀ i, A₁ i = 0) ∨ (∀ i, B₁ i = 0)) :
    ∀ e : Fin 3 → ℂ, K[2].map (eval e) = 0 := by
  apply bodyFrameGroundComplexCoulombMatrix_identity_eq_zero_of_nullCone
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv 2
  intro e he
  rw [eval_bodyFrameGroundComplexCoulombMatrix_two_eq_kroneckerDipoles m ν Z₁ Z₂ S 1 1 u v
    h₁ h₂ hN₁ hN₂ hu hv e he]
  rcases hZero with hA | hB
  · simp only [bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, hA, smul_zero, Finset.sum_const_zero, Matrix.zero_kronecker]
  · simp only [bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, hB, smul_zero, Finset.sum_const_zero, Matrix.kronecker_zero]

include h₁ h₂ hN₁ hN₂ hu hv in
/-- With both dipole families zero, the physical quadratic and cubic
operators vanish in every complex direction. -/
theorem groundQuadratic_cubic_identity_eq_zero_of_both_zero_dipoles
    (hA : ∀ i, A₁ i = 0) (hB : ∀ i, B₁ i = 0) :
    (∀ e : Fin 3 → ℂ, K[2].map (eval e) = 0) ∧ ∀ e : Fin 3 → ℂ, K[3].map (eval e) = 0 := by
  refine ⟨groundQuadratic_identity_eq_zero_of_one_zero_dipole m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv
    (Or.inl hA), ?_⟩
  apply bodyFrameGroundComplexCoulombMatrix_identity_eq_zero_of_nullCone
    m ν Z₁ Z₂ S u v h₁ h₂ hN₁ hN₂ hu hv 3
  intro e he
  rw [eval_bodyFrameGroundComplexCoulombMatrix_three_eq_dipoleQuadrupole_blocks m ν Z₁ Z₂ S u v
    h₁ h₂ hN₁ hN₂ hu hv e he]
  simp only [hA, hB, smul_zero, Finset.sum_const_zero, Matrix.zero_kronecker, Matrix.kronecker_zero, add_zero]

end
end Isomerization
