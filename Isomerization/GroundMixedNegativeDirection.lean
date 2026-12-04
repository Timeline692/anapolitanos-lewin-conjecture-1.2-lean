import Isomerization.GroundMixedCoefficientHaarNodal
import Isomerization.HomogeneousSpatialPolynomial

open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

open SpatialSO3

open private trace_integrated_finset_sum from Isomerization.GroundExteriorCoulombHarmonic in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 4500000 in
/-- In any fixed pair of fragment frames, a nonzero leading physical
permanent coefficient of two neutral mixtures is strictly negative
in some separation direction. -/
theorem mixedProductBodyFrameCoefficient_exists_negative_direction_of_reference_axial
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (z : a → i → ℂ) (w : b → j → ℂ) (α : a → ℝ) (β : b → ℝ) (k : Fin 6) (hk : 0 < k.val)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u l))
    (hv : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v l))
    (A B : SpatialSO3) {p q : ℕ} (hpq : p + q = k.val)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hL : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hR : ∃ e ∈ complexNullCone,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0) :
    ∃ e : UnitSpatialSphere, mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β k e (A, B) < 0 := by
  let P := bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S A.toIsometry B.toIsometry u v α β z w k
  have hP : P ≠ 0 := bodyFrameMixedGroundCoulombPolynomial_ne_zero_of_reference_axial
    m ν Z₁ Z₂ S u v z w α β k h₁ h₂ hNe₁ hNe₂ hu hv A.toIsometry B.toIsometry hpq hLeft hRight hL hR
  have hHom : P.IsHomogeneous k.val :=
    bodyFrameMixedGroundCoulombPolynomial_isHomogeneous m ν Z₁ Z₂ S A.toIsometry B.toIsometry u v α β z w k
  let G (ab : a × b) := bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A.toIsometry B.toIsometry
    (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
    (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) k
  have hG (ab) : ContDiff ℝ 2 (G ab) := contDiff_bodyFrameGroundCoulombDirection ..
  have hTrace (ab) (x : Spatial) : (spatialHessianMatrix (G ab) x).trace = 0 :=
    trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A.toIsometry B.toIsometry
      (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
      (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2)
      h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) k x
  have hEval (x : Spatial) : P.eval (fun l => x l) = ∑ ab : a × b, (α ab.1 * β ab.2) * G ab x := by
    simp only [P, bodyFrameMixedGroundCoulombPolynomial, map_sum, map_mul, MvPolynomial.eval_C, G,
      bodyFrameGroundCoulombDirection]
  have hHarm (x : Spatial) :
      (spatialHessianMatrix (fun y : Spatial => P.eval (fun l => y l)) x).trace = 0 := by
    simp_rw [hEval]
    rw [trace_integrated_finset_sum Finset.univ _ x (fun ab =>
      (contDiff_const.mul (hG ab)).contDiffAt)]
    apply Finset.sum_eq_zero
    intro ab _
    rw [trace_spatialHessianMatrix_const_mul (hG ab).contDiffAt, hTrace, mul_zero]
  obtain ⟨e, he⟩ := harmonic_spatial_polynomial_exists_negative_direction hk P hHom hP hHarm
  refine ⟨e, ?_⟩
  rw [mixedProductBodyFrameCoefficient_eq_polynomial m ν Z₁ Z₂ S u v z w α β k e h₁ h₂ hNe₁ hNe₂ hu hv A B]
  exact he

end Isomerization
