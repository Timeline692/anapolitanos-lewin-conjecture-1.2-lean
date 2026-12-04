import Isomerization.GroundExteriorCoulombHarmonic
import Isomerization.HarmonicNullConeNonvanishing
import Isomerization.SpatialPolynomialLaplacian

open MvPolynomial
open scoped BigOperators

noncomputable section
namespace Isomerization

open private eval_complexified_real_polynomial from Isomerization.GroundExteriorCoulombHarmonic in
set_option maxHeartbeats 9000000 in
/-- A finite complex linear relation of fixed-frame physical diagonal
coefficients on the null cone gives the corresponding real linear
relation on every physical unit direction. -/
theorem bodyFrameMultipoleMatrixCoefficient_real_eq_sum_of_nullCone_diagonal_expansion
    {n : ℕ} {ι J : Type*} [Fintype ι] [Fintype J]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : ι → ℂ) (w : J → ι → ℂ) (c : J → ℂ) (k : Fin 6)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hExpansion : ∀ e ∈ complexNullCone,
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u v z z e k =
        ∑ j, c j * bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u v (w j) (w j) e k)
    (e : Spatial) (he : ‖e‖ = 1) :
    let C (q : ι → ℂ) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U Z₁)
      (rotateConfiguration (nuclearFragment m ν true) V Z₂) S
      (fun i => rotateClosedForm S.card U (u i))
      (fun i => rotateClosedForm (n - S.card) V (v i)) q q e k).re
    C z = ∑ j, (c j).re * C (w j) := by
  intro C
  let P (q : ι → ℂ) := bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U V u v q q k
  let Pℂ (q : ι → ℂ) := (P q).map Complex.ofRealHom
  let Q := Pℂ z - ∑ j, MvPolynomial.C (c j) * Pℂ (w j)
  have hHom (q : ι → ℂ) : (Pℂ q).IsHomogeneous k.val :=
    (bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous m ν Z₁ Z₂ S U V u v q q k).map Complex.ofRealHom
  have hHomQ : Q.IsHomogeneous k.val := (hHom z).sub (IsHomogeneous.sum _ _ _
    fun j _ => (hHom (w j)).C_mul (c j))
  have hLap (q : ι → ℂ) : (∑ i, pderiv i (pderiv i (Pℂ q))) = 0 :=
    complexSpatialPolynomialLaplacian_eq_zero_of_trace (P q)
      (trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U V u v q q h₁ h₂ hNe₁ hNe₂ hu hv k)
  have hLapQ : (∑ i, pderiv i (pderiv i Q)) = 0 := by
    simp only [Q, map_sub, map_sum, pderiv_C_mul, Finset.sum_sub_distrib, hLap z, zero_sub, neg_eq_zero]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hLap, mul_zero, Finset.sum_const_zero]
  have hEval (q : ι → ℂ) (x : Fin 3 → ℂ) : (Pℂ q).eval x =
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u v q q x k :=
    eval_complexified_bodyFrameGroundCoulombHarmonicPolynomial_diagonal m ν Z₁ Z₂ S U V u v q k x
      h₁ h₂ hNe₁ hNe₂ hu hv
  have hZero : Q = 0 := by
    by_contra hNe
    obtain ⟨x, hx, hNot⟩ := exists_complexNullCone_eval_ne_zero_of_homogeneous_harmonic hHomQ hLapQ hNe
    apply hNot
    simp only [Q, map_sub, map_sum, map_mul, eval_C, hEval, sub_eq_zero]
    exact hExpansion x hx
  have hPoly : Pℂ z = ∑ j, MvPolynomial.C (c j) * Pℂ (w j) := sub_eq_zero.mp hZero
  have hAt (q : ι → ℂ) : (Pℂ q).eval (fun i => (e i : ℂ)) = (C q : ℂ) :=
    (eval_complexified_real_polynomial (P q) (fun i => e i)).trans
      (congrArg Complex.ofReal (eval_bodyFrameGroundCoulombHarmonicPolynomial_of_unit
        m ν Z₁ Z₂ S U V u v q q h₁ h₂ hNe₁ hNe₂ hu hv k e he))
  have hEq := congrArg (fun Q : MvPolynomial (Fin 3) ℂ => (Q.eval (fun i => (e i : ℂ))).re) hPoly
  simpa only [map_sum, map_mul, eval_C, hAt, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using hEq

end Isomerization
