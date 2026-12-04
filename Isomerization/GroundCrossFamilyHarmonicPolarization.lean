import Isomerization.GroundDiagonalHarmonicPolarization

open MvPolynomial
open scoped BigOperators

noncomputable section
namespace Isomerization

open private eval_complexified_real_polynomial from Isomerization.GroundExteriorCoulombHarmonic in
set_option maxHeartbeats 9500000 in
/-- Agreement of two independent ground-family diagonal forms on the
complex null cone transfers to every physical unit separation direction. -/
theorem bodyFrameMultipoleMatrixCoefficient_real_eq_of_nullCone_diagonal_eq
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (u' : κ → sobolevGraphClosure S.card) (v' : κ → sobolevGraphClosure (n - S.card))
    (z : ι → ℂ) (z' : κ → ℂ) (k : Fin 6)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
    (hv' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v' i))
    (hNull : ∀ x ∈ complexNullCone,
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u v z z x k =
        bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u' v' z' z' x k)
    (e : Spatial) (he : ‖e‖ = 1) :
    let ZA := rotateConfiguration (nuclearFragment m ν false) U Z₁
    let ZB := rotateConfiguration (nuclearFragment m ν true) V Z₂
    (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S
      (fun i => rotateClosedForm S.card U (u i))
      (fun i => rotateClosedForm (n - S.card) V (v i)) z z e k).re =
    (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S
      (fun i => rotateClosedForm S.card U (u' i))
      (fun i => rotateClosedForm (n - S.card) V (v' i)) z' z' e k).re := by
  intro ZA ZB
  let P := bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U V u v z z k
  let Q := bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U V u' v' z' z' k
  let Pℂ := P.map Complex.ofRealHom
  let Qℂ := Q.map Complex.ofRealHom
  have hHomP : Pℂ.IsHomogeneous k.val :=
    (bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous m ν Z₁ Z₂ S U V u v z z k).map Complex.ofRealHom
  have hHomQ : Qℂ.IsHomogeneous k.val :=
    (bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous m ν Z₁ Z₂ S U V u' v' z' z' k).map Complex.ofRealHom
  have hLapP : (∑ j, pderiv j (pderiv j Pℂ)) = 0 :=
    complexSpatialPolynomialLaplacian_eq_zero_of_trace P
      (trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U V u v z z h₁ h₂ hNe₁ hNe₂ hu hv k)
  have hLapQ : (∑ j, pderiv j (pderiv j Qℂ)) = 0 :=
    complexSpatialPolynomialLaplacian_eq_zero_of_trace Q
      (trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U V u' v' z' z' h₁ h₂ hNe₁ hNe₂ hu' hv' k)
  have hLapDiff : (∑ j, pderiv j (pderiv j (Pℂ - Qℂ))) = 0 := by
    simp only [map_sub, Finset.sum_sub_distrib, hLapP, hLapQ, sub_self]
  have hPoly : Pℂ = Qℂ := by
    by_contra hNe
    obtain ⟨x, hx, hEval⟩ := exists_complexNullCone_eval_ne_zero_of_homogeneous_harmonic
      (hHomP.sub hHomQ) hLapDiff (sub_ne_zero.mpr hNe)
    have hP := eval_complexified_bodyFrameGroundCoulombHarmonicPolynomial_diagonal
      m ν Z₁ Z₂ S U V u v z k x h₁ h₂ hNe₁ hNe₂ hu hv
    have hQ := eval_complexified_bodyFrameGroundCoulombHarmonicPolynomial_diagonal
      m ν Z₁ Z₂ S U V u' v' z' k x h₁ h₂ hNe₁ hNe₂ hu' hv'
    apply hEval
    change Pℂ.eval x = _ at hP
    change Qℂ.eval x = _ at hQ
    rw [map_sub, hP, hQ, hNull x hx, sub_self]
  have hP := eval_complexified_real_polynomial P fun j => e j
  have hQ := eval_complexified_real_polynomial Q fun j => e j
  have hVal := congrArg (fun R : MvPolynomial (Fin 3) ℂ => R.eval (fun j => (e j : ℂ))) hPoly
  change Pℂ.eval _ = _ at hP
  change Qℂ.eval _ = _ at hQ
  change Pℂ.eval _ = Qℂ.eval _ at hVal
  rw [hP, hQ] at hVal
  have hReal := Complex.ofReal_injective hVal
  exact (eval_bodyFrameGroundCoulombHarmonicPolynomial_of_unit
    m ν Z₁ Z₂ S U V u v z z h₁ h₂ hNe₁ hNe₂ hu hv k e he).symm.trans
    (hReal.trans (eval_bodyFrameGroundCoulombHarmonicPolynomial_of_unit
      m ν Z₁ Z₂ S U V u' v' z' z' h₁ h₂ hNe₁ hNe₂ hu' hv' k e he))

end Isomerization
