import Isomerization.GroundMixedCoefficientProductIntegral
import Isomerization.CapHomogeneousContinuation

open Set MvPolynomial

noncomputable section
namespace Isomerization

open SpatialSO3

open private eval_complexified_real_polynomial from Isomerization.GroundExteriorCoulombHarmonic in
set_option maxHeartbeats 6500000 in
/-- Proportionality between the actual entrance and mixed reference at
one laboratory axis implies the same proportionality after complexifying
the angular polynomials in any fixed pair of frames. -/
theorem bodyFrameComplexCoulombCoefficient_eq_mixed_of_fixedAxis_proportional
    {n : ℕ} {a b a' b' j l : Type*}
    [Fintype a] [Fintype b] [Fintype a'] [Fintype b'] [Fintype j] [Fintype l]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (u' : a' → sobolevGraphClosure S.card) (v' : b' → sobolevGraphClosure (n - S.card))
    (ψ : a × b → ℂ) (z : j → a' → ℂ) (w : l → b' → ℂ) (α : j → ℝ) (β : l → ℝ)
    (axis₀ : UnitSpatialSphere) (k : Fin 6) (c : ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
    (hv' : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v' j)) :
    let H (e : UnitSpatialSphere) (p : SpatialSO3 × SpatialSO3) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) p.1.toIsometry Z₁)
        (rotateConfiguration (nuclearFragment m ν true) p.2.toIsometry Z₂) S
        (fun i : a × b => rotateClosedForm S.card p.1.toIsometry (u i.1))
        (fun i : a × b => rotateClosedForm (n - S.card) p.2.toIsometry (v i.2))
        ψ ψ e.val k).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u' v' z w α β k
    (∀ p, H axis₀ p = c * P axis₀ p) →
    ∀ (U V : SpatialSO3) (e : Fin 3 → ℂ),
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U.toIsometry V.toIsometry
        (fun i : a × b => u i.1) (fun i : a × b => v i.2) ψ ψ e k =
        (c : ℂ) * bodyFrameMixedComplexCoulombCoefficient m ν Z₁ Z₂ S U.toIsometry V.toIsometry
          u' v' α β z w e k := by
  intro H P hProp U V e
  let A := bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U.toIsometry V.toIsometry
    (fun i : a × b => u i.1) (fun i : a × b => v i.2) ψ ψ k
  let B := bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S U.toIsometry V.toIsometry u' v' α β z w k
  have hAt (x : UnitSpatialSphere) : A.eval (fun i => x.val i) = c * B.eval (fun i => x.val i) := by
    have hX : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    obtain ⟨R, hR⟩ := axis_surjective x axis₀
    have hAxis : R.toIsometry x.val = axis₀.val := congrArg Subtype.val hR
    have hH : H axis₀ (R * U, R * V) = H x (U, V) := by
      simpa only [H, toIsometry_mul, hAxis] using congrArg Complex.re
        (bodyFrameMultipoleMatrixCoefficient_commonRotation m ν Z₁ Z₂ S U.toIsometry V.toIsometry R.toIsometry
          (fun i : a × b => u i.1) (fun i : a × b => v i.2) ψ ψ x.val k)
    have hP : P axis₀ (R * U, R * V) = P x (U, V) :=
      mixedProductBodyFrameCoefficient_commonRotation m ν Z₁ Z₂ S u' v' z w α β k x axis₀ R (U, V) hR
    have hAtH : A.eval (fun i => x.val i) = H x (U, V) :=
      eval_bodyFrameGroundCoulombHarmonicPolynomial_of_unit m ν Z₁ Z₂ S U.toIsometry V.toIsometry
        (fun i : a × b => u i.1) (fun i : a × b => v i.2) ψ ψ h₁ h₂ hNe₁ hNe₂
        (fun i => hu i.1) (fun i => hv i.2) k x.val hX
    have hAtP : P x (U, V) = B.eval (fun i => x.val i) :=
      mixedProductBodyFrameCoefficient_eq_polynomial m ν Z₁ Z₂ S u' v' z w α β k x
        h₁ h₂ hNe₁ hNe₂ hu' hv' U V
    rw [hAtH, ← hAtP, ← hH, ← hP]
    exact hProp (R * U, R * V)
  have hHomA : A.IsHomogeneous k.val :=
    bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous m ν Z₁ Z₂ S U.toIsometry V.toIsometry
      (fun i : a × b => u i.1) (fun i : a × b => v i.2) ψ ψ k
  have hHomB : B.IsHomogeneous k.val :=
    bodyFrameMixedGroundCoulombPolynomial_isHomogeneous m ν Z₁ Z₂ S U.toIsometry V.toIsometry
      u' v' α β z w k
  have hPoly : A - C c * B = 0 := by
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [map_zero]
    refine homogeneousComplexPolynomial_eq_zero_of_open_directions
      ((hHomA.sub (hHomB.C_mul c)).map Complex.ofRealHom) (C := univ) isOpen_univ ⟨axis₀, mem_univ _⟩
      fun x _ => ?_
    rw [eval_complexified_real_polynomial, map_sub, map_mul, eval_C, hAt, sub_self, Complex.ofReal_zero]
  have hComplex := congrArg (fun Q : MvPolynomial (Fin 3) ℝ => (Q.map Complex.ofRealHom).eval e)
    (sub_eq_zero.mp hPoly)
  change (A.map Complex.ofRealHom).eval e = ((C c * B).map Complex.ofRealHom).eval e at hComplex
  simp only [map_mul, MvPolynomial.map_C, eval_C, Complex.ofRealHom_eq_coe] at hComplex
  rw [← eval_complexified_bodyFrameGroundCoulombHarmonicPolynomial_diagonal
      m ν Z₁ Z₂ S U.toIsometry V.toIsometry (fun i : a × b => u i.1) (fun i : a × b => v i.2)
      ψ k e h₁ h₂ hNe₁ hNe₂ (fun i => hu i.1) (fun i => hv i.2),
    ← eval_complexified_bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S U.toIsometry V.toIsometry
      u' v' α β z w h₁ h₂ hNe₁ hNe₂ hu' hv' e k]
  exact hComplex

end Isomerization
