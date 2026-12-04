import Isomerization.GroundMixedQuinticNonvanishing
import Isomerization.HarmonicNullConeNonvanishing
import Isomerization.SpatialPolynomialLaplacian

open MvPolynomial
open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

variable {n : ℕ} {ι κ a b : Type*} [Fintype ι] [Fintype κ] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : ι → sobolevGraphClosure S.card) (v : κ → sobolevGraphClosure (n - S.card))
  (α : a → ℝ) (β : b → ℝ) (z : a → ι → ℂ) (w : b → κ → ℂ)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

local notation "P" => bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
local notation "Left" => bodyFrameComplexAxialMixedMoment m ν false Z₁ U₁ u α z
local notation "Right" => bodyFrameComplexAxialMixedMoment m ν true Z₂ U₂ v β w

include h₁ h₂ hNe₁ hNe₂ hu hv

private theorem trace_bodyFrameMixedGroundCoulombPolynomial (k : Fin 6) (x : Spatial) :
    (spatialHessianMatrix (fun y : Spatial => (P k).eval (fun i => y i)) x).trace = 0 := by
  classical
  let up : ι × κ → sobolevGraphClosure S.card := fun ij => u ij.1
  let vp : ι × κ → sobolevGraphClosure (n - S.card) := fun ij => v ij.2
  let ψ (ab : a × b) (ij : ι × κ) := z ab.1 ij.1 * w ab.2 ij.2
  let f (ab : a × b) (y : Spatial) :=
    (α ab.1 * β ab.2) * bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ up vp (ψ ab) (ψ ab) k y
  have hEq (y : Spatial) : (P k).eval (fun i => y i) = ∑ ab, f ab y := by
    simp only [bodyFrameMixedGroundCoulombPolynomial, map_sum, map_mul, eval_C,
      f, bodyFrameGroundCoulombDirection, up, vp, ψ]
  rw [funext hEq]
  have hCont (ab : a × b) : ContDiff ℝ 2 (f ab) :=
    contDiff_const.mul (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ up vp (ψ ab) (ψ ab) k)
  have hTerm (ab : a × b) : (spatialHessianMatrix (f ab) x).trace = 0 := by
    dsimp only [f]
    rw [trace_spatialHessianMatrix_const_mul
      (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ up vp (ψ ab) (ψ ab) k).contDiffAt,
      trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ up vp (ψ ab) (ψ ab)
        h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) k x,
      mul_zero]
  have hSum (T : Finset (a × b)) : (spatialHessianMatrix (fun y => ∑ ab ∈ T, f ab y) x).trace = 0 := by
    induction T using Finset.induction_on with
    | empty => simp [spatialHessianMatrix, Matrix.trace]
    | insert ab T hab ih =>
      simp only [Finset.sum_insert hab]
      rw [trace_spatialHessianMatrix_add (hCont ab).contDiffAt
        (ContDiffAt.sum fun v _ => (hCont v).contDiffAt), hTerm, ih, add_zero]
  exact hSum Finset.univ

/-- Lower mixed axial moments cancel the entire physical polynomial,
including its values at all real directions. -/
theorem bodyFrameMixedGroundCoulombPolynomial_eq_zero_of_lower_axial
    (k : Fin 6) {p q : ℕ} (hk : k.val < p + q)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p, Left e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q, Right e d = 0) :
    P k = 0 := by
  let T := (P k).map Complex.ofRealHom
  have hHom : T.IsHomogeneous k.val :=
    (bodyFrameMixedGroundCoulombPolynomial_isHomogeneous m ν Z₁ Z₂ S U₁ U₂ u v α β z w k).map
      Complex.ofRealHom
  have hHarm : ∑ i, pderiv i (pderiv i T) = 0 :=
    complexSpatialPolynomialLaplacian_eq_zero_of_trace (P k)
      (trace_bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S U₁ U₂ u v α β z w h₁ h₂ hNe₁ hNe₂ hu hv k)
  have hZero : T = 0 := by
    by_contra hNonzero
    obtain ⟨e, he, heN⟩ := exists_complexNullCone_eval_ne_zero_of_homogeneous_harmonic hHom hHarm hNonzero
    apply heN
    calc
      T.eval e = _ := eval_complexified_bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
        h₁ h₂ hNe₁ hNe₂ hu hv e k
      _ = 0 := bodyFrameMixedComplexCoulombCoefficient_eq_zero_of_lower_axial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
        h₁ h₂ hNe₁ hNe₂ hu hv e he k hk (hLeft e he) (hRight e he)
  apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_zero]
  exact hZero

/-- Real permanent expectations on the rotated electronic reference
therefore vanish at every unit direction below the leading bidegree. -/
theorem bodyFrameMixedGroundCoulombCoefficient_of_unit_eq_zero_of_lower_axial
    (k : Fin 6) {p q : ℕ} (hk : k.val < p + q)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p, Left e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q, Right e d = 0)
    (x : Spatial) (hx : ‖x‖ = 1) :
    (∑ ab : a × b, (α ab.1 * β ab.2) *
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
        (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
        (fun ij : ι × κ => rotateClosedForm S.card U₁ (u ij.1))
        (fun ij : ι × κ => rotateClosedForm (n - S.card) U₂ (v ij.2))
        (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) x k).re) = 0 := by
  trans (P k).eval (fun i => x i)
  · symm
    simp only [bodyFrameMixedGroundCoulombPolynomial, map_sum, map_mul, eval_C]
    refine Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) ?_
    exact bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S U₁ U₂
      (fun ij : ι × κ => u ij.1) (fun ij : ι × κ => v ij.2)
      (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2)
      h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) k x hx
  · rw [bodyFrameMixedGroundCoulombPolynomial_eq_zero_of_lower_axial
      m ν Z₁ Z₂ S U₁ U₂ u v α β z w h₁ h₂ hNe₁ hNe₂ hu hv k hk hLeft hRight, map_zero]

/-- The neutral Rayleigh coefficients required by the uniform sixth-order
estimate are exactly zero at the first three orders for a leading quintic. -/
theorem mixedProduct_neutralRayleighCoefficient_eq_zero_of_lower_axial
    {p q : ℕ} (hpq : p + q = 5)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p, Left e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q, Right e d = 0)
    (x : Spatial) (hx : ‖x‖ = 1) (k : Fin 4) (hk : k < 3) :
    (∑ ab : a × b, (α ab.1 * β ab.2) *
      neutralRayleighCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
        (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
        (fun ij : ι × κ => rotateClosedForm S.card U₁ (u ij.1))
        (fun ij : ι × κ => rotateClosedForm (n - S.card) U₂ (v ij.2))
        x (WithLp.toLp 2 (fun ij => z ab.1 ij.1 * w ab.2 ij.2)) 0 k) = 0 := by
  have hRank : k.succ.succ.val < p + q := by
    have hVal : k.val < 3 := hk
    change k.val + 1 + 1 < p + q
    omega
  simpa only [neutralRayleighCoefficient, Complex.zero_re, ite_self, sub_zero] using
    bodyFrameMixedGroundCoulombCoefficient_of_unit_eq_zero_of_lower_axial
      m ν Z₁ Z₂ S U₁ U₂ u v α β z w h₁ h₂ hNe₁ hNe₂ hu hv k.succ.succ hRank hLeft hRight x hx

end Isomerization
