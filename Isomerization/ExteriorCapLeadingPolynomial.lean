import Isomerization.Bridge
import Isomerization.CapHomogeneousContinuation

open Set MvPolynomial

noncomputable section
namespace Isomerization

/-- An exterior trial that stays nonpositive on an open cap has a
nonpositive normalized leading profile there. A nonzero homogeneous
polynomial profile then has a strictly negative direction in that cap. -/
theorem leadingPolynomial_nonpositive_and_exists_negative_on_exterior_cap
    {p : MvPolynomial (Fin 3) ℝ} {d k : ℕ} (hp : p ≠ 0) (hHom : p.IsHomogeneous d)
    {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty)
    (J : ℝ → UnitSpatialSphere → ℝ) (R C : ℝ)
    (hApprox : ∀ r > R, ∀ e ∈ V, |r ^ k * J r e - p.eval (fun i => e.val i)| ≤ C / r)
    (hCap : ∀ r > R, ∀ e ∈ V, J r e ≤ 0) :
    (∀ e ∈ V, p.eval (fun i => e.val i) ≤ 0) ∧
      ∃ e ∈ V, p.eval (fun i => e.val i) < 0 := by
  have hNonpos (e : UnitSpatialSphere) (he : e ∈ V) : p.eval (fun i => e.val i) ≤ 0 := by
    apply leadingCoefficientNonpositive _ (max (R + 1) 1) C (fun r => r ^ k * J r e)
    · intro r hr
      exact hApprox r ((lt_add_one R).trans_le ((le_max_left _ _).trans hr)) e he
    · intro r hr
      have hR : R < r := (lt_add_one R).trans_le ((le_max_left _ _).trans hr)
      have hp₀ : 0 ≤ r := zero_le_one.trans ((le_max_right _ _).trans hr)
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hp₀ _) (hCap r hR e he)
  refine ⟨hNonpos, ?_⟩
  by_contra! hNo
  have hZero (e : UnitSpatialSphere) (he : e ∈ V) : p.eval (fun i => e.val i) = 0 :=
    le_antisymm (hNonpos e he) (hNo e he)
  apply hp
  apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [map_zero]
  refine homogeneousComplexPolynomial_eq_zero_of_open_directions
    (hHom.map Complex.ofRealHom) hV hVne fun e he => ?_
  rw [MvPolynomial.eval_map]
  have hEval := (map_eval₂Hom (RingHom.id ℝ) (fun i => e.val i) Complex.ofRealHom p).symm
  change (p.eval₂ Complex.ofRealHom fun i => ((e.val i : ℝ) : ℂ)) =
    ((p.eval fun i => e.val i) : ℂ) at hEval
  rw [hEval, hZero e he, Complex.ofReal_zero]

end Isomerization
