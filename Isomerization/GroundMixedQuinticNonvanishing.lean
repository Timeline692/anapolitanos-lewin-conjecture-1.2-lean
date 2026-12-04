import Isomerization.AngularFifthEnsemble
import Isomerization.GroundMixedCoulombNullFactor

open Filter MeasureTheory MvPolynomial Set
open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3

variable {n : ℕ} {ι κ a b : Type*} [Fintype ι] [Fintype κ] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : ι → sobolevGraphClosure S.card) (v : κ → sobolevGraphClosure (n - S.card))
  (α : a → ℝ) (β : b → ℝ) (z : a → ι → ℂ) (w : b → κ → ℂ)

/-- The physical direction polynomial for independent ground-state ensembles. -/
def bodyFrameMixedGroundCoulombPolynomial (k : Fin 6) : MvPolynomial (Fin 3) ℝ :=
  ∑ ab : a × b, C (α ab.1 * β ab.2) *
    bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U₁ U₂
      (fun ij : ι × κ => u ij.1) (fun ij : ι × κ => v ij.2)
      (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) k

/-- The real quintic direction coefficient with the product-ensemble weights. -/
def bodyFrameMixedGroundCoulombFifth : Spatial → ℝ :=
  weightedBodyFrameGroundCoulombFifth m ν Z₁ Z₂ S U₁ U₂
    (fun ij : ι × κ => u ij.1) (fun ij : ι × κ => v ij.2)
    (fun ab : a × b => α ab.1 * β ab.2)
    (fun ab ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ab ij => z ab.1 ij.1 * w ab.2 ij.2)

local notation "P" => bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
local notation "Fifth" => bodyFrameMixedGroundCoulombFifth m ν Z₁ Z₂ S U₁ U₂ u v α β z w
local notation "Mixed" => bodyFrameMixedComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v α β z w
local notation "Left" => bodyFrameComplexAxialMixedMoment m ν false Z₁ U₁ u α z
local notation "Right" => bodyFrameComplexAxialMixedMoment m ν true Z₂ U₂ v β w

theorem eval_bodyFrameMixedGroundCoulombPolynomial_fifth (x : Spatial) :
    (P (5 : Fin 6)).eval (fun i => x i) = Fifth x := by
  simp only [bodyFrameMixedGroundCoulombPolynomial, bodyFrameMixedGroundCoulombFifth,
    weightedBodyFrameGroundCoulombFifth, bodyFrameGroundCoulombDirection, map_sum, map_mul, eval_C]

theorem bodyFrameMixedGroundCoulombPolynomial_isHomogeneous (k : Fin 6) :
    (P k).IsHomogeneous k.val :=
  IsHomogeneous.sum _ _ _ fun ab _ => (bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous
    m ν Z₁ Z₂ S U₁ U₂ (fun ij : ι × κ => u ij.1) (fun ij : ι × κ => v ij.2)
    (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) k).C_mul _

variable (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

include h₁ h₂ hNe₁ hNe₂ hu hv in
theorem eval_complexified_bodyFrameMixedGroundCoulombPolynomial (e : Fin 3 → ℂ) (k : Fin 6) :
    ((P k).map Complex.ofRealHom).eval e = Mixed e k := by
  simp only [bodyFrameMixedGroundCoulombPolynomial, bodyFrameMixedComplexCoulombCoefficient,
    map_sum, map_mul, MvPolynomial.map_C, eval_C, Complex.ofRealHom_eq_coe]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Complex.ofReal_mul]
  apply congrArg ((α ab.1 : ℂ) * (β ab.2 : ℂ) * ·)
  exact eval_complexified_bodyFrameGroundCoulombHarmonicPolynomial_diagonal m ν Z₁ Z₂ S U₁ U₂
    (fun ij : ι × κ => u ij.1) (fun ij : ι × κ => v ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2)
    k e h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2)

theorem exists_unit_bodyFrameMixedGroundCoulombFifth_ne_zero_of_polynomial
    (hP : P (5 : Fin 6) ≠ 0) : ∃ e : UnitSpatialSphere, Fifth e.val ≠ 0 := by
  have hEq := eval_bodyFrameMixedGroundCoulombPolynomial_fifth m ν Z₁ Z₂ S U₁ U₂ u v α β z w
  have hSmul (x : Spatial) (t : ℝ) : Fifth (t • x) = t ^ (5 : ℕ) * Fifth x :=
    weightedBodyFrameGroundCoulombFifth_smul m ν Z₁ Z₂ S U₁ U₂ _ _ _ _ _ x t
  by_contra! hSphere
  apply hP
  apply MvPolynomial.funext_set (fun _ : Fin 3 => Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
  intro x hx
  let X : Spatial := WithLp.toLp 2 x
  have hX : X ≠ 0 := by
    intro hz
    have hCoord : x 0 = 0 := congrArg (fun y : Spatial => y 0) hz
    exact (ne_of_gt (hx 0 (Set.mem_univ 0))) hCoord
  have hRad : 0 < ‖X‖ := norm_pos_iff.mpr hX
  let E : Spatial := ‖X‖⁻¹ • X
  have hE : ‖E‖ = 1 := by
    simp only [E, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRad]
    exact inv_mul_cancel₀ hRad.ne'
  let e : UnitSpatialSphere := ⟨E, by simpa only [Metric.mem_sphere, dist_zero_right] using hE⟩
  rw [map_zero]
  change (P (5 : Fin 6)).eval (fun i => X i) = 0
  rw [hEq]
  calc
    Fifth X = Fifth (‖X‖ • E) := congrArg Fifth (smul_inv_smul₀ hRad.ne' X).symm
    _ = ‖X‖ ^ (5 : ℕ) * Fifth E := hSmul E _
    _ = 0 := by rw [show Fifth E = 0 from hSphere e, mul_zero]

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- A single common null direction with nonzero leading mixed moments
certifies that the actual physical quintic is nonzero. -/
theorem bodyFrameMixedGroundCoulombPolynomial_fifth_ne_zero_of_axial
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) {p q : ℕ} (hpq : p + q = 5)
    (hLeft : ∀ d < p, Left e d = 0) (hRight : ∀ d < q, Right e d = 0)
    (hL : Left e p ≠ 0) (hR : Right e q ≠ 0) : P (5 : Fin 6) ≠ 0 := by
  have hp : p ≤ 5 := by omega
  have hChoose : (Nat.choose 5 p : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hp).ne'
  have hMixed : Mixed e (5 : Fin 6) ≠ 0 := by
    rw [bodyFrameMixedComplexCoulombCoefficient_eq_leading_axial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
      h₁ h₂ hNe₁ hNe₂ hu hv e he (5 : Fin 6) hpq.symm hLeft hRight]
    exact mul_ne_zero (coulombNullConeFactor_ne_zero _)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hChoose) hL) hR)
  intro hz
  apply hMixed
  rw [← eval_complexified_bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv e, hz, map_zero, map_zero]

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- The mixed axial criterion applies on every fixed-axis rotation orbit. -/
theorem ae_bodyFrameMixedGroundCoulombFifth_ne_zero_of_axial
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (axisStart : UnitSpatialSphere)
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) {p q : ℕ} (hpq : p + q = 5)
    (hLeft : ∀ d < p, Left e d = 0) (hRight : ∀ d < q, Right e d = 0)
    (hL : Left e p ≠ 0) (hR : Right e q ≠ 0) :
    ∀ᵐ U ∂μ, Fifth (axis axisStart U).val ≠ 0 := by
  apply ae_weightedBodyFrameGroundCoulombFifth_ne_zero_on_axis
  apply exists_unit_bodyFrameMixedGroundCoulombFifth_ne_zero_of_polynomial
  exact bodyFrameMixedGroundCoulombPolynomial_fifth_ne_zero_of_axial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv e he hpq hLeft hRight hL hR

end Isomerization
