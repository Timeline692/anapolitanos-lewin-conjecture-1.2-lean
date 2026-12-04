import Isomerization.GroundExteriorCoulombHarmonic
import Isomerization.NeutralRayleighContinuity
import Mathlib.LinearAlgebra.Matrix.PosDef

open MeasureTheory MvPolynomial
open scoped BigOperators ComplexConjugate Matrix

noncomputable section
namespace Isomerization

open private CoulombCartesianTerm coulombAngularPolynomial coulombDisplacementTerm
  coulombAngularPolynomial_homogeneous integrable_coulombDisplacementTerm_mul
  coulombDirectionPolynomial_eq_complexified_cartesian groundFrameDisplacement groundFrameOverlap
  groundFrameChargeProduct continuous_groundFrameDisplacement measurable_groundFrameOverlap
  integrable_groundFrameDisplacementMoment from Isomerization.GroundExteriorCoulombHarmonic

private def integratedComplexCoulombDirectionPolynomial {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → Spatial) (W : X → ℂ) (k : Fin 6) : MvPolynomial (Fin 3) ℂ :=
  ∑ t : CoulombCartesianTerm k,
    C (∫ p, (coulombDisplacementTerm t (w p) : ℂ) * W p ∂μ) *
      (coulombAngularPolynomial t).map Complex.ofRealHom

private theorem eval_integratedComplexCoulombDirectionPolynomial {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → Spatial) (W : X → ℂ) (k : Fin 6) (e : Fin 3 → ℂ)
    (hw : Measurable w) (hW : Measurable W)
    (hMoment : Integrable (fun p => ‖W p‖ * (1 + ‖w p‖) ^ 5) μ) :
    let F (p : X) := (coulombDirectionPolynomial (w p) k).eval e * W p
    Integrable F μ ∧ (integratedComplexCoulombDirectionPolynomial μ w W k).eval e = ∫ p, F p ∂μ := by
  intro F
  let c (t : CoulombCartesianTerm k) := ((coulombAngularPolynomial t).map Complex.ofRealHom).eval e
  let g (t : CoulombCartesianTerm k) (p : X) := (coulombDisplacementTerm t (w p) : ℂ) * W p
  have hG (t : CoulombCartesianTerm k) : Integrable (g t) μ :=
    integrable_coulombDisplacementTerm_mul μ w W t hw hW hMoment
  have hEq (p : X) : F p = ∑ t, g t p * c t := by
    dsimp only [F]
    rw [coulombDirectionPolynomial_eq_complexified_cartesian, map_sum, Finset.sum_mul]
    simp only [map_mul, eval_C, g, c]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  refine ⟨(integrable_finset_sum _ fun t _ => (hG t).mul_const _).congr (ae_of_all _ (fun p => (hEq p).symm)), ?_⟩
  simp_rw [hEq]
  rw [integral_finset_sum _ (fun t _ => (hG t).mul_const _)]
  simp only [integratedComplexCoulombDirectionPolynomial, c, g, map_sum, map_mul, eval_C, integral_mul_const]

section Ground

variable {n : ℕ} {ι : Type*} [Fintype ι]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))

local notation "I₁" => FragmentChargeIndex m ν false S.card
local notation "I₂" => FragmentChargeIndex m ν true (n - S.card)
local notation "X₀" => Positions S.card × Positions (n - S.card)

/-- The actual sesquilinear electronic coefficient as a complex homogeneous
polynomial in the physical separation direction. -/
def bodyFrameGroundComplexCoulombPolynomial (z w : ι → ℂ) (k : Fin 6) : MvPolynomial (Fin 3) ℂ :=
  ∑ s : Spins n, ∑ i : I₁, ∑ j : I₂,
    C (groundFrameChargeProduct m ν S i j : ℂ) *
      integratedComplexCoulombDirectionPolynomial volume (groundFrameDisplacement m ν Z₁ Z₂ S U V i j)
        (groundFrameOverlap S u v z w s) k

theorem bodyFrameGroundComplexCoulombPolynomial_isHomogeneous (z w : ι → ℂ) (k : Fin 6) :
    (bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V u v z w k).IsHomogeneous k.val := by
  unfold bodyFrameGroundComplexCoulombPolynomial integratedComplexCoulombDirectionPolynomial
  exact IsHomogeneous.sum _ _ _ fun _ _ => IsHomogeneous.sum _ _ _ fun _ _ =>
    IsHomogeneous.sum _ _ _ fun _ _ => (IsHomogeneous.sum _ _ _ fun t _ =>
      ((coulombAngularPolynomial_homogeneous t).map Complex.ofRealHom).C_mul _).C_mul _

variable (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i))

private def groundComplexCoulombKernel (k : Fin 6) (e : Fin 3 → ℂ) (p : X₀) : ℂ :=
  eval e (chargeCoulombDirectionPolynomial (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
    (fun i => U (bodyFrameChargePosition m ν false Z₁ p.1 i))
    (fun j => V (bodyFrameChargePosition m ν true Z₂ p.2 j)) k)

local notation "kernel" => groundComplexCoulombKernel m ν Z₁ Z₂ S U V

include h₁ h₂ hNe₁ hNe₂ hu hv in
set_option maxHeartbeats 5600000 in
private theorem integrable_and_eval_bodyFrameGroundComplexCoulombPolynomial
    (s : Spins n) (z w : ι → ℂ) (k : Fin 6) (e : Fin 3 → ℂ) :
    let W := groundFrameOverlap S u v z w s
    Integrable (fun p => kernel k e p * W p) ∧
      (∑ i : I₁, ∑ j : I₂, (groundFrameChargeProduct m ν S i j : ℂ) *
        (integratedComplexCoulombDirectionPolynomial volume (groundFrameDisplacement m ν Z₁ Z₂ S U V i j)
          W k).eval e) = ∫ p, kernel k e p * W p := by
  intro W
  let F (i : I₁) (j : I₂) (p : X₀) :=
    (coulombDirectionPolynomial (groundFrameDisplacement m ν Z₁ Z₂ S U V i j p) k).eval e * W p
  have hF (i : I₁) (j : I₂) :=
    eval_integratedComplexCoulombDirectionPolynomial volume _ W k e
      (continuous_groundFrameDisplacement m ν Z₁ Z₂ S U V i j).measurable
      (measurable_groundFrameOverlap S u v z w s)
      (integrable_groundFrameDisplacementMoment m ν Z₁ Z₂ S U V u v z w
        h₁ h₂ hNe₁ hNe₂ hu hv i j s)
  let q (i : I₁) (j : I₂) : ℂ := groundFrameChargeProduct m ν S i j
  have hInt (i : I₁) (j : I₂) : Integrable (fun p => q i j * F i j p) :=
    (hF i j).1.const_mul _
  have hPoint (p : X₀) : kernel k e p * W p = ∑ i, ∑ j, q i j * F i j p := by
    simp only [groundComplexCoulombKernel, chargeCoulombDirectionPolynomial, map_sum, map_mul, eval_C, Finset.sum_mul,
      F, q, groundFrameChargeProduct, groundFrameDisplacement, mul_assoc]
  refine ⟨(integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hInt i j).congr
    (ae_of_all _ fun p => (hPoint p).symm), ?_⟩
  have hInner (i : I₁) : (∑ j, ∫ p, q i j * F i j p) = ∫ p, ∑ j, q i j * F i j p :=
    (integral_finset_sum _ fun j _ => hInt i j).symm
  change (∑ i, ∑ j, q i j * (integratedComplexCoulombDirectionPolynomial volume
    (groundFrameDisplacement m ν Z₁ Z₂ S U V i j) W k).eval e) = _
  calc
    _ = ∑ i, ∑ j, ∫ p, q i j * F i j p := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [(hF i j).2, integral_const_mul]
    _ = ∑ i, ∫ p, ∑ j, q i j * F i j p := Finset.sum_congr rfl fun i _ => hInner i
    _ = _ := by
      rw [← integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt i j))]
      exact integral_congr_ae (ae_of_all _ (fun p => (hPoint p).symm))

include h₁ h₂ hNe₁ hNe₂ hu hv in
theorem eval_bodyFrameGroundComplexCoulombPolynomial (z w : ι → ℂ) (k : Fin 6) (e : Fin 3 → ℂ) :
    (bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V u v z w k).eval e =
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u v z w e k := by
  simp only [bodyFrameGroundComplexCoulombPolynomial, bodyFrameComplexCoulombCoefficient,
    map_sum, map_mul, eval_C]
  exact Finset.sum_congr rfl fun s _ =>
    ((integrable_and_eval_bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V u v
      h₁ h₂ hNe₁ hNe₂ hu hv s z w k e).2.trans
        (integral_congr_ae (ae_of_all _ fun _ => (mul_assoc _ _ _).symm)))

/-- Polynomial entries of the physical multipole matrix on the selected
electronic basis. -/
def bodyFrameGroundComplexCoulombMatrix [DecidableEq ι] (k : Fin 6) :
    Matrix ι ι (MvPolynomial (Fin 3) ℂ) :=
  fun i j => bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V u v (Pi.single i 1) (Pi.single j 1) k

theorem bodyFrameGroundComplexCoulombMatrix_isHomogeneous [DecidableEq ι] (k : Fin 6) (i j : ι) :
    (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V u v k i j).IsHomogeneous k.val :=
  bodyFrameGroundComplexCoulombPolynomial_isHomogeneous m ν Z₁ Z₂ S U V u v _ _ k

include h₁ h₂ hNe₁ hNe₂ hu hv in
open private integral_weighted_ground_sum_eq_matrix from Isomerization.NeutralRayleighContinuity in
set_option maxHeartbeats 7000000 in
theorem bodyFrameGroundComplexCoulombMatrix_expectation [DecidableEq ι]
    (z w : ι → ℂ) (k : Fin 6) (e : Fin 3 → ℂ) :
    star z ⬝ᵥ ((bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V u v k).map (eval e)) *ᵥ w =
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u v z w e k := by
  classical
  let f (s : Spins n) (i : ι) (p : X₀) :=
    let t := electronicClusterSpinSplit S s
    (u i).val (t.1, none) p.1 * (v i).val (t.2, none) p.2
  have hf (s : Spins n) (z' : ι → ℂ) (p : X₀) :
      bodyFrameProductSumValue S u v z' s p = ∑ i, z' i * f s i p := by
    simp only [bodyFrameProductSumValue, f]
  have hb (s : Spins n) (i : ι) (p : X₀) :
      bodyFrameProductSumValue S u v (Pi.single i 1) s p = f s i p := by
    simp [hf, Pi.single_apply, ite_mul]
  have hInt (s : Spins n) (i j : ι) :
      Integrable (fun p : X₀ => kernel k e p * conj (f s i p) * f s j p) := by
    simpa only [groundFrameOverlap, hb, mul_assoc] using
      (integrable_and_eval_bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V u v
        h₁ h₂ hNe₁ hNe₂ hu hv s (Pi.single i 1) (Pi.single j 1) k e).1
  have hEntry (i j : ι) :
      (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V u v k i j).eval e =
        ∑ s : Spins n, ∫ p : X₀, kernel k e p * conj (f s i p) * f s j p := by
    change (bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V u v
      (Pi.single i 1) (Pi.single j 1) k).eval e = _
    rw [eval_bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V u v h₁ h₂ hNe₁ hNe₂ hu hv]
    simp only [bodyFrameComplexCoulombCoefficient, hb, groundComplexCoulombKernel]
  change _ = ∑ s : Spins n, ∫ p : X₀, kernel k e p *
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v w s p
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Complex.star_def, hEntry,
    hf]
  simp_rw [integral_weighted_ground_sum_eq_matrix (kernel k e) (fun i => f _ i) z w (hInt _)]
  simp only [Finset.mul_sum, Finset.sum_mul]
  let M (s : Spins n) (i j : ι) := ∫ p : X₀, kernel k e p * conj (f s i p) * f s j p
  change (∑ i, ∑ j, ∑ s, conj (z i) * (M s i j * w j)) =
    ∑ s, ∑ i, ∑ j, (conj (z i) * w j) * M s i j
  calc
    _ = ∑ i, ∑ s, ∑ j, conj (z i) * (M s i j * w j) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ s, ∑ i, ∑ j, conj (z i) * (M s i j * w j) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring

include h₁ h₂ hNe₁ hNe₂ hu hv in
set_option maxHeartbeats 5000000 in
theorem bodyFrameGroundComplexCoulombMatrix_isHermitian_of_unit [DecidableEq ι]
    (k : Fin 6) (e : Spatial) (he : ‖e‖ = 1) :
    ((bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V u v k).map
      (eval fun i => (e i : ℂ))).IsHermitian := by
  classical
  have hEntry (i j : ι) :
      (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V u v k i j).eval (fun l => (e l : ℂ)) =
        bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V u v (Pi.single i 1) (Pi.single j 1)
          (fun l => (e l : ℂ)) k :=
    eval_bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V u v h₁ h₂ hNe₁ hNe₂ hu hv _ _ k _
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, hEntry, bodyFrameComplexCoulombCoefficient,
    Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [eval_chargeCoulombDirectionPolynomial_of_unit _ _ _ _ e he, map_mul,
    Complex.conj_ofReal, Complex.conj_conj]
  ring

end Ground

end Isomerization
