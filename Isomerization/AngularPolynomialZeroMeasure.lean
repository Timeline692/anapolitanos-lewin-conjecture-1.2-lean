import Isomerization.Coulomb
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial

open MeasureTheory MvPolynomial Set
open scoped BigOperators ENNReal Pointwise

noncomputable section
namespace Isomerization

/-- A nonzero real polynomial has a Lebesgue-null zero set in finite
Cartesian coordinates. The exceptional fibres in the inductive step
are contained in the zero set of a nonzero coefficient polynomial. -/
theorem volume_mvPolynomial_zeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    volume {x : Fin n → ℝ | p.eval x = 0} = 0 := by
  induction n with
  | zero =>
    have hNone : {x : Fin 0 → ℝ | p.eval x = 0} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hp
      apply MvPolynomial.funext
      intro y
      simpa only [Subsingleton.elim y x, map_zero] using hx
    rw [hNone, measure_empty]
  | succ n ih =>
    let Q := MvPolynomial.finSuccEquiv ℝ n p
    have hQ : Q ≠ 0 := fun h => hp ((MvPolynomial.finSuccEquiv ℝ n).injective (h.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ : ∃ i, Q.coeff i ≠ 0 := by
      by_contra! h
      exact hQ (Polynomial.ext fun j => by simpa only [Polynomial.coeff_zero] using h j)
    have hGood : ∀ᵐ y : Fin n → ℝ ∂volume, (Q.coeff i).eval y ≠ 0 := by
      rw [ae_iff]
      simpa only [not_ne_iff] using ih (Q.coeff i) hi
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let T : Set (ℝ × (Fin n → ℝ)) := {w | p.eval (E.symm w) = 0}
    have hT : MeasurableSet T := (measurableSet_singleton (0 : ℝ)).preimage
      (p.continuous_eval.measurable.comp E.symm.measurable)
    have hPre : E ⁻¹' T = {x : Fin (n + 1) → ℝ | p.eval x = 0} := by
      ext x
      change p.eval (E.symm (E x)) = 0 ↔ p.eval x = 0
      rw [E.symm_apply_apply]
    have hE : MeasurePreserving E volume ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    rw [← hPre, hE.measure_preimage hT.nullMeasurableSet, Measure.prod_apply_symm hT]
    calc
      _ = ∫⁻ _ : Fin n → ℝ, (0 : ℝ≥0∞) ∂volume := by
        apply lintegral_congr_ae
        filter_upwards [hGood] with y hy
        let R := Polynomial.map (MvPolynomial.eval y) Q
        have hR : R ≠ 0 := by
          intro h
          apply hy
          rw [← MvPolynomial.coeff_eval_eq_eval_coeff]
          change R.coeff i = 0
          rw [h, Polynomial.coeff_zero]
        have hFiber : (fun t : ℝ => (t, y)) ⁻¹' T = {t | R.IsRoot t} := by
          ext t
          change p.eval (Fin.insertNth 0 t y) = 0 ↔ R.eval t = 0
          rw [Fin.insertNth_zero', MvPolynomial.eval_eq_eval_mv_eval']
        rw [hFiber]
        exact (Polynomial.finite_setOf_isRoot hR).measure_zero volume
      _ = 0 := by simp

/-- The zero set of a nonzero real polynomial in spatial coordinates is
null for any additive Haar measure on physical three-space. -/
theorem haar_mvPolynomial_spatial_zeroSet (μ : Measure Spatial) [μ.IsAddHaarMeasure]
    (p : MvPolynomial (Fin 3) ℝ) (hp : p ≠ 0) :
    μ {x : Spatial | p.eval (fun i => x i) = 0} = 0 := by
  have hMeas : MeasurableSet {t : Fin 3 → ℝ | p.eval t = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage p.continuous_eval.measurable
  have hVol := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hMeas.nullMeasurableSet
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ volume
  exact hVol.trans (volume_mvPolynomial_zeroSet p hp)

private theorem homogeneousRealPolynomial_eval_scale {p : MvPolynomial (Fin 3) ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (t : ℝ) (x : Fin 3 → ℝ) :
    p.eval (fun i => t * x i) = t ^ n * p.eval x := by
  have hEval (y : Fin 3 → ℝ) : p.eval y =
      ∑ d ∈ p.support, (monomial d (p.coeff d)).eval y :=
    (congrArg (MvPolynomial.eval y) p.as_sum).trans (map_sum (MvPolynomial.eval y) _ _)
  rw [hEval (fun i => t * x i), hEval x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hDegree : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hd)
  have hProd (y : Fin 3 → ℝ) : d.prod (fun i e => y i ^ e) = ∏ i : Fin 3, y i ^ d i :=
    Finsupp.prod_fintype d _ (fun _ => pow_zero _)
  simp only [eval_monomial]
  rw [hProd (fun i => t * x i), hProd x]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegree]
  ring

/-- A nonzero homogeneous real polynomial has a null zero set on the
physical unit sphere for the angular measure induced by additive Haar measure. -/
theorem toSphere_mvPolynomial_zeroSet (μ : Measure Spatial) [μ.IsAddHaarMeasure]
    (p : MvPolynomial (Fin 3) ℝ) (hp : p ≠ 0) {n : ℕ} (hHom : p.IsHomogeneous n) :
    μ.toSphere {u : Metric.sphere (0 : Spatial) 1 | p.eval (fun i => u.val i) = 0} = 0 := by
  let Z := {u : Metric.sphere (0 : Spatial) 1 | p.eval (fun i => u.val i) = 0}
  have hMeas : MeasurableSet Z := (measurableSet_singleton (0 : ℝ)).preimage
    (p.continuous_eval.measurable.comp ((PiLp.volume_preserving_ofLp (Fin 3)).measurable.comp
      measurable_subtype_coe))
  have hSub : Ioo (0 : ℝ) 1 • (Subtype.val '' Z) ⊆ {x : Spatial | p.eval (fun i => x i) = 0} := by
    rintro _ ⟨t, _, _, ⟨u, hu, rfl⟩, rfl⟩
    change p.eval (fun i => t * u.val i) = 0
    rw [homogeneousRealPolynomial_eval_scale hHom, show p.eval (fun i => u.val i) = 0 from hu, mul_zero]
  rw [μ.toSphere_apply' hMeas, measure_mono_null hSub (haar_mvPolynomial_spatial_zeroSet μ p hp), mul_zero]

end Isomerization
