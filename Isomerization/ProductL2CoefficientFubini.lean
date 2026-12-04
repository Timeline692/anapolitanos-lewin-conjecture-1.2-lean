import Isomerization.ProductL2Coefficients

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section

namespace Isomerization

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

theorem squaredNorm_Lp_integrable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (f : Lp ℂ 2 ρ) : Integrable (fun x => ‖f x‖ ^ 2) ρ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

theorem norm_sq_Lp_eq_integral {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (f : Lp ℂ 2 ρ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ρ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  rw [← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

private theorem memLp_leftCoefficient (a : Lp ℂ 2 μ) (z : Lp ℂ 2 (μ.prod ν)) :
    MemLp (fun y => ∫ x, ⟪a x, z (x, y)⟫_ℂ ∂μ) 2 ν := by
  have hinnerMeas : StronglyMeasurable (fun p : X × Y => ⟪a p.1, z p⟫_ℂ) :=
    ((Lp.stronglyMeasurable a).comp_measurable measurable_fst).inner (Lp.stronglyMeasurable z)
  have hmeas : StronglyMeasurable (fun y => ∫ x, ⟪a x, z (x, y)⟫_ℂ ∂μ) :=
    hinnerMeas.integral_prod_left'
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  refine ((squaredNorm_Lp_integrable z).integral_prod_right.const_mul (‖a‖ ^ 2)).mono'
    (hmeas.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [(squaredNorm_Lp_integrable z).prod_left_ae] with y hy
  have hs : AEStronglyMeasurable (fun x => z (x, y)) μ :=
    ((Lp.stronglyMeasurable z).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hsLp := (memLp_two_iff_integrable_sq_norm hs).mpr hy
  let b := hsLp.toLp (fun x => z (x, y))
  have hinner : (∫ x, ⟪a x, z (x, y)⟫_ℂ ∂μ) = ⟪a, b⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hsLp.coeFn_toLp] with x hx
    change ⟪a x, z (x, y)⟫_ℂ = ⟪a x, b x⟫_ℂ
    rw [show b x = z (x, y) from hx]
  have hnorm : ‖b‖ ^ 2 = ∫ x, ‖z (x, y)‖ ^ 2 ∂μ := by
    rw [norm_sq_Lp_eq_integral]
    apply integral_congr_ae
    filter_upwards [hsLp.coeFn_toLp] with x hx
    rw [show b x = z (x, y) from hx]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hinner, ← hnorm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm a b) 2

/-- The adjoint of tensoring with a fixed left factor is the inner product
against that factor on almost every frozen right slice. -/
theorem l2ProductTensorLeft_adjoint_ae_integral (a : Lp ℂ 2 μ) (z : Lp ℂ 2 (μ.prod ν)) :
    ((l2ProductTensorLeft a).adjoint z : Y → ℂ) =ᵐ[ν] fun y => ∫ x, ⟪a x, z (x, y)⟫_ℂ ∂μ := by
  let G (y : Y) := ∫ x, ⟪a x, z (x, y)⟫_ℂ ∂μ
  let g := (memLp_leftCoefficient a z).toLp G
  have hg : (g : Y → ℂ) =ᵐ[ν] G := (memLp_leftCoefficient a z).coeFn_toLp
  have he : (l2ProductTensorLeft a).adjoint z = g := by
    apply ext_inner_left ℂ
    intro b
    rw [ContinuousLinearMap.adjoint_inner_right, l2ProductTensorLeft_apply,
      MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    let P (p : X × Y) := (starRingEnd ℂ) (b p.2) * ⟪a p.1, z p⟫_ℂ
    have hPae : (fun p => ⟪l2ProductTensor a b p, z p⟫_ℂ) =ᵐ[μ.prod ν] P := by
      filter_upwards [l2ProductTensor_ae a b] with p hp
      rw [hp]
      simp only [P, RCLike.inner_apply', map_mul]
      ring
    have hP := (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (l2ProductTensor a b) z).congr hPae
    calc
      _ = ∫ p, P p ∂μ.prod ν := integral_congr_ae hPae
      _ = ∫ y, ∫ x, P (x, y) ∂μ ∂ν := integral_prod_symm P hP
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hg] with y hy
        change (∫ x, (starRingEnd ℂ) (b y) * ⟪a x, z (x, y)⟫_ℂ ∂μ) = ⟪b y, g y⟫_ℂ
        rw [integral_const_mul, hy]
        exact (RCLike.inner_apply' (b y) (G y)).symm
  rw [he]
  exact hg

/-- The adjoint of tensoring with a fixed right factor is the inner product
against that factor on almost every frozen left slice. -/
theorem l2ProductTensorRight_adjoint_ae_integral (b : Lp ℂ 2 ν) (z : Lp ℂ 2 (μ.prod ν)) :
    ((l2ProductTensorRight b).adjoint z : X → ℂ) =ᵐ[μ] fun x => ∫ y, ⟪b y, z (x, y)⟫_ℂ ∂ν := by
  let hs : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  let J := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ Prod.swap hs
  have hJ (v : Lp ℂ 2 (μ.prod ν)) : (J v : Y × X → ℂ) =ᵐ[ν.prod μ] fun p => v (p.2, p.1) :=
    Lp.coeFn_compMeasurePreserving v hs
  have hTensor (a : Lp ℂ 2 μ) : J (l2ProductTensor a b) = l2ProductTensor b a := by
    apply Lp.ext
    filter_upwards [hJ (l2ProductTensor a b), hs.quasiMeasurePreserving.ae (l2ProductTensor_ae a b),
      l2ProductTensor_ae b a] with p hp hq hr
    change (J (l2ProductTensor a b)) p = l2ProductTensor b a p
    rw [hp, show l2ProductTensor a b (p.2, p.1) = a p.2 * b p.1 from hq, hr, mul_comm]
  have hAdj : (l2ProductTensorRight b).adjoint z = (l2ProductTensorLeft b).adjoint (J z) := by
    apply ext_inner_left ℂ
    intro a
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      l2ProductTensorRight_apply, l2ProductTensorLeft_apply, ← hTensor a, J.inner_map_map]
  rw [hAdj]
  refine (l2ProductTensorLeft_adjoint_ae_integral b (J z)).trans ?_
  have hs' : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  have hNested : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, J z (y, x) = z (x, y) :=
    Measure.ae_ae_of_ae_prod (hs'.quasiMeasurePreserving.ae (hJ z))
  filter_upwards [hNested] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy]

end Isomerization
