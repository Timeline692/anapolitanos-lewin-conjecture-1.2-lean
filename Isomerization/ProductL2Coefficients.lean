import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section

namespace Isomerization

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

private theorem integrable_Lp_sq {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    (f : Lp ℂ 2 ρ) : Integrable (fun x => ‖f x‖ ^ 2) ρ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private theorem complex_inner_self_ofReal_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) :=
  (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).trans (Complex.ofReal_pow ‖u‖ 2).symm

private theorem memLp_tensor (a : Lp ℂ 2 μ) (b : Lp ℂ 2 ν) :
    MemLp (fun p : X × Y => a p.1 * b p.2) 2 (μ.prod ν) := by
  have hmeas : StronglyMeasurable (fun p : X × Y => a p.1 * b p.2) :=
    ((Lp.stronglyMeasurable a).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable b).comp_measurable measurable_snd)
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  simpa only [norm_mul, mul_pow] using (integrable_Lp_sq a).mul_prod (integrable_Lp_sq b)

/-- The elementary tensor represented by a product of two L² functions. -/
def l2ProductTensor (a : Lp ℂ 2 μ) (b : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (memLp_tensor a b).toLp (fun p => a p.1 * b p.2)

theorem l2ProductTensor_ae (a : Lp ℂ 2 μ) (b : Lp ℂ 2 ν) :
    (l2ProductTensor a b : X × Y → ℂ) =ᵐ[μ.prod ν] fun p => a p.1 * b p.2 :=
  (memLp_tensor a b).coeFn_toLp

variable [SFinite μ] [SFinite ν]

theorem l2ProductTensor_inner (a a' : Lp ℂ 2 μ) (b b' : Lp ℂ 2 ν) :
    ⟪l2ProductTensor a b, l2ProductTensor a' b'⟫_ℂ = ⟪a, a'⟫_ℂ * ⟪b, b'⟫_ℂ := by
  calc
    _ = ∫ p : X × Y, ⟪a p.1, a' p.1⟫_ℂ * ⟪b p.2, b' p.2⟫_ℂ ∂μ.prod ν := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [l2ProductTensor_ae a b, l2ProductTensor_ae a' b'] with p hp hp'
      change ⟪l2ProductTensor a b p, l2ProductTensor a' b' p⟫_ℂ = _
      rw [hp, hp']
      simp only [RCLike.inner_apply', map_mul]
      ring
    _ = _ := by
      rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      exact integral_prod_mul (fun x => ⟪a x, a' x⟫_ℂ) (fun y => ⟪b y, b' y⟫_ℂ)

theorem norm_l2ProductTensor (a : Lp ℂ 2 μ) (b : Lp ℂ 2 ν) :
    ‖l2ProductTensor a b‖ = ‖a‖ * ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  have h : ((‖l2ProductTensor a b‖ ^ 2 : ℝ) : ℂ) = ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
    rw [← complex_inner_self_ofReal_sq, l2ProductTensor_inner, complex_inner_self_ofReal_sq a,
      complex_inner_self_ofReal_sq b, Complex.ofReal_mul]
  simpa only [Complex.ofReal_re, mul_pow] using congrArg Complex.re h

/-- Bounded insertion of a fixed left factor into product L². -/
def l2ProductTensorLeft (a : Lp ℂ 2 μ) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := l2ProductTensor a
      map_add' := fun b c => by
        apply Lp.ext
        have hbc := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_add b c)
        filter_upwards [l2ProductTensor_ae a (b + c), l2ProductTensor_ae a b, l2ProductTensor_ae a c,
          Lp.coeFn_add (l2ProductTensor a b) (l2ProductTensor a c), hbc] with p h₁ h₂ h₃ h₄ h₅
        change l2ProductTensor a (b + c) p = (l2ProductTensor a b + l2ProductTensor a c) p
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, Pi.add_apply, mul_add]
      map_smul' := fun r b => by
        apply Lp.ext
        have hrb := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_smul r b)
        filter_upwards [l2ProductTensor_ae a (r • b), l2ProductTensor_ae a b,
          Lp.coeFn_smul r (l2ProductTensor a b), hrb] with p h₁ h₂ h₃ h₄
        change l2ProductTensor a (r • b) p = (r • l2ProductTensor a b) p
        rw [h₁, h₃, Pi.smul_apply, h₂, h₄, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring } ‖a‖ (fun b => (norm_l2ProductTensor a b).le)

/-- Bounded insertion of a fixed right factor into product L². -/
def l2ProductTensorRight (b : Lp ℂ 2 ν) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun a => l2ProductTensor a b
      map_add' := fun a c => by
        apply Lp.ext
        have hac := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_add a c)
        filter_upwards [l2ProductTensor_ae (a + c) b, l2ProductTensor_ae a b, l2ProductTensor_ae c b,
          Lp.coeFn_add (l2ProductTensor a b) (l2ProductTensor c b), hac] with p h₁ h₂ h₃ h₄ h₅
        change l2ProductTensor (a + c) b p = (l2ProductTensor a b + l2ProductTensor c b) p
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, Pi.add_apply, add_mul]
      map_smul' := fun r a => by
        apply Lp.ext
        have hra := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_smul r a)
        filter_upwards [l2ProductTensor_ae (r • a) b, l2ProductTensor_ae a b,
          Lp.coeFn_smul r (l2ProductTensor a b), hra] with p h₁ h₂ h₃ h₄
        change l2ProductTensor (r • a) b p = (r • l2ProductTensor a b) p
        rw [h₁, h₃, Pi.smul_apply, h₂, h₄, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc] }
      ‖b‖ (fun a => by simpa only [mul_comm ‖a‖ ‖b‖] using (norm_l2ProductTensor a b).le)

@[simp] theorem l2ProductTensorLeft_apply (a : Lp ℂ 2 μ) (b : Lp ℂ 2 ν) :
    l2ProductTensorLeft a b = l2ProductTensor a b := rfl

@[simp] theorem l2ProductTensorRight_apply (a : Lp ℂ 2 μ) (b : Lp ℂ 2 ν) :
    l2ProductTensorRight b a = l2ProductTensor a b := rfl

private theorem inner_sum_self_of_pairwise_orthogonal {κ H : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : κ → H)
    (hf : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ⟪∑ i, f i, ∑ j, f j⟫_ℂ = ∑ i, ⟪f i, f i⟫_ℂ := by
  classical
  simp only [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_eq_single i (fun j _ hji => hf j i hji) (by simp)

/-- On the complement of all products of two orthonormal families, the
left and right partial coefficient masses sum to at most the total mass. -/
theorem l2Product_partialCoefficient_mass_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → Lp ℂ 2 μ) (b : κ → Lp ℂ 2 ν) (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b)
    (z : Lp ℂ 2 (μ.prod ν)) (horth : ∀ i j, ⟪l2ProductTensor (a i) (b j), z⟫_ℂ = 0) :
    (∑ i, ‖(l2ProductTensorLeft (a i)).adjoint z‖ ^ 2) +
      (∑ j, ‖(l2ProductTensorRight (b j)).adjoint z‖ ^ 2) ≤ ‖z‖ ^ 2 := by
  classical
  let α (i : ι) := (l2ProductTensorLeft (a i)).adjoint z
  let β (j : κ) := (l2ProductTensorRight (b j)).adjoint z
  let L (i : ι) := l2ProductTensor (a i) (α i)
  let R (j : κ) := l2ProductTensor (β j) (b j)
  let w := (∑ i, L i) + (∑ j, R j)
  let M : ℝ := (∑ i, ‖α i‖ ^ 2) + (∑ j, ‖β j‖ ^ 2)
  have hL₀ (i k : ι) (hik : i ≠ k) : ⟪L i, L k⟫_ℂ = 0 := by
    simp [L, l2ProductTensor_inner, orthonormal_iff_ite.mp ha, hik]
  have hR₀ (j l : κ) (hjl : j ≠ l) : ⟪R j, R l⟫_ℂ = 0 := by
    simp [R, l2ProductTensor_inner, orthonormal_iff_ite.mp hb, hjl]
  have hLR (i : ι) (j : κ) : ⟪L i, R j⟫_ℂ = 0 := by
    have hβ : ⟪a i, β j⟫_ℂ = 0 := by
      change ⟪a i, (l2ProductTensorRight (b j)).adjoint z⟫_ℂ = 0
      rw [ContinuousLinearMap.adjoint_inner_right, l2ProductTensorRight_apply]
      exact horth i j
    simp [L, R, l2ProductTensor_inner, hβ]
  have hRL (j : κ) (i : ι) : ⟪R j, L i⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hLR, map_zero]
  have hLz (i : ι) : ⟪L i, z⟫_ℂ = (‖α i‖ ^ 2 : ℝ) := by
    change ⟪l2ProductTensorLeft (a i) (α i), z⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact complex_inner_self_ofReal_sq (α i)
  have hRz (j : κ) : ⟪R j, z⟫_ℂ = (‖β j‖ ^ 2 : ℝ) := by
    change ⟪l2ProductTensorRight (b j) (β j), z⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact complex_inner_self_ofReal_sq (β j)
  have hLL : ⟪∑ i, L i, ∑ i, L i⟫_ℂ = ↑(∑ i, ‖α i‖ ^ 2 : ℝ) := by
    rw [inner_sum_self_of_pairwise_orthogonal L hL₀, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪l2ProductTensor (a i) (α i), l2ProductTensor (a i) (α i)⟫_ℂ = _
    rw [l2ProductTensor_inner, orthonormal_iff_ite.mp ha, if_pos rfl, one_mul, complex_inner_self_ofReal_sq]
  have hRR : ⟪∑ j, R j, ∑ j, R j⟫_ℂ = ↑(∑ j, ‖β j‖ ^ 2 : ℝ) := by
    rw [inner_sum_self_of_pairwise_orthogonal R hR₀, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ⟪l2ProductTensor (β j) (b j), l2ProductTensor (β j) (b j)⟫_ℂ = _
    rw [l2ProductTensor_inner, orthonormal_iff_ite.mp hb, if_pos rfl, mul_one, complex_inner_self_ofReal_sq]
  have hLR' : ⟪∑ i, L i, ∑ j, R j⟫_ℂ = 0 := by simp [sum_inner, inner_sum, hLR]
  have hRL' : ⟪∑ j, R j, ∑ i, L i⟫_ℂ = 0 := by simp [sum_inner, inner_sum, hRL]
  have hwz : ⟪w, z⟫_ℂ = (M : ℂ) := by
    simp only [w, M, inner_add_left, sum_inner, hLz, hRz, Complex.ofReal_add, Complex.ofReal_sum]
  have hww : ⟪w, w⟫_ℂ = (M : ℂ) := by
    simp only [w, M, inner_add_left, inner_add_right, hLL, hRR, hLR', hRL',
      zero_add, add_zero, Complex.ofReal_add]
  have hw : ⟪w, z - w⟫_ℂ = 0 := by rw [inner_sub_right, hwz, hww, sub_self]
  have hnorm : ‖w‖ ^ 2 = M := (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm.trans
    ((congrArg Complex.re hww).trans (Complex.ofReal_re M))
  have hPyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w (z - w) hw
  rw [pow_two] at hnorm
  rw [show w + (z - w) = z by abel, hnorm] at hPyth
  change M ≤ ‖z‖ ^ 2
  rw [pow_two, hPyth]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

end Isomerization
