import Isomerization.CoulombOctupoleFrames
import Isomerization.IndependentMixedChargeRotation
import Isomerization.AngularFifthEnsemble

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

/-- The quartic vector paired with the other fragment's dipole in
the fifth Coulomb coefficient. -/
def coulombQuinticDipoleMomentKernel (e x : Spatial) : Spatial :=
  ((-315 * ⟪e, x⟫_ℝ ^ 4 + 210 * ⟪e, x⟫_ℝ ^ 2 * ‖x‖ ^ 2 - 15 * (‖x‖ ^ 2)^2) / 8) • e +
    ((140 * ⟪e, x⟫_ℝ ^ 3 - 60 * ⟪e, x⟫_ℝ * ‖x‖ ^ 2) / 8) • x

private theorem coulombQuintic_bidegrees (e x y : Spatial) :
    coulombMultipoleCoeff e (y - x) 5 =
      (coulombMultipoleCoeff e y 5 - coulombMultipoleCoeff e x 5) +
        (⟪y, coulombQuinticDipoleMomentKernel e x⟫_ℝ - ⟪x, coulombQuinticDipoleMomentKernel e y⟫_ℝ) +
        (coulombOctupoleQuadrupolePairKernel e x y - coulombOctupoleQuadrupolePairKernel e y x) := by
  simp only [coulombMultipoleCoeff_five, coulombQuinticDipoleMomentKernel,
    coulombOctupoleQuadrupolePairKernel]
  rw [inner_sub_right, norm_sub_sq_real]
  simp only [inner_add_right, real_inner_smul_right]
  rw [real_inner_comm y x, real_inner_comm x e, real_inner_comm y e]
  ring

private theorem chargeCrossSum_sub_quintic_mixed {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (K L : ι → κ → ℝ) :
    chargeCrossSum q r (fun i j => K i j - L i j) = chargeCrossSum q r K - chargeCrossSum q r L := by
  simp only [chargeCrossSum, mul_sub, Finset.sum_sub_distrib]

private theorem chargeCrossSum_swap_quintic_mixed {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (K : κ → ι → ℝ) :
    chargeCrossSum q r (fun i j => K j i) = chargeCrossSum r q K := by
  unfold chargeCrossSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (q i) (r j)]

/-- Neutrality removes the unmixed fifth-order terms. The remaining
terms are the dipole and quartic-vector pairings and the two cubic and
quadratic pairings. No pointwise dipole cancellation is required. -/
theorem chargeCrossSum_quintic_neutral_moment_decomposition
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (he : ‖e‖ = 1) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 5) =
      (⟪chargeDipole r y, ∑ i, q i • coulombQuinticDipoleMomentKernel e (x i)⟫_ℝ -
        ⟪chargeDipole q x, ∑ j, r j • coulombQuinticDipoleMomentKernel e (y j)⟫_ℝ) +
      (Matrix.trace ((∑ i, q i • coulombOctupoleSourceTensor e (x i)) * chargeQuadrupoleTensor r y) -
        Matrix.trace ((∑ j, r j • coulombOctupoleSourceTensor e (y j)) * chargeQuadrupoleTensor q x)) := by
  simp_rw [coulombQuintic_bidegrees, chargeCrossSum_add, chargeCrossSum_sub_quintic_mixed]
  rw [chargeCrossSum_left, chargeCrossSum_right, chargeCrossSum_inner,
    chargeCrossSum_swap_quintic_mixed q r (fun j i => ⟪y j, coulombQuinticDipoleMomentKernel e (x i)⟫_ℝ),
    chargeCrossSum_inner, chargeCrossSum_swap_quintic_mixed q r
      (fun j i => coulombOctupoleQuadrupolePairKernel e (y j) (x i)),
    chargeCrossSum_octupoleQuadrupolePairKernel_eq_trace q r x y e he,
    chargeCrossSum_octupoleQuadrupolePairKernel_eq_trace r q y x e he]
  simp [hq, hr, chargeDipole]

def mixedQuinticTraceBilinear : M →L[ℝ] M →L[ℝ] ℝ :=
  let L := LinearMap.mk₂ ℝ (fun Q R : M => Matrix.trace (Q * R))
    (fun A B R => by simp only [add_mul, Matrix.trace_add])
    (fun c Q R => by simp only [Matrix.smul_mul, Matrix.trace_smul])
    (fun Q A B => by simp only [mul_add, Matrix.trace_add])
    (fun c Q R => by simp only [Matrix.mul_smul, Matrix.trace_smul])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp L)

theorem mixedQuinticTraceBilinear_apply (Q R : M) :
    mixedQuinticTraceBilinear Q R = Matrix.trace (Q * R) := rfl

theorem integral_mixedQuintic_bilinear
    {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F →L[ℝ] ℝ) (A : X → E) (B : Y → F) (f : X → ℝ) (g : Y → ℝ)
    (hf : Integrable (fun x => f x • A x) μ) (hg : Integrable (fun y => g y • B y) ν) :
    Integrable (fun p : X × Y => L (A p.1) (B p.2) * (f p.1 * g p.2)) (μ.prod ν) ∧
      (∫ p : X × Y, L (A p.1) (B p.2) * (f p.1 * g p.2) ∂μ.prod ν) =
      L (∫ x, f x • A x ∂μ) (∫ y, g y • B y ∂ν) := by
  have hInt := hf.op_fst_snd L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hg
  have hEq (p : X × Y) :
      L (f p.1 • A p.1) (g p.2 • B p.2) = L (A p.1) (B p.2) * (f p.1 * g p.2) := by
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨hInt.congr (Filter.Eventually.of_forall hEq), ?_⟩
  simp_rw [← hEq]
  rw [integral_prod _ hInt]
  have hInner (x : X) : (∫ y, L (f x • A x) (g y • B y) ∂ν) =
      L (f x • A x) (∫ y, g y • B y ∂ν) :=
    (L (f x • A x)).integral_comp_comm hg
  simp_rw [hInner]
  exact (L.flip (∫ y, g y • B y ∂ν)).integral_comp_comm hf

set_option maxHeartbeats 4000000 in
/-- For independent charge densities, vanishing mixed dipoles and source
quadrupole isolate the source-octupole and target-quadrupole term in the
actual integrated fifth coefficient. -/
theorem chargeCrossSum_integral_independent_mixed_quintic
    {X Y ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [Fintype κ]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (q : ι → ℝ) (r : κ → ℝ) (x : X → ι → Spatial) (y : Y → κ → Spatial)
    (f : X → ℝ) (g : Y → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0) :
    let D₁ (a : X) := chargeDipole q (x a)
    let D₂ (b : Y) := chargeDipole r (y b)
    let C₁ (a : X) := ∑ i, q i • coulombQuinticDipoleMomentKernel e (x a i)
    let C₂ (b : Y) := ∑ j, r j • coulombQuinticDipoleMomentKernel e (y b j)
    let Q₁ (a : X) := chargeQuadrupoleTensor q (x a)
    let Q₂ (b : Y) := chargeQuadrupoleTensor r (y b)
    let O₁ (a : X) := ∑ i, q i • coulombOctupoleSourceTensor e (x a i)
    let O₂ (b : Y) := ∑ j, r j • coulombOctupoleSourceTensor e (y b j)
    Integrable (fun a => f a • D₁ a) μ → Integrable (fun b => g b • D₂ b) ν →
    Integrable (fun a => f a • C₁ a) μ → Integrable (fun b => g b • C₂ b) ν →
    Integrable (fun a => f a • Q₁ a) μ → Integrable (fun b => g b • Q₂ b) ν →
    Integrable (fun a => f a • O₁ a) μ → Integrable (fun b => g b • O₂ b) ν →
    (∫ a, f a • D₁ a ∂μ) = 0 → (∫ b, g b • D₂ b ∂ν) = 0 → (∫ a, f a • Q₁ a ∂μ) = 0 →
    (∫ p : X × Y, chargeCrossSum q r
      (fun i j => coulombMultipoleCoeff e (y p.2 j - x p.1 i) 5) * (f p.1 * g p.2) ∂μ.prod ν) =
      Matrix.trace ((∫ a, f a • O₁ a ∂μ) * (∫ b, g b • Q₂ b ∂ν)) := by
  intro D₁ D₂ C₁ C₂ Q₁ Q₂ O₁ O₂ hD₁ hD₂ hC₁ hC₂ hQ₁ hQ₂ hO₁ hO₂ hz₁ hz₂ hzeroQ
  let L : M →L[ℝ] M →L[ℝ] ℝ := mixedQuinticTraceBilinear
  have hCD := integral_mixedQuintic_bilinear (innerSL ℝ).flip C₁ D₂ f g hC₁ hD₂
  have hDC := integral_mixedQuintic_bilinear (innerSL ℝ) D₁ C₂ f g hD₁ hC₂
  have hOQ := integral_mixedQuintic_bilinear L O₁ Q₂ f g hO₁ hQ₂
  have hQO := integral_mixedQuintic_bilinear L.flip Q₁ O₂ f g hQ₁ hO₂
  have hKey (p : X × Y) : chargeCrossSum q r
      (fun i j => coulombMultipoleCoeff e (y p.2 j - x p.1 i) 5) =
        (((innerSL ℝ).flip (C₁ p.1) (D₂ p.2) - (innerSL ℝ) (D₁ p.1) (C₂ p.2)) +
          (L (O₁ p.1) (Q₂ p.2) - L.flip (Q₁ p.1) (O₂ p.2))) :=
    chargeCrossSum_quintic_neutral_moment_decomposition q r (x p.1) (y p.2) e he hq hr
  simp_rw [hKey, add_mul, sub_mul]
  let a (p : X × Y) := (innerSL ℝ).flip (C₁ p.1) (D₂ p.2) * (f p.1 * g p.2)
  let b (p : X × Y) := (innerSL ℝ) (D₁ p.1) (C₂ p.2) * (f p.1 * g p.2)
  let c (p : X × Y) := L (O₁ p.1) (Q₂ p.2) * (f p.1 * g p.2)
  let d (p : X × Y) := L.flip (Q₁ p.1) (O₂ p.2) * (f p.1 * g p.2)
  have ha : Integrable a (μ.prod ν) := hCD.1
  have hb : Integrable b (μ.prod ν) := hDC.1
  have hc : Integrable c (μ.prod ν) := hOQ.1
  have hd : Integrable d (μ.prod ν) := hQO.1
  have hza : (∫ p, a p ∂μ.prod ν) = 0 := hCD.2.trans (by rw [hz₂, map_zero])
  have hzb : (∫ p, b p ∂μ.prod ν) = 0 := hDC.2.trans (by rw [hz₁, map_zero]; rfl)
  have hzc : (∫ p, c p ∂μ.prod ν) =
      Matrix.trace ((∫ a, f a • O₁ a ∂μ) * (∫ b, g b • Q₂ b ∂ν)) :=
    hOQ.2.trans (mixedQuinticTraceBilinear_apply _ _)
  have hzd : (∫ p, d p ∂μ.prod ν) = 0 := hQO.2.trans (by rw [hzeroQ, map_zero]; rfl)
  calc
    _ = (∫ p, (a - b) p ∂μ.prod ν) + ∫ p, (c - d) p ∂μ.prod ν :=
      integral_add (ha.sub hb) (hc.sub hd)
    _ = ((∫ p, a p ∂μ.prod ν) - ∫ p, b p ∂μ.prod ν) +
        ((∫ p, c p ∂μ.prod ν) - ∫ p, d p ∂μ.prod ν) :=
      congrArg₂ (· + ·) (integral_sub ha hb) (integral_sub hc hd)
    _ = _ := by rw [hza, hzb, hzc, hzd, sub_zero, sub_zero, zero_add]

set_option maxHeartbeats 6500000 in
/-- The actual weighted body-frame inverse-sixth coefficient is the mean
octupole source paired with the mean target quadrupole when the lower moments
of the independent mixtures vanish. -/
theorem bodyFrameMultipoleMatrixCoefficient_mixedProduct_octupoleQuadrupole
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons) :
    let U (ij : i × j) := u ij.1
    let V (ij : i × j) := v ij.2
    let zw (ab : a × b) (ij : i × j) := z ab.1 ij.1 * w ab.2 ij.2
    let q := fragmentPointCharge m ν false (n := S.card)
    let r := fragmentPointCharge m ν true (n := n - S.card)
    let x := bodyFrameChargePosition m ν false Z₁ (k := S.card)
    let y := bodyFrameChargePosition m ν true Z₂ (k := n - S.card)
    let f (p : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity u (z h) p
    let g (p : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) p
    let d₁ p := f p • chargeDipole q (x p)
    let d₂ p := g p • chargeDipole r (y p)
    let Q₁ p := f p • chargeQuadrupoleTensor q (x p)
    let Q₂ p := g p • chargeQuadrupoleTensor r (y p)
    let C₁ p := f p • (∑ l, q l • coulombQuinticDipoleMomentKernel e (x p l))
    let C₂ p := g p • (∑ l, r l • coulombQuinticDipoleMomentKernel e (y p l))
    let O₁ p := f p • (∑ l, q l • coulombOctupoleSourceTensor e (x p l))
    let O₂ p := g p • (∑ l, r l • coulombOctupoleSourceTensor e (y p l))
    let K := bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun d => coulombMultipoleCoeff e d 5)
    (∀ (ab : a × b) (s : Spins n), Integrable (fun p => (K p : ℂ) *
      conj (bodyFrameProductSumValue S U V (zw ab) s p) * bodyFrameProductSumValue S U V (zw ab) s p)) →
    Integrable d₁ → Integrable d₂ → Integrable C₁ → Integrable C₂ →
    Integrable Q₁ → Integrable Q₂ → Integrable O₁ → Integrable O₂ →
    (∫ p, d₁ p) = 0 → (∫ p, d₂ p) = 0 → (∫ p, Q₁ p) = 0 →
    (∑ ab : a × b, (α ab.1 * β ab.2) *
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U V (zw ab) (zw ab) e 5).re) =
      Matrix.trace ((∫ p, O₁ p) * (∫ p, Q₂ p)) := by
  intro U V zw q r x y f g d₁ d₂ Q₁ Q₂ C₁ C₂ O₁ O₂ K hInt hd₁ hd₂ hC₁ hC₂ hQ₁ hQ₂ hO₁ hO₂ hz₁ hz₂ hQz
  have hP (ab : a × b) :=
    bodyFrameMultipoleMatrixCoefficient_product_re m ν Z₁ Z₂ S u v (z ab.1) (w ab.2) e 5 (hInt ab)
  have hq : ∑ l, q l = 0 := by simp only [q, fragmentPointCharge_sum, hN₁, sub_self]
  have hr : ∑ l, r l = 0 := by simp only [r, fragmentPointCharge_sum, hN₂, sub_self]
  calc
    _ = ∑ ab : a × b, (α ab.1 * β ab.2) * ∫ p, K p *
        (fragmentCoefficientDensity u (z ab.1) p.1 * fragmentCoefficientDensity v (w ab.2) p.2) :=
      Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) (hP ab).2
    _ = ∫ p : Positions S.card × Positions (n - S.card), K p * (f p.1 * g p.2) :=
      (integral_independent_finite_mixture volume K
        (fun h => fragmentCoefficientDensity u (z h)) (fun h => fragmentCoefficientDensity v (w h))
        α β (fun h l => (hP (h, l)).1)).symm
    _ = _ := by
      rw [Measure.volume_eq_prod]
      exact chargeCrossSum_integral_independent_mixed_quintic q r x y f g e he hq hr
        hd₁ hd₂ hC₁ hC₂ hQ₁ hQ₂ hO₁ hO₂ hz₁ hz₂ hQz

end Isomerization
