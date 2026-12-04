import Isomerization.CoulombDipoleQuadrupole
import Isomerization.DipoleAngularFlowEigenfunctions

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

private theorem integrable_and_integral_weightedBilinear_prod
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

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

set_option maxHeartbeats 4500000 in
/-- For independent neutral charge distributions with integrable weighted moments,
zero mean dipoles remove the quadratic and cubic coefficients as well as the
two quartic terms containing a dipole. The mean quadrupoles determine the
remaining coefficient. The densities may be mixtures. -/
theorem chargeCrossSum_integral_independent_mixed_orders
    {X Y i j : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype i] [Fintype j]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (q : i → ℝ) (r : j → ℝ) (x : X → i → Spatial) (y : Y → j → Spatial)
    (f : X → ℝ) (g : Y → ℝ) (e : Spatial) (he : ‖e‖ = 1)
    (hq : ∑ a, q a = 0) (hr : ∑ b, r b = 0) :
    let D₁ (u : X) := chargeDipole q (x u)
    let D₂ (v : Y) := chargeDipole r (y v)
    let Q₁ (u : X) := chargeQuadrupoleTensor q (x u)
    let Q₂ (v : Y) := chargeQuadrupoleTensor r (y v)
    let C₁ (u : X) := ∑ a, q a • coulombQuarticDipoleFactor e (x u a)
    let C₂ (v : Y) := ∑ b, r b • coulombQuarticDipoleFactor e (y v b)
    let K (k : Fin 6) := ∫ p : X × Y, chargeCrossSum q r
      (fun a b => coulombMultipoleCoeff e (y p.2 b - x p.1 a) k) * (f p.1 * g p.2) ∂μ.prod ν
    Integrable (fun u => f u • D₁ u) μ → Integrable (fun v => g v • D₂ v) ν →
    Integrable (fun u => f u • Q₁ u) μ → Integrable (fun v => g v • Q₂ v) ν →
    Integrable (fun u => f u • C₁ u) μ → Integrable (fun v => g v • C₂ v) ν →
    (∫ u, f u • D₁ u ∂μ) = 0 → (∫ v, g v • D₂ v ∂ν) = 0 →
    K 2 = 0 ∧ K 3 = 0 ∧
      K 4 = coulombQuadrupoleBilinear e (∫ u, f u • Q₁ u ∂μ) (∫ v, g v • Q₂ v ∂ν) := by
  intro D₁ D₂ Q₁ Q₂ C₁ C₂ K hfD hgD hfQ hgQ hfC hgC hD₁ hD₂
  let L := coulombDipoleQuadrupoleBilinear e
  let F := coulombQuadrupoleBilinear e
  have h₂ (p : X × Y) : chargeCrossSum q r
      (fun a b => coulombMultipoleCoeff e (y p.2 b - x p.1 a) 2) =
      coulombDipoleBilinear e (D₁ p.1) (D₂ p.2) := by
    rw [coulombDipoleBilinear_apply]
    exact (neutral_chargeCrossSum_leading q r (x p.1) (y p.2) e hq hr).2.2
  have h₃ (p : X × Y) : chargeCrossSum q r
      (fun a b => coulombMultipoleCoeff e (y p.2 b - x p.1 a) 3) =
      L (D₁ p.1) (Q₂ p.2) - L.flip (Q₁ p.1) (D₂ p.2) :=
    chargeCrossSum_cubic_of_neutral q r (x p.1) (y p.2) e he hq hr
  have h₄ (p : X × Y) : chargeCrossSum q r
      (fun a b => coulombMultipoleCoeff e (y p.2 b - x p.1 a) 4) =
      ((innerSL ℝ) (D₁ p.1) (C₂ p.2) + (innerSL ℝ) (C₁ p.1) (D₂ p.2)) + F (Q₁ p.1) (Q₂ p.2) := by
    rw [chargeCrossSum_quartic_of_neutral q r (x p.1) (y p.2) e hq hr,
      chargeCrossSum_quadrupolePairKernel_eq_quadrupoleBilinear q r (x p.1) (y p.2) e he]
    rfl
  have hDD := integrable_and_integral_weightedBilinear_prod (coulombDipoleBilinear e) D₁ D₂ f g hfD hgD
  have hDQ := integrable_and_integral_weightedBilinear_prod L D₁ Q₂ f g hfD hgQ
  have hQD := integrable_and_integral_weightedBilinear_prod L.flip Q₁ D₂ f g hfQ hgD
  have hDC := integrable_and_integral_weightedBilinear_prod (innerSL ℝ) D₁ C₂ f g hfD hgC
  have hCD := integrable_and_integral_weightedBilinear_prod (innerSL ℝ) C₁ D₂ f g hfC hgD
  have hQQ := integrable_and_integral_weightedBilinear_prod F Q₁ Q₂ f g hfQ hgQ
  refine ⟨?_, ?_, ?_⟩
  · simp only [K, h₂, hDD.2, hD₁, map_zero, ContinuousLinearMap.zero_apply]
  · simp only [K, h₃, sub_mul]
    rw [integral_sub hDQ.1 hQD.1, hDQ.2, hQD.2, hD₁, hD₂]
    simp
  · simp only [K, h₄, add_mul]
    let fDC (p : X × Y) := (innerSL ℝ) (D₁ p.1) (C₂ p.2) * (f p.1 * g p.2)
    let fCD (p : X × Y) := (innerSL ℝ) (C₁ p.1) (D₂ p.2) * (f p.1 * g p.2)
    let fQQ (p : X × Y) := F (Q₁ p.1) (Q₂ p.2) * (f p.1 * g p.2)
    have hiDC : Integrable fDC (μ.prod ν) := hDC.1
    have hiCD : Integrable fCD (μ.prod ν) := hCD.1
    have hiQQ : Integrable fQQ (μ.prod ν) := hQQ.1
    calc
      _ = (∫ p, (fDC + fCD) p ∂μ.prod ν) + ∫ p, fQQ p ∂μ.prod ν :=
        integral_add (hiDC.add hiCD) hiQQ
      _ = ((∫ p, fDC p ∂μ.prod ν) + ∫ p, fCD p ∂μ.prod ν) + ∫ p, fQQ p ∂μ.prod ν :=
        congrArg (fun t : ℝ => t + ∫ p, fQQ p ∂μ.prod ν) (integral_add hiDC hiCD)
      _ = _ := by
        dsimp only [fDC, fCD, fQQ]
        rw [hDC.2, hCD.2, hQQ.2, hD₁, hD₂]
        simp [F]

/-- Spin-summed position density of a superposition in a fragment basis. -/
def fragmentCoefficientDensity {n : ℕ} {i : Type*} [Fintype i]
    (u : i → sobolevGraphClosure n) (z : i → ℂ) (x : Positions n) : ℝ :=
  ∑ s : Spins n, ‖∑ a, z a * (u a).val (s, none) x‖ ^ 2

set_option maxHeartbeats 4500000 in
/-- The actual body-frame multipole expectation of a product vector is the
Coulomb coefficient integrated against the product of its fragment densities. -/
theorem bodyFrameMultipoleMatrixCoefficient_product_re
    {n : ℕ} {i j : Type*} [Fintype i] [Fintype j]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : i → ℂ) (w : j → ℂ) (e : Spatial) (k : Fin 6) :
    let U (ij : i × j) := u ij.1
    let V (ij : i × j) := v ij.2
    let zw (ij : i × j) := z ij.1 * w ij.2
    let K (p : Positions S.card × Positions (n - S.card)) :=
      bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun a => coulombMultipoleCoeff e a k) p
    (∀ s : Spins n, Integrable (fun p => (K p : ℂ) *
      conj (bodyFrameProductSumValue S U V zw s p) * bodyFrameProductSumValue S U V zw s p)) →
    Integrable (fun p => K p * (fragmentCoefficientDensity u z p.1 * fragmentCoefficientDensity v w p.2)) ∧
    (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U V zw zw e k).re =
      ∫ p, K p * (fragmentCoefficientDensity u z p.1 * fragmentCoefficientDensity v w p.2) := by
  intro U V zw K hInt
  let X := Positions S.card × Positions (n - S.card)
  let spin := electronicClusterSpinSplit S
  let A (s : Spins S.card) (x : Positions S.card) := ∑ a, z a * (u a).val (s, none) x
  let B (t : Spins (n - S.card)) (y : Positions (n - S.card)) := ∑ b, w b * (v b).val (t, none) y
  let ψ (s : Spins n) (p : X) := bodyFrameProductSumValue S U V zw s p
  have hψ (s : Spins n) (p : X) : ψ s p = A (spin s).1 p.1 * B (spin s).2 p.2 := by
    simp only [ψ, bodyFrameProductSumValue, Fintype.sum_prod_type, U, V, zw, A, B, spin]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr (show (Finset.univ : Finset i) = Finset.univ from rfl) fun a _ =>
      Finset.sum_congr (show (Finset.univ : Finset j) = Finset.univ from rfl) fun b _ => ?_
    ring
  have hSpin (p : X) : (∑ s, ‖ψ s p‖ ^ 2) =
      fragmentCoefficientDensity u z p.1 * fragmentCoefficientDensity v w p.2 := by
    rw [← spin.symm.sum_comp]
    simp only [hψ, spin.apply_symm_apply, norm_mul, mul_pow, Fintype.sum_prod_type]
    change (∑ s, ∑ t, ‖A s p.1‖ ^ 2 * ‖B t p.2‖ ^ 2) =
      (∑ s, ‖A s p.1‖ ^ 2) * (∑ t, ‖B t p.2‖ ^ 2)
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  let G (s : Spins n) (p : X) := (K p : ℂ) * conj (ψ s p) * ψ s p
  have hG (s : Spins n) (p : X) : (G s p).re = K p * ‖ψ s p‖ ^ 2 := by
    rw [show G s p = (K p : ℂ) * (conj (ψ s p) * ψ s p) from mul_assoc _ _ _,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hReal (s : Spins n) : Integrable (fun p : X => K p * ‖ψ s p‖ ^ 2) :=
    (hInt s).re.congr (Filter.Eventually.of_forall (hG s))
  have hDensity (p : X) : (∑ s, K p * ‖ψ s p‖ ^ 2) =
      K p * (fragmentCoefficientDensity u z p.1 * fragmentCoefficientDensity v w p.2) := by
    rw [← Finset.mul_sum, hSpin p]
  refine ⟨(integrable_finset_sum _ (fun s _ => hReal s)).congr
    (Filter.Eventually.of_forall hDensity), ?_⟩
  calc
    _ = ∑ s, (∫ p : X, G s p).re := by
      unfold bodyFrameMultipoleMatrixCoefficient
      exact Complex.re_sum Finset.univ (fun s => ∫ p : X, G s p)
    _ = ∑ s, ∫ p : X, K p * ‖ψ s p‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hi : Integrable (G s) := hInt s
      exact (integral_re hi).symm.trans (integral_congr_ae (Filter.Eventually.of_forall (hG s)))
    _ = _ := by
      rw [← integral_finset_sum _ (fun s _ => hReal s)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hDensity

/-- Integrating against two independent finite mixtures equals averaging the
pair integrals with the product weights. -/
theorem integral_independent_finite_mixture
    {X Y a b : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype a] [Fintype b]
    (μ : Measure (X × Y)) (K : X × Y → ℝ) (f : a → X → ℝ) (g : b → Y → ℝ)
    (α : a → ℝ) (β : b → ℝ)
    (h : ∀ i j, Integrable (fun p => K p * (f i p.1 * g j p.2)) μ) :
    (∫ p, K p * ((∑ i, α i * f i p.1) * (∑ j, β j * g j p.2)) ∂μ) =
      ∑ ij : a × b, (α ij.1 * β ij.2) * ∫ p, K p * (f ij.1 p.1 * g ij.2 p.2) ∂μ := by
  have hPoint (p : X × Y) :
      K p * ((∑ i, α i * f i p.1) * (∑ j, β j * g j p.2)) =
      ∑ ij : a × b, (α ij.1 * β ij.2) * (K p * (f ij.1 p.1 * g ij.2 p.2)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [show (fun p : X × Y => K p * ((∑ i, α i * f i p.1) * (∑ j, β j * g j p.2))) =
      (fun p => ∑ ij : a × b, (α ij.1 * β ij.2) * (K p * (f ij.1 p.1 * g ij.2 p.2))) from funext hPoint]
  rw [integral_finset_sum _ (fun ij _ => (h ij.1 ij.2).const_mul (α ij.1 * β ij.2))]
  simp only [integral_const_mul]

/-- The product coefficient of normalized fragment vectors is normalized. -/
theorem norm_productCoefficient {a b : Type*} [Fintype a] [Fintype b]
    (z : EuclideanSpace ℂ a) (w : EuclideanSpace ℂ b) :
    ‖WithLp.toLp 2 (fun ij : a × b => z ij.1 * w ij.2)‖ = ‖z‖ * ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  change (∑ ij : a × b, ‖z ij.1 * w ij.2‖ ^ 2) = ((∑ i, ‖z i‖ ^ 2) * (∑ j, ‖w j‖ ^ 2))
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [norm_mul, mul_pow, Finset.mul_sum]

set_option maxHeartbeats 6500000 in
/-- The actual averaged product-basis coefficients have zero third and
fourth inverse-radius terms when both mixed dipoles vanish. The fifth
inverse-radius coefficient is the pairing of the mixed quadrupole means. -/
theorem bodyFrameMultipoleMatrixCoefficient_mixedProduct_cancel_lower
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
    let C₁ p := f p • (∑ l, q l • coulombQuarticDipoleFactor e (x p l))
    let C₂ p := g p • (∑ l, r l • coulombQuarticDipoleFactor e (y p l))
    let K (k : Fin 6) (p : Positions S.card × Positions (n - S.card)) :=
      bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun d => coulombMultipoleCoeff e d k) p
    let pMix (k : Fin 6) := ∑ ab : a × b, (α ab.1 * β ab.2) *
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U V (zw ab) (zw ab) e k).re
    (∀ (ab : a × b) (k : Fin 6) (s : Spins n), Integrable (fun p => (K k p : ℂ) *
      conj (bodyFrameProductSumValue S U V (zw ab) s p) * bodyFrameProductSumValue S U V (zw ab) s p)) →
    Integrable d₁ → Integrable d₂ → Integrable Q₁ → Integrable Q₂ → Integrable C₁ → Integrable C₂ →
    (∫ p, d₁ p) = 0 → (∫ p, d₂ p) = 0 →
    pMix 2 = 0 ∧ pMix 3 = 0 ∧ pMix 4 = coulombQuadrupoleBilinear e (∫ p, Q₁ p) (∫ p, Q₂ p) := by
  intro U V zw q r x y f g d₁ d₂ Q₁ Q₂ C₁ C₂ K pMix hInt hd₁ hd₂ hQ₁ hQ₂ hC₁ hC₂ hz₁ hz₂
  have hP (ab : a × b) (k : Fin 6) :=
    bodyFrameMultipoleMatrixCoefficient_product_re m ν Z₁ Z₂ S u v (z ab.1) (w ab.2) e k (hInt ab k)
  have hEq (k : Fin 6) : pMix k =
      ∫ p : Positions S.card × Positions (n - S.card), K k p * (f p.1 * g p.2) := by
    symm
    calc
      _ = ∑ ab : a × b, (α ab.1 * β ab.2) * ∫ p, K k p *
        (fragmentCoefficientDensity u (z ab.1) p.1 * fragmentCoefficientDensity v (w ab.2) p.2) :=
          integral_independent_finite_mixture volume (K k)
            (fun h => fragmentCoefficientDensity u (z h)) (fun h => fragmentCoefficientDensity v (w h))
            α β (fun h l => (hP (h, l) k).1)
      _ = _ := Finset.sum_congr rfl fun ab _ => congrArg ((α ab.1 * β ab.2) * ·) (hP ab k).2.symm
  have hq : ∑ l, q l = 0 := by simp only [q, fragmentPointCharge_sum, hN₁, sub_self]
  have hr : ∑ l, r l = 0 := by simp only [r, fragmentPointCharge_sum, hN₂, sub_self]
  simp only [hEq]
  rw [Measure.volume_eq_prod]
  exact chargeCrossSum_integral_independent_mixed_orders q r x y f g e he hq hr
    hd₁ hd₂ hQ₁ hQ₂ hC₁ hC₂ hz₁ hz₂

end Isomerization
