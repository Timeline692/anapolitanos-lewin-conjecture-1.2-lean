import Isomerization.IndependentMixedChargeMoments
import Isomerization.AssignmentNeutralMixedFifth

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

set_option maxHeartbeats 3500000 in
/-- A finite mixture of fragment ground-state densities integrates every
continuous observable of polynomial growth. -/
theorem integrable_mixedFragmentCoefficientDensity_smul_of_ground
    {n : ℕ} {ι κ E : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Molecule) (Y : Configuration m) (hn : 0 < n) (hNe : n ≤ m.electrons)
    (u : ι → sobolevGraphClosure n) (hu : ∀ i, IsClosedFragmentGroundMinimizer m Y n (u i))
    (z : κ → ι → ℂ) (α : κ → ℝ)
    (K : Positions n → E) (hK : Continuous K) {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hGrowth : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :
    Integrable (fun p => (∑ a, α a * fragmentCoefficientDensity u (z a) p) • K p) := by
  let f (a : κ) (s : Spins n) (i : ι) (p : Positions n) := z a i * (u i).val (s, none) p
  let g (a : κ) (s : Spins n) (i j : ι) (p : Positions n) := (conj (f a s i p) * f a s j p).re
  have hTerm (a : κ) (s : Spins n) (i j : ι) : Integrable (fun p => g a s i j p • K p) :=
    (integrable_ground_weighted_multipole m Y hn hNe _ _ (hu i) (hu j) s (z a i) (z a j)
      K hK hC d hGrowth).1
  have hPure (a : κ) : Integrable (fun p => fragmentCoefficientDensity u (z a) p • K p) := by
    have hSum : Integrable (fun p => ∑ s, ∑ i, ∑ j, g a s i j p • K p) :=
      integrable_finset_sum _ fun s _ => integrable_finset_sum _ fun i _ =>
        integrable_finset_sum _ fun j _ => hTerm a s i j
    refine hSum.congr (Filter.Eventually.of_forall fun p => ?_)
    have hNorm (s : Spins n) : ‖∑ i, f a s i p‖ ^ 2 = ∑ i, ∑ j, g a s i j p := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, Complex.re_sum, g]
    simp only [fragmentCoefficientDensity, ← Finset.sum_smul, ← hNorm, f]
  have hMixed : Integrable (fun p => ∑ a, α a • (fragmentCoefficientDensity u (z a) p • K p)) :=
    integrable_finset_sum _ fun a _ => (hPure a).fun_smul (α a)
  exact hMixed.congr (Filter.Eventually.of_forall fun p => by
    simp only [smul_smul, Finset.sum_smul])

/-- Independent probability weights put the averaged coefficient vector in
the convex hull of the pure pair vectors. -/
theorem independent_mixture_mem_convexHull
    {a b E : Type*} [Fintype a] [Fintype b] [AddCommGroup E] [Module ℝ E]
    (p : a × b → E) (α : a → ℝ) (β : b → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j)
    (hα₁ : ∑ i, α i = 1) (hβ₁ : ∑ j, β j = 1) :
    (∑ ij : a × b, (α ij.1 * β ij.2) • p ij) ∈ convexHull ℝ (Set.range p) := by
  refine mem_convexHull_of_exists_fintype (fun ij => α ij.1 * β ij.2) p
    (fun ij => mul_nonneg (hα ij.1) (hβ ij.2)) ?_ (fun ij => Set.mem_range_self ij) rfl
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hβ₁, mul_one, hα₁]

set_option maxHeartbeats 8500000 in
/-- A product of two finite ground-state mixtures with zero mean dipoles gives
the true-energy upper bound by their mixed quadrupole pairing. The constant M
bounds the sixth permanent coefficient on all pure product vectors. -/
theorem AssignmentNeutralExpansionBound.fixed_mixed_product_upper_scaled_fifth
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)} :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (h₁ : S.card = (nuclearFragment m ν false).electrons)
      (h₂ : n - S.card = (nuclearFragment m ν true).electrons)
      (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card)),
    let U (ij : i × j) := u ij.1
    let V (ij : i × j) := v ij.2
    ∀ {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : i × j => ℂ) → ℂ}
      {C r₀ M : ℝ},
      AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ U V D (fun Y _ _ => groundEnergy m Y) C r₀ →
      AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁.le h₂.le U V D →
      0 < S.card → 0 < n - S.card →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i)) →
      (∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j)) →
      ∀ (Y : Configuration m) (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ),
      r₀ ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      ∀ (z : a → EuclideanSpace ℂ i) (w : b → EuclideanSpace ℂ j) (α : a → ℝ) (β : b → ℝ),
      (∀ a, ‖z a‖ = 1) → (∀ b, ‖w b‖ = 1) →
      (∀ a, 0 ≤ α a) → (∀ b, 0 ≤ β b) → (∑ a, α a) = 1 → (∑ b, β b) = 1 →
      let zw (ab : a × b) (ij : i × j) := z ab.1 ij.1 * w ab.2 ij.2
      let p (ab : a × b) (k : Fin 6) :=
        (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S U V (zw ab) (zw ab) e.val k).re
      let f (x : Positions S.card) := ∑ a, α a * fragmentCoefficientDensity u (fun i => z a i) x
      let g (y : Positions (n - S.card)) := ∑ b, β b * fragmentCoefficientDensity v (fun i => w b i) y
      (∀ ab, p ab 5 ≤ M) →
      (∫ x, f x • bodyFrameChargeDipole m ν false Z₁ x) = 0 →
      (∫ y, g y • bodyFrameChargeDipole m ν true Z₂ y) = 0 →
      r ^ 5 * (groundEnergy m Y -
        fullProductGroundEnergy (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ S) ≤
        coulombQuadrupoleBilinear e.val
          (∫ x, f x • bodyFrameChargeQuadrupole m ν false Z₁ x)
          (∫ y, g y • bodyFrameChargeQuadrupole m ν true Z₂ y) + (M + C) / r := by
  intro S h₁ h₂ u v U V D C r₀ M hBound hD hn₁ hn₂ hu hv Y c e r hr hSep hY₁ hY₂
    z w α β hz hw hα hβ hα₁ hβ₁ zw p f g hM hDip₁ hDip₂
  let X := Positions S.card
  let Y₀ := Positions (n - S.card)
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let E₀ := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  let vpair (ab : a × b) : EuclideanSpace ℂ (i × j) := WithLp.toLp 2 (zw ab)
  have hNorm (ab : a × b) : ‖vpair ab‖ = 1 := by
    simpa only [hz ab.1, hw ab.2, one_mul] using norm_productCoefficient (z ab.1) (w ab.2)
  have hU (ij : i × j) : IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (U ij) := hu ij.1
  have hV (ij : i × j) : IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (V ij) := hv ij.2
  have hLeft {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : X → E) (d : ℕ)
      (hK : Continuous K ∧ ∃ C ≥ 0, ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :
      Integrable (fun x => f x • K x) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := hK
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₁ Z₁ hn₁ h₁.le u hu
      (fun a i => z a i) α K hCont hB d hGrowth
  have hRight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Y₀ → E) (d : ℕ)
      (hK : Continuous K ∧ ∃ C ≥ 0, ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :
      Integrable (fun x => g x • K x) := by
    obtain ⟨hCont, B, hB, hGrowth⟩ := hK
    exact integrable_mixedFragmentCoefficientDensity_smul_of_ground m₂ Z₂ hn₂ h₂.le v hv
      (fun b j => w b j) β K hCont hB d hGrowth
  have hLeftC := hLeft _ 3 (continuous_and_polynomialGrowth_bodyFrameQuarticFactor
    m ν false Z₁ S.card 1 e.val e.property)
  have hRightC := hRight _ 3 (continuous_and_polynomialGrowth_bodyFrameQuarticFactor
    m ν true Z₂ (n - S.card) 1 e.val e.property)
  have hCancel := bodyFrameMultipoleMatrixCoefficient_mixedProduct_cancel_lower m ν Z₁ Z₂ S u v
    (fun a i => z a i) (fun b j => w b j) α β e.val e.property h₁ h₂
    (fun ab k s =>
      integrable_bodyFrameMultipoleMatrixCoefficient_ground m Y ν Z₁ Z₂ c hY₁ hY₂ σ
        e.val e.property.le U V hn₁ hn₂ h₁.le h₂.le hU hV
        (vpair ab) (vpair ab) (hNorm ab).le (hNorm ab).le s k)
    (hLeft _ 1 (continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z₁ S.card))
    (hRight _ 1 (continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z₂ (n - S.card)))
    (hLeft _ 2 (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z₁ S.card))
    (hRight _ 2 (continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z₂ (n - S.card)))
    (by simpa only [SpatialSO3.toIsometry_one, LinearIsometryEquiv.coe_one, id_eq] using hLeftC)
    (by simpa only [SpatialSO3.toIsometry_one, LinearIsometryEquiv.coe_one, id_eq] using hRightC)
    hDip₁ hDip₂
  let pp (ab : a × b) : Fin 3 → ℝ := ![p ab 2, p ab 3, p ab 4]
  let avg := ∑ ab : a × b, (α ab.1 * β ab.2) • pp ab
  have hAvg := independent_mixture_mem_convexHull pp α β hα hβ hα₁ hβ₁
  have hPure (t : Fin 3 → ℝ) (ht : t ∈ Set.range pp) :
      r ^ 5 * (groundEnergy m Y - E₀) ≤ t 0 * r ^ 2 + t 1 * r + t 2 + (M + C) / r := by
    obtain ⟨ab, rfl⟩ := ht
    exact hBound.fixed_unit_rayleigh_upper_scaled_fifth_all_coefficients hD hn₁ hn₂ hU hV
      Y c e r hr hSep hY₁ hY₂ (vpair ab) (hNorm ab) (hM ab)
  have hFinal := le_mixed_fifth_after_cancellation r (r ^ 5 * (groundEnergy m Y - E₀)) (M + C)
    hAvg hPure
  change (∑ ab : a × b, (α ab.1 * β ab.2) * p ab 2) = 0 ∧
    (∑ ab : a × b, (α ab.1 * β ab.2) * p ab 3) = 0 ∧
    (∑ ab : a × b, (α ab.1 * β ab.2) * p ab 4) = _ at hCancel
  have hAvg₀ : avg 0 = 0 := by
    simpa only [avg, pp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hCancel.1
  have hAvg₁ : avg 1 = 0 := by
    simpa only [avg, pp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hCancel.2.1
  have hAvg₂ : avg 2 = coulombQuadrupoleBilinear e.val
      (∫ x, f x • bodyFrameChargeQuadrupole m ν false Z₁ x)
      (∫ y, g y • bodyFrameChargeQuadrupole m ν true Z₂ y) := by
    simpa only [avg, pp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hCancel.2.2
  have hFinal' : r ^ 5 * (groundEnergy m Y - E₀) ≤ avg 2 + (M + C) / r := hFinal hAvg₀ hAvg₁
  rwa [hAvg₂] at hFinal'

end Isomerization
