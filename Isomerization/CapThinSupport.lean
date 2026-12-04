import Isomerization.Bridge
import Isomerization.Coulomb
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section
namespace Isomerization

/-- The supremum of a function over a closed exterior region. -/
def exteriorTailSup {E : Type*} [Norm E] (u : E → ℝ) (r : ℝ) : ℝ :=
  sSup (u '' {x | r ≤ ‖x‖})

private theorem integral_ball_le_support_volume_mul
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {u : E → ℝ} (hu : Measurable u)
    (x : E) (r M : ℝ) (hInt : IntegrableOn u (ball x r) μ) (hM : ∀ y ∈ ball x r, u y ≤ M) :
    (∫ y in ball x r, u y ∂μ) ≤ μ.real ({y | 0 < u y} ∩ ball x r) * M := by
  let S := {y | 0 < u y}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hu
  have hI : Integrable (S.indicator (fun _ => M)) (μ.restrict (ball x r)) := by
    rw [integrable_indicator_iff hS]
    refine integrableOn_const (ne_of_lt (measure_mono (subset_univ S) |>.trans_lt (by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact measure_ball_lt_top))) (by finiteness)
  calc
    (∫ y in ball x r, u y ∂μ) ≤ ∫ y in ball x r, S.indicator (fun _ => M) y ∂μ := by
      apply integral_mono_ae hInt hI
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      by_cases h : y ∈ S
      · rw [indicator_of_mem h]
        exact hM y hy
      · rw [indicator_of_notMem h]
        exact le_of_not_gt h
    _ = μ.real (S ∩ ball x r) * M := by
      rw [integral_indicator_const M hS, measureReal_def, Measure.restrict_apply hS, smul_eq_mul,
        measureReal_def]

/-- For a submean function bounded on the exterior, a volume fraction at
most `1/128` of the positive set gives a dyadic decay incompatible with a
positive `r⁻⁶` witness on every distant sphere. -/
theorem thinSupport_contradicts_sixthOrder_shellWitness
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
    (μ : Measure E) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (u : E → ℝ) (hu : Measurable u) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (hBound : BddAbove (u '' {x | R ≤ ‖x‖}))
    (hInt : ∀ x, 2 * R ≤ ‖x‖ → IntegrableOn u (ball x (‖x‖ / 2)) μ)
    (hSubmean : ∀ x, 2 * R ≤ ‖x‖ →
      μ.real (ball x (‖x‖ / 2)) * u x ≤ ∫ y in ball x (‖x‖ / 2), u y ∂μ)
    (hThin : ∀ x, 2 * R ≤ ‖x‖ →
      128 * μ.real ({y | 0 < u y} ∩ ball x (‖x‖ / 2)) ≤ μ.real (ball x (‖x‖ / 2)))
    (hWitness : ∀ r, R ≤ r → ∃ x, ‖x‖ = r ∧ κ / r ^ 6 ≤ u x) : False := by
  let r (k : ℕ) := R * (2 : ℝ) ^ k
  let M (k : ℕ) := exteriorTailSup u (r k)
  have hr (k : ℕ) : R ≤ r k :=
    le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num))
  have hrPos (k : ℕ) : 0 < r k := hR.trans_le (hr k)
  have hM (k : ℕ) (x : E) (hx : r k ≤ ‖x‖) : u x ≤ M k := by
    have hB : BddAbove (u '' {x | r k ≤ ‖x‖}) := hBound.mono (image_mono fun _ hy => (hr k).trans hy)
    have hx' : x ∈ {x | r k ≤ ‖x‖} := hx
    exact le_csSup hB (mem_image_of_mem u hx')
  have hLower (k : ℕ) : κ / (r k) ^ 6 ≤ M k := by
    obtain ⟨x, hx, hLower⟩ := hWitness (r k) (hr k)
    exact hLower.trans (hM k x hx.ge)
  have hMPos (k : ℕ) : 0 ≤ M k := (div_nonneg hκ.le (pow_nonneg (hrPos k).le _)).trans (hLower k)
  have hUpper (k : ℕ) : 128 * M (k + 1) ≤ M k := by
    have hTail : M (k + 1) ≤ M k / 128 := by
      have hNonempty : (u '' {x | r (k + 1) ≤ ‖x‖}).Nonempty := by
        obtain ⟨x, hx, _⟩ := hWitness (r (k + 1)) (hr (k + 1))
        have hx' : x ∈ {x | r (k + 1) ≤ ‖x‖} := hx.ge
        exact ⟨u x, mem_image_of_mem u hx'⟩
      apply csSup_le hNonempty
      rintro _ ⟨x, hx, rfl⟩
      change r (k + 1) ≤ ‖x‖ at hx
      have hRadius : r (k + 1) = 2 * r k := by simp [r, pow_succ]; ring
      have hxR : 2 * R ≤ ‖x‖ := (mul_le_mul_of_nonneg_left (hr k) (by norm_num)).trans (hRadius ▸ hx)
      have hPoint (y : E) (hy : y ∈ ball x (‖x‖ / 2)) : u y ≤ M k := by
        apply hM k y
        have hTriangle : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x - y) y
        have hy' : ‖x - y‖ < ‖x‖ / 2 := by
          simpa only [Metric.mem_ball, dist_comm y x, dist_eq_norm] using hy
        rw [hRadius] at hx
        linarith only [hTriangle, hy', hx]
      let B := ball x (‖x‖ / 2)
      have hVol : 0 < μ.real B := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (measure_ball_pos μ x (by linarith only [hxR, hR])).ne'
          measure_ball_lt_top.ne
      have hMean := (hSubmean x hxR).trans
        (integral_ball_le_support_volume_mul hu x (‖x‖ / 2) (M k) (hInt x hxR) hPoint)
      have hSmall : μ.real ({y | 0 < u y} ∩ B) ≤ μ.real B / 128 := by
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).mpr (by
          simpa only [B, mul_comm] using hThin x hxR)
      have hEst := hMean.trans (mul_le_mul_of_nonneg_right hSmall (hMPos k))
      have hRearrange : μ.real B * u x ≤ μ.real B * (M k / 128) := by
        calc
          _ ≤ μ.real B / 128 * M k := hEst
          _ = _ := by ring
      exact le_of_mul_le_mul_left hRearrange hVol
    exact by linarith only [(le_div_iff₀ (by norm_num : (0 : ℝ) < 128)).mp hTail]
  apply dyadicDecayContradictsSixthOrder M (κ / R ^ 6) (div_pos hκ (pow_pos hR _)) _ hUpper
  intro k
  have hExpand : (r k) ^ 6 = R ^ 6 * (64 : ℝ) ^ k := by
    simp only [r, mul_pow, ← pow_mul (2 : ℝ)]
    rw [Nat.mul_comm k 6, pow_mul]
    norm_num
  have hPow : 0 < (64 : ℝ) ^ k := pow_pos (by norm_num) _
  have hI := hLower k
  rw [hExpand, div_mul_eq_div_div] at hI
  exact (div_le_iff₀ hPow).mp hI |>.trans_eq (mul_comm _ _)

private theorem measure_eq_polar_product (μ : Measure Spatial) [μ.IsAddHaarMeasure]
    {S : Set Spatial} (hS : MeasurableSet S) :
    μ S = (μ.toSphere.prod (Measure.volumeIoiPow 2))
      {p : Metric.sphere (0 : Spatial) 1 × Ioi (0 : ℝ) | p.2.val • p.1.val ∈ S} := by
  let H := homeomorphUnitSphereProd Spatial
  let T := {p : Metric.sphere (0 : Spatial) 1 × Ioi (0 : ℝ) | p.2.val • p.1.val ∈ S}
  have hT : MeasurableSet T :=
    hS.preimage (by fun_prop : Measurable (fun p : Metric.sphere (0 : Spatial) 1 × Ioi (0 : ℝ) =>
      p.2.val • p.1.val))
  have hP : MeasurePreserving H (μ.comap Subtype.val) (μ.toSphere.prod (Measure.volumeIoiPow 2)) := by
    simpa only [H, Spatial, finrank_euclideanSpace_fin, show 3 - 1 = 2 by decide] using
      μ.measurePreserving_homeomorphUnitSphereProd
  have hPre : H ⁻¹' T = Subtype.val ⁻¹' S := by
    ext y
    change (H.symm (H y)).val ∈ S ↔ y.val ∈ S
    rw [Homeomorph.symm_apply_apply]
  change μ S = (μ.toSphere.prod (Measure.volumeIoiPow 2)) T
  rw [← hP.measure_preimage hT.nullMeasurableSet, hPre,
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : Spatial)).compl).comap_apply,
    Set.image_preimage_eq_inter_range, Subtype.range_coe]
  exact (measure_diff_null (measure_singleton (0 : Spatial))).symm

/-- Polar integration converts uniformly thin spherical sections to a
uniform volume fraction in a displaced ball of half the center radius.
The factor `27` compares the containing origin ball to the displaced ball. -/
theorem measure_inter_halfRadiusBall_le_angularFraction
    (μ : Measure Spatial) [μ.IsAddHaarMeasure] {S : Set Spatial} (hS : MeasurableSet S)
    (x : Spatial) (hx : 0 < ‖x‖) (δ : ℝ≥0∞)
    (hSphere : ∀ t : ℝ, ‖x‖ / 2 ≤ t → t < 3 * (‖x‖ / 2) →
      μ.toSphere {z : Metric.sphere (0 : Spatial) 1 | t • z.val ∈ S} ≤ δ * μ.toSphere univ) :
    μ (S ∩ ball x (‖x‖ / 2)) ≤ (27 : ℝ≥0∞) * δ * μ (ball x (‖x‖ / 2)) := by
  let ν := Measure.volumeIoiPow 2
  let r := ‖x‖ / 2
  let a : Ioi (0 : ℝ) := ⟨3 * r, show 0 < 3 * r from mul_pos (by norm_num) (half_pos hx)⟩
  let f (p : Metric.sphere (0 : Spatial) 1 × Ioi (0 : ℝ)) : Spatial := p.2.val • p.1.val
  let T := f ⁻¹' (S ∩ ball x r)
  have hf : Measurable f := by unfold f; fun_prop
  have hT : MeasurableSet T := (hS.inter measurableSet_ball).preimage hf
  have hNorm (p : Metric.sphere (0 : Spatial) 1 × Ioi (0 : ℝ)) : ‖f p‖ = p.2.val := by
    have hUnit : ‖p.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.property
    simp only [f, norm_smul, Real.norm_of_nonneg p.2.property.le, hUnit, mul_one]
  have hRange (p : Metric.sphere (0 : Spatial) 1 × Ioi (0 : ℝ)) (hp : p ∈ T) :
      r ≤ p.2.val ∧ p.2 ∈ Iio a := by
    have hb : ‖f p - x‖ < r := by
      have h : f p ∈ ball x r := hp.2
      simpa only [Metric.mem_ball, dist_eq_norm] using h
    have h₁ : ‖f p‖ ≤ ‖f p - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f p - x) x
    have h₂ : ‖x‖ ≤ ‖f p - x‖ + ‖f p‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (x - f p) (f p)
    rw [hNorm p] at h₁ h₂
    change r ≤ p.2.val ∧ p.2.val < 3 * r
    dsimp [r] at hb ⊢
    constructor <;> linarith only [hb, h₁, h₂]
  have hRadial : μ (ball (0 : Spatial) (3 * r)) = μ.toSphere univ * ν (Iio a) := by
    rw [measure_eq_polar_product μ measurableSet_ball]
    change (μ.toSphere.prod ν) (f ⁻¹' ball 0 (3 * r)) = _
    have hEq : f ⁻¹' ball 0 (3 * r) = univ ×ˢ Iio a := by
      ext p
      simp only [mem_preimage, mem_ball, dist_zero_right, hNorm, mem_prod, mem_univ, true_and, mem_Iio]
      rfl
    rw [hEq, Measure.prod_prod]
  have hEst : (μ.toSphere.prod ν) T ≤ δ * μ.toSphere univ * ν (Iio a) := by
    rw [Measure.prod_apply_symm hT, ← setLIntegral_const, ← lintegral_indicator measurableSet_Iio]
    apply lintegral_mono
    intro t
    change μ.toSphere ((fun z => (z, t)) ⁻¹' T) ≤ _
    by_cases ht : r ≤ t.val ∧ t ∈ Iio a
    · rw [indicator_of_mem ht.2]
      calc
        _ ≤ μ.toSphere {z : Metric.sphere (0 : Spatial) 1 | t.val • z.val ∈ S} :=
          measure_mono fun z hz => hz.1
        _ ≤ _ := hSphere t.val ht.1 ht.2
    · have hEmpty : (fun z : Metric.sphere (0 : Spatial) 1 => (z, t)) ⁻¹' T = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz => ht (hRange (z, t) hz)
      rw [hEmpty, measure_empty]
      exact zero_le _
  change μ (S ∩ ball x r) ≤ _
  rw [measure_eq_polar_product μ (hS.inter measurableSet_ball)]
  change (μ.toSphere.prod ν) T ≤ _
  calc
    _ ≤ δ * μ.toSphere univ * ν (Iio a) := hEst
    _ = δ * μ (ball (0 : Spatial) (3 * r)) := by rw [mul_assoc, ← hRadial]
    _ = _ := by
      rw [μ.addHaar_ball_mul_of_pos 0 (by norm_num : 0 < (3 : ℝ)) r,
        ← μ.addHaar_ball_center x r]
      simp only [Spatial, finrank_euclideanSpace_fin]
      norm_num
      rw [← mul_assoc, mul_comm δ (27 : ℝ≥0∞)]

/-- A sufficiently small angular fraction on all distant spheres rules out
sixth-order shell witnesses for a bounded exterior submean function. -/
theorem angularThinSupport_contradicts_sixthOrder_shellWitness
    (μ : Measure Spatial) [μ.IsAddHaarMeasure]
    (u : Spatial → ℝ) (hu : Measurable u) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (hBound : BddAbove (u '' {x | R ≤ ‖x‖}))
    (hInt : ∀ x, 2 * R ≤ ‖x‖ → IntegrableOn u (ball x (‖x‖ / 2)) μ)
    (hSubmean : ∀ x, 2 * R ≤ ‖x‖ →
      μ.real (ball x (‖x‖ / 2)) * u x ≤ ∫ y in ball x (‖x‖ / 2), u y ∂μ)
    (hAngular : ∀ r, R ≤ r →
      μ.toSphere {z : Metric.sphere (0 : Spatial) 1 | 0 < u (r • z.val)} ≤
        ENNReal.ofReal (1 / (128 * 27)) * μ.toSphere univ)
    (hWitness : ∀ r, R ≤ r → ∃ x, ‖x‖ = r ∧ κ / r ^ 6 ≤ u x) : False := by
  refine thinSupport_contradicts_sixthOrder_shellWitness μ u hu R κ hR hκ hBound hInt hSubmean ?_ hWitness
  intro x hx
  have hxPos : 0 < ‖x‖ := (by linarith only [hR] : 0 < 2 * R).trans_le hx
  let S := {y | 0 < u y}
  have hVol := measure_inter_halfRadiusBall_le_angularFraction μ
    (S := S) (measurableSet_lt measurable_const hu) x hxPos (ENNReal.ofReal (1 / (128 * 27)))
    (fun t h₁ _ => hAngular t (by linarith only [hx, h₁]))
  have hFinite : (27 : ℝ≥0∞) * ENNReal.ofReal (1 / (128 * 27)) * μ (ball x (‖x‖ / 2)) ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) measure_ball_lt_top).ne
  have hReal := ENNReal.toReal_mono hFinite hVol
  have hC : 0 ≤ (1 / (128 * 27) : ℝ) := by norm_num
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hC,
    ← measureReal_def] at hReal
  linarith only [hReal]

/-- A measurable function with null zero set has arbitrarily small absolute
sublevel sets under a finite measure. -/
theorem exists_absLevelSet_measure_lt_of_zeroSet_null
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (f : A → ℝ) (hf : Measurable f) (hZero : μ {z | f z = 0} = 0)
    (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ μ {z | |f z| ≤ ε} < δ := by
  let T (n : ℕ) := {z | |f z| ≤ 1 / ((n : ℝ) + 1)}
  have hMono : Antitone T := by
    intro m n hmn z hz
    change |f z| ≤ 1 / ((n : ℝ) + 1) at hz
    change |f z| ≤ 1 / ((m : ℝ) + 1)
    exact hz.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hInter : (⋂ n, T n) = {z | f z = 0} := by
    ext z
    simp only [mem_iInter, T, mem_setOf_eq]
    constructor
    · intro h
      by_contra hz
      have hAbs : 0 < |f z| := abs_pos.mpr hz
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |f z|)
      have hBig := (div_lt_iff₀ hAbs).mp hn
      have hSmall := (le_div_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mp (h n)
      nlinarith only [hBig, hSmall, hAbs]
    · intro hz n
      simp only [hz, abs_zero]
      positivity
  have hMeas : Measurable (fun z => |f z|) := continuous_abs.measurable.comp hf
  have hI : (⨅ n, μ (T n)) = 0 := by
    rw [← hMono.measure_iInter (fun n => (measurableSet_le hMeas measurable_const).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩, hInter, hZero]
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp (hI.symm ▸ hδ)
  exact ⟨1 / ((n : ℝ) + 1), by positivity, hn⟩

/-- If the positive support on distant spheres is confined to arbitrarily
small neighborhoods of the zeros of a null-zero-set angular profile, then
the exterior submean inequality rules out a persistent sixth-order witness. -/
theorem shrinkingAngularSupport_contradicts_sixthOrder_shellWitness
    (μ : Measure Spatial) [μ.IsAddHaarMeasure]
    (u : Spatial → ℝ) (hu : Measurable u) (R₀ κ : ℝ) (hR₀ : 0 < R₀) (hκ : 0 < κ)
    (hBound : BddAbove (u '' {x | R₀ ≤ ‖x‖}))
    (hInt : ∀ x, 2 * R₀ ≤ ‖x‖ → IntegrableOn u (ball x (‖x‖ / 2)) μ)
    (hSubmean : ∀ x, 2 * R₀ ≤ ‖x‖ →
      μ.real (ball x (‖x‖ / 2)) * u x ≤ ∫ y in ball x (‖x‖ / 2), u y ∂μ)
    (F : Metric.sphere (0 : Spatial) 1 → ℝ) (hF : Measurable F)
    (hZero : μ.toSphere {z | F z = 0} = 0)
    (hConfinement : ∀ ε : ℝ, 0 < ε → ∃ R, R₀ ≤ R ∧ ∀ r, R ≤ r → ∀ z,
      0 < u (r • z.val) → |F z| ≤ ε)
    (hWitness : ∀ r, R₀ ≤ r → ∃ x, ‖x‖ = r ∧ κ / r ^ 6 ≤ u x) : False := by
  let δ := ENNReal.ofReal (1 / (128 * 27)) * μ.toSphere univ
  have hδ : 0 < δ := ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num)))
    (Measure.measure_univ_ne_zero.mpr μ.toSphere_ne_zero)
  obtain ⟨ε, hε, hSmall⟩ := exists_absLevelSet_measure_lt_of_zeroSet_null μ.toSphere F hF hZero δ hδ
  obtain ⟨R, hR, hRSupport⟩ := hConfinement ε hε
  refine angularThinSupport_contradicts_sixthOrder_shellWitness μ u hu R κ (hR₀.trans_le hR) hκ
    (hBound.mono (image_mono fun _ hx => hR.trans hx)) (fun x hx => hInt x (by linarith only [hR, hx]))
    (fun x hx => hSubmean x (by linarith only [hR, hx])) ?_ (fun r hr => hWitness r (hR.trans hr))
  intro r hr
  exact (measure_mono (fun z hz => hRSupport r hr z hz)).trans hSmall.le

end Isomerization
