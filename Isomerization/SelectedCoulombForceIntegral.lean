import Isomerization.LabelledCoulombForceCancellation
import Isomerization.PhysicalLabelledOverlapCutoff

open Filter MeasureTheory Metric Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- Every translated vertex of the nonzero overlap is in the same
labelled cutoff box. -/
theorem finiteTranslateOverlap_nonzero_vertex_in_labelledBox {n : ℕ}
    (T : Finset (Positions n)) (hT : T.Nonempty) {L : ℝ} (hL : 0 < L)
    (c : Positions n) (b : Positions n → ℝ) (hb : ∀ x, 0 ≤ b x)
    {x s : Positions n} (hs : s ∈ T)
    (hx : finiteTranslateOverlap T hT (fun z => labelledPhysicalOverlapCutoff L c z * b z) x ≠ 0) :
    ∀ i, dist ((x + s) i) (c i) ≤ 2 * L := by
  let a (z : Positions n) := labelledPhysicalOverlapCutoff L c z * b z
  let d := finiteTranslateOverlap T hT a
  have hd₀ : 0 ≤ d x := Finset.le_inf' _ _ fun s _ =>
    mul_nonneg (labelledPhysicalOverlapCutoff_unit_interval L c (x + s)).1 (hb (x + s))
  have hda : d x ≤ a (x + s) := Finset.inf'_le (fun s => a (x + s)) hs
  have hCut : labelledPhysicalOverlapCutoff L c (x + s) ≠ 0 := by
    intro hc
    apply hx
    change d x = 0
    apply le_antisymm _ hd₀
    change d x ≤ labelledPhysicalOverlapCutoff L c (x + s) * b (x + s) at hda
    rwa [hc, zero_mul] at hda
  intro i
  have hi : ballPartition L (c i) false ((x + s) i) ≠ 0 :=
    fun h => hCut (Finset.prod_eq_zero (Finset.mem_univ i) h)
  exact (mem_ball.mp (ballPartition_inside_support hL (c i) hi)).le

theorem finiteTranslateOverlap_nonzero_in_labelledBox {n : ℕ}
    (T : Finset (Positions n)) (hT : 0 ∈ T) {L : ℝ} (hL : 0 < L)
    (c : Positions n) (b : Positions n → ℝ) (hb : ∀ x, 0 ≤ b x)
    {x : Positions n}
    (hx : finiteTranslateOverlap T ⟨0, hT⟩ (fun z => labelledPhysicalOverlapCutoff L c z * b z) x ≠ 0) :
    ∀ i, dist (x i) (c i) ≤ 2 * L := by
  simpa only [add_zero] using finiteTranslateOverlap_nonzero_vertex_in_labelledBox T ⟨0, hT⟩ hL c b hb hT hx

theorem integrable_finiteTranslateOverlap_sq_of_labelledCutoff {n : ℕ}
    (T : Finset (Positions n)) (hT : 0 ∈ T) (L : ℝ)
    (c : Positions n) (b : Positions n → ℝ) (hb₀ : ∀ x, 0 ≤ b x)
    (hbM : Measurable b) (hb : Integrable (fun x => b x ^ 2)) :
    Integrable (fun x => finiteTranslateOverlap T ⟨0, hT⟩
      (fun z => labelledPhysicalOverlapCutoff L c z * b z) x ^ 2) := by
  let a (z : Positions n) := labelledPhysicalOverlapCutoff L c z * b z
  let d := finiteTranslateOverlap T ⟨0, hT⟩ a
  have hdM : Measurable d := measurable_finiteTranslateOverlap T ⟨0, hT⟩ a
    ((contDiff_labelledPhysicalOverlapCutoff L c).continuous.measurable.mul hbM)
  refine hb.mono' (hdM.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have hd₀ : 0 ≤ d x := Finset.le_inf' _ _ fun s _ =>
    mul_nonneg (labelledPhysicalOverlapCutoff_unit_interval L c (x + s)).1 (hb₀ (x + s))
  have hda : d x ≤ a x := by simpa only [add_zero] using Finset.inf'_le (fun s => a (x + s)) hT
  have hab : a x ≤ b x := mul_le_of_le_one_left (hb₀ x) (labelledPhysicalOverlapCutoff_unit_interval L c x).2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ hd₀ (hb₀ x)).2 (hda.trans hab)

private theorem measurable_radialCoulombForce (e : Spatial) : Measurable (radialCoulombForce e) := by
  change Measurable (fun x : Spatial => -⟪e, x⟫_ℝ * ‖x‖ ^ (-3 : ℤ))
  simp only [zpow_neg, Int.reduceNeg]
  exact ((continuous_inner.measurable.comp (measurable_const.prodMk measurable_id)).neg).mul
    ((measurable_id.norm.pow_const 3).inv)

private theorem norm_radialCoulombForce_le_of_near_ray (e : Spatial) (he : ‖e‖ = 1)
    {r : ℝ} (hr : 0 < r) {w : Spatial} (hw : ‖w‖ ≤ r / 100) :
    ‖radialCoulombForce e (r • e + w)‖ ≤ (2 * r) * ((r / 2) ^ 3)⁻¹ := by
  have hCenter : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
  have hLo : r / 2 ≤ ‖r • e + w‖ := by
    have h := norm_sub_le (r • e + w) w
    rw [add_sub_cancel_right, hCenter] at h
    linarith
  have hHi : ‖r • e + w‖ ≤ 2 * r := by
    have h := norm_add_le (r • e) w
    rw [hCenter] at h
    linarith
  have hInner := abs_real_inner_le_norm e (r • e + w)
  rw [he, one_mul] at hInner
  rw [Real.norm_eq_abs, radialCoulombForce, abs_mul, abs_neg, zpow_neg, zpow_ofNat,
    abs_inv, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  exact mul_le_mul (hInner.trans hHi)
    ((inv_le_inv₀ (pow_pos ((half_pos hr).trans_le hLo) 3) (pow_pos (half_pos hr) 3)).2
      (pow_le_pow_left₀ (half_pos hr).le hLo 3))
    (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3)) (by positivity)

private theorem integrable_and_integral_sq_mul_lower_of_support_bounds
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (d G : X → ℝ) {C β : ℝ}
    (hd : Integrable (fun z => d z ^ 2) μ) (hG : Measurable G)
    (hBound : ∀ᵐ z ∂μ, d z ≠ 0 → ‖G z‖ ≤ C ∧ β ≤ G z) :
    Integrable (fun z => d z ^ 2 * G z) μ ∧
      (∫ z, d z ^ 2 ∂μ) * β ≤ ∫ z, d z ^ 2 * G z ∂μ := by
  have hI : Integrable (fun z => d z ^ 2 * G z) μ := by
    refine (hd.const_mul C).mono' (hd.aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
    filter_upwards [hBound] with z hz
    by_cases hdz : d z = 0
    · simp [hdz]
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hz hdz).1 (sq_nonneg _)
  refine ⟨hI, ?_⟩
  rw [← integral_mul_const]
  apply integral_mono_ae (hd.mul_const β) hI
  filter_upwards [hBound] with z hz
  by_cases hdz : d z = 0
  · simp [hdz]
  exact mul_le_mul_of_nonneg_left (hz hdz).2 (sq_nonneg _)

section BodyFrame

variable (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))

/-- The signed four-point force difference in the two selected electron labels. -/
def bodyFrameElectronForceMixedDifference (e c : Spatial) (ℓ : ℝ) {a b : ℕ}
    (x : Positions a) (y : Positions b) (i : Fin a) (j : Fin b) : ℝ :=
  bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c (shiftLabelledCharge x i (ℓ • e)) (shiftLabelledCharge y j (ℓ • e)) -
    bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c x (shiftLabelledCharge y j (ℓ • e)) -
    bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c (shiftLabelledCharge x i (ℓ • e)) y +
    bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c x y

/-- The signed first force difference when the moving fragment is empty. -/
def bodyFrameEmptyRightForceFirstDifference (e c : Spatial) (ℓ : ℝ) {a : ℕ}
    (x : Positions a) (y : Positions 0) (i : Fin a) : ℝ :=
  bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c (shiftLabelledCharge x i (ℓ • e)) y -
    bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c x y

/-- On the overlap support, the four-point difference has the repulsive
selected-pair sign. Integrating retains the mass lower bound and the
uniform order-four coefficient. -/
theorem bodyFrameElectronForceMixedDifference_weighted_integral_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : ℕ}
    (e : Spatial) (he : ‖e‖ = 1) {r ℓ L p : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ)
    (x : X → Positions a) (y : X → Positions b) (i : Fin a) (j : Fin b) (d : X → ℝ)
    (hx : Measurable (fun z => x z i)) (hy : Measurable (fun z => y z j))
    (hd : Integrable (fun z => d z ^ 2) μ) (hMass : p / 2 ≤ ∫ z, d z ^ 2 ∂μ)
    (hBox : ∀ᵐ z ∂μ, d z ≠ 0 → ‖x z i‖ ≤ 2 * L ∧ ‖y z j‖ ≤ 2 * L)
    (hScale : 4 * L + 3 * ℓ ≤ r / 100) :
    let Δ (z : X) := bodyFrameElectronForceMixedDifference m ν Z₁ Z₂ e (r • e) ℓ (x z) (y z) i j
    Integrable (fun z => d z ^ 2 * Δ z) μ ∧
      (3 * p / 2) * ℓ ^ 2 * r ^ (-4 : ℤ) ≤ ∫ z, d z ^ 2 * Δ z ∂μ := by
  intro Δ
  let w (z : X) := y z j - x z i
  let F (v : Spatial) := radialCoulombForce e (r • e + v)
  let B := (2 * r) * ((r / 2) ^ 3)⁻¹
  let β := 3 * ℓ * ℓ * r ^ (-4 : ℤ)
  have hEq (z : X) : Δ z = F (w z) - F (w z + ℓ • e) - F (w z - ℓ • e) + F (w z) := by
    unfold Δ bodyFrameElectronForceMixedDifference
    rw [bodyFrameCoulombCrossForce_electron_mixed_eq]
    simp only [F, w]
    rw [show r • e + (y z j + ℓ • e - (x z i + ℓ • e)) = r • e + (y z j - x z i) by abel,
      show r • e + (y z j + ℓ • e - x z i) = r • e + (y z j - x z i + ℓ • e) by abel,
      show r • e + (y z j - (x z i + ℓ • e)) = r • e + (y z j - x z i - ℓ • e) by abel]
  have hF : Measurable F :=
    (measurable_radialCoulombForce e).comp (measurable_const.add measurable_id)
  have hw : Measurable w := hy.sub hx
  have hΔ : Measurable Δ := by
    rw [funext hEq]
    exact (((hF.comp hw).sub (hF.comp (hw.add measurable_const))).sub
      (hF.comp (hw.sub measurable_const))).add (hF.comp hw)
  have hB : ∀ᵐ z ∂μ, d z ≠ 0 → ‖Δ z‖ ≤ 4 * B ∧ β ≤ Δ z := by
    filter_upwards [hBox] with z hz
    intro hdz
    obtain ⟨hxi, hyj⟩ := hz hdz
    have hDiff : ‖w z‖ + ℓ + 2 * ℓ ≤ r / 100 := by
      have h := norm_sub_le (y z j) (x z i)
      change ‖w z‖ ≤ ‖y z j‖ + ‖x z i‖ at h
      linarith
    have hℓnorm : ‖ℓ • e‖ = ℓ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ, he, mul_one]
    have hBound₀ : ‖F (w z)‖ ≤ B :=
      norm_radialCoulombForce_le_of_near_ray e he hr (by linarith)
    have hBoundPlus : ‖F (w z + ℓ • e)‖ ≤ B := by
      apply norm_radialCoulombForce_le_of_near_ray e he hr
      have h := norm_add_le (w z) (ℓ • e)
      rw [hℓnorm] at h
      linarith
    have hBoundMinus : ‖F (w z - ℓ • e)‖ ≤ B := by
      apply norm_radialCoulombForce_le_of_near_ray e he hr
      have h := norm_sub_le (w z) (ℓ • e)
      rw [hℓnorm] at h
      linarith
    refine ⟨?_, bodyFrameCoulombCrossForce_electron_mixed_lower m ν Z₁ Z₂ e he
      (x z) (y z) i j hr hℓ hℓ hDiff⟩
    rw [hEq]
    exact (norm_add_le _ _).trans ((add_le_add_right (norm_sub_le _ _) _).trans
      ((add_le_add_right (add_le_add_right (norm_sub_le _ _) _) _).trans (by linarith)))
  obtain ⟨hI, hLower⟩ := integrable_and_integral_sq_mul_lower_of_support_bounds d Δ hd hΔ hB
  refine ⟨hI, ?_⟩
  calc
    _ = (p / 2) * β := by dsimp only [β]; ring
    _ ≤ (∫ z, d z ^ 2 ∂μ) * β := mul_le_mul_of_nonneg_right hMass (by dsimp only [β]; positivity)
    _ ≤ _ := hLower

/-- With only the fixed-side electron present, the signed force difference
integrates to the total charge of the empty fragment times the
order-three coefficient and the overlap mass. -/
theorem bodyFrameEmptyRightForceFirstDifference_weighted_integral_lower
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : ℕ}
    (e : Spatial) (he : ‖e‖ = 1) {r ℓ L H p : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ)
    (x : X → Positions a) (y : X → Positions 0) (i : Fin a) (d : X → ℝ)
    (hx : Measurable (fun z => x z i)) (hd : Integrable (fun z => d z ^ 2) μ)
    (hMass : p / 2 ≤ ∫ z, d z ^ 2 ∂μ)
    (hBox : ∀ᵐ z ∂μ, d z ≠ 0 → ‖x z i‖ ≤ 2 * L) (hNuc : ∀ j, ‖Z₂.val j‖ ≤ H)
    (hScale : H + 2 * L + 2 * ℓ ≤ r / 100) :
    let Z := ∑ j : Fin (nuclearFragment m ν true).nuclei, ((nuclearFragment m ν true).charge j : ℝ)
    let Δ (z : X) := bodyFrameEmptyRightForceFirstDifference m ν Z₁ Z₂ e (r • e) ℓ (x z) (y z) i
    Integrable (fun z => d z ^ 2 * Δ z) μ ∧
      (p / 2) * Z * ℓ * r ^ (-3 : ℤ) ≤ ∫ z, d z ^ 2 * Δ z ∂μ := by
  intro Z Δ
  let q (j : Fin (nuclearFragment m ν true).nuclei) := ((nuclearFragment m ν true).charge j : ℝ)
  let w (j : Fin (nuclearFragment m ν true).nuclei) (z : X) := Z₂.val j - x z i
  let F (v : Spatial) := radialCoulombForce e (r • e + v)
  let B := (2 * r) * ((r / 2) ^ 3)⁻¹
  let β := Z * ℓ * r ^ (-3 : ℤ)
  have hEq (z : X) : Δ z = ∑ j, q j * (F (w j z) - F (w j z - ℓ • e)) := by
    unfold Δ bodyFrameEmptyRightForceFirstDifference
    rw [bodyFrameCoulombCrossForce_empty_right_first_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, w, q, sub_add_eq_sub_sub]
  have hF : Measurable F :=
    (measurable_radialCoulombForce e).comp (measurable_const.add measurable_id)
  have hw (j : Fin (nuclearFragment m ν true).nuclei) : Measurable (w j) := measurable_const.sub hx
  have hΔ : Measurable Δ := by
    rw [funext hEq]
    exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul
      ((hF.comp (hw j)).sub (hF.comp ((hw j).sub measurable_const)))
  have hq (j : Fin (nuclearFragment m ν true).nuclei) : 0 ≤ q j := Nat.cast_nonneg _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun j _ => hq j
  have hB : ∀ᵐ z ∂μ, d z ≠ 0 → ‖Δ z‖ ≤ Z * (2 * B) ∧ β ≤ Δ z := by
    filter_upwards [hBox] with z hz
    intro hdz
    have hRay (j : Fin (nuclearFragment m ν true).nuclei) : ‖w j z‖ + 2 * ℓ ≤ r / 100 := by
      have h := norm_sub_le (Z₂.val j) (x z i)
      change ‖w j z‖ ≤ _ at h
      linarith [hz hdz, hNuc j]
    have hℓnorm : ‖ℓ • e‖ = ℓ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ, he, mul_one]
    refine ⟨?_, bodyFrameCoulombCrossForce_empty_right_first_lower m ν Z₁ Z₂ e he
      (x z) (y z) i hr hℓ hRay⟩
    rw [hEq]
    refine (norm_sum_le _ _).trans ?_
    change _ ≤ (∑ j, q j) * (2 * B)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, Real.norm_of_nonneg (hq j)]
    apply mul_le_mul_of_nonneg_left _ (hq j)
    have hBound₀ : ‖F (w j z)‖ ≤ B :=
      norm_radialCoulombForce_le_of_near_ray e he hr (by linarith [hRay j])
    have hBoundMinus : ‖F (w j z - ℓ • e)‖ ≤ B := by
      apply norm_radialCoulombForce_le_of_near_ray e he hr
      have h := norm_sub_le (w j z) (ℓ • e)
      rw [hℓnorm] at h
      linarith [hRay j]
    exact (norm_sub_le _ _).trans (by linarith)
  obtain ⟨hI, hLower⟩ := integrable_and_integral_sq_mul_lower_of_support_bounds d Δ hd hΔ hB
  refine ⟨hI, ?_⟩
  calc
    _ = (p / 2) * β := by dsimp only [β]; ring
    _ ≤ (∫ z, d z ^ 2 ∂μ) * β := mul_le_mul_of_nonneg_right hMass (by dsimp only [β]; positivity)
    _ ≤ _ := hLower

end BodyFrame

end Isomerization
