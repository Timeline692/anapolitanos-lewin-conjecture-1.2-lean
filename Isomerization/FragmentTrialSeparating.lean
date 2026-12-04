import Isomerization.FragmentEnergy
import Isomerization.Translation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Set Filter MeasureTheory Metric
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

private def dilationJacobian (n : ℕ) (R : ℝ) : ℝ :=
  R ^ Module.finrank ℝ (Positions n)

private def dilationAmplitude (n : ℕ) (R : ℝ) : ℝ :=
  (Real.sqrt (dilationJacobian n R))⁻¹

private def dilatedSpinor {n : ℕ} (R : ℝ) (ψ : Spinor n) : Spinor n :=
  fun s x => (dilationAmplitude n R : ℂ) * ψ s (R⁻¹ • x)

private theorem dilationAmplitude_sq_mul {n : ℕ} {R : ℝ} (hR : 0 < R) :
    dilationAmplitude n R ^ 2 * dilationJacobian n R = 1 := by
  have hJ : 0 < dilationJacobian n R := pow_pos hR _
  rw [dilationAmplitude, inv_pow, Real.sq_sqrt hJ.le, inv_mul_cancel₀ hJ.ne']

private theorem mass_dilatedSpinor {n : ℕ} {R : ℝ} (hR : 0 < R) (ψ : Spinor n) :
    mass (dilatedSpinor R ψ) = mass ψ := by
  unfold dilatedSpinor
  rw [mass_real_mul]
  have hsum : mass (fun s x => ψ s (R⁻¹ • x)) = dilationJacobian n R * mass ψ := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖ψ s x‖ ^ 2) hR.le
  rw [hsum, ← mul_assoc, dilationAmplitude_sq_mul hR, one_mul]

private theorem testState_dilatedSpinor {n : ℕ} {R : ℝ} (hR : 0 < R)
    {ψ : Spinor n} (hψ : testState ψ) : testState (dilatedSpinor R ψ) := by
  refine ⟨?_, ?_, (mass_dilatedSpinor hR ψ).trans hψ.2.2⟩
  · intro p s x
    change (dilationAmplitude n R : ℂ) * ψ (s ∘ p) ((R⁻¹ • x) ∘ p) =
      ((p.sign : ℤ) : ℂ) * ((dilationAmplitude n R : ℂ) * ψ s (R⁻¹ • x))
    rw [hψ.1, mul_left_comm]
  · intro s
    refine ⟨contDiff_const.mul ((hψ.2.1 s).1.comp (contDiff_id.const_smul _)), ?_⟩
    have hc := (hψ.2.1 s).2.comp_homeomorph
      (Homeomorph.smul (Units.mk0 R⁻¹ (inv_ne_zero hR.ne')))
    exact hc.mul_left

private theorem fderiv_mul_dilate {n : ℕ} {f : Positions n → ℂ} (hf : Differentiable ℝ f)
    (R a : ℝ) (x v : Positions n) :
    fderiv ℝ (fun y => (a : ℂ) * f (R⁻¹ • y)) x v =
      (a : ℂ) * (R⁻¹ • fderiv ℝ f (R⁻¹ • x) v) := by
  have hs : HasFDerivAt (fun y : Positions n => R⁻¹ • y)
      (R⁻¹ • ContinuousLinearMap.id ℝ (Positions n)) x := by
    change HasFDerivAt (R⁻¹ • (id : Positions n → Positions n)) _ x
    exact (hasFDerivAt_id x).const_smul _
  have h := ((hf (R⁻¹ • x)).hasFDerivAt.comp x hs).const_mul (a : ℂ)
  have hd : fderiv ℝ (fun y => (a : ℂ) * f (R⁻¹ • y)) x = _ := h.fderiv
  rw [hd]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

private theorem kineticEnergy_dilatedSpinor {n : ℕ} {R : ℝ} (hR : 0 < R)
    {ψ : Spinor n} (hψ : testState ψ) :
    kineticEnergy (dilatedSpinor R ψ) = (R⁻¹) ^ 2 * kineticEnergy ψ := by
  unfold kineticEnergy
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => ?_))
  let v (x : Positions n) := ∑ k : Fin 3, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2
  let a := dilationAmplitude n R
  have hf := (hψ.2.1 s).1.differentiable (by simp)
  have hsum (x : Positions n) :
      (∑ k : Fin 3, ‖fderiv ℝ ((dilatedSpinor R ψ) s) x (coordinateDirection i k)‖ ^ 2) =
        (a ^ 2 * (R⁻¹) ^ 2) * v (R⁻¹ • x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change ‖fderiv ℝ (fun y => (a : ℂ) * ψ s (R⁻¹ • y)) x (coordinateDirection i j)‖ ^ 2 =
      (a ^ 2 * (R⁻¹) ^ 2) * ‖fderiv ℝ (ψ s) (R⁻¹ • x) (coordinateDirection i j)‖ ^ 2
    rw [fderiv_mul_dilate hf]
    simp only [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  unfold electronKineticEnergy
  simp_rw [hsum]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume v hR.le]
  change (a ^ 2 * (R⁻¹) ^ 2) * (dilationJacobian n R * ∫ x, v x) = _
  calc
    _ = (a ^ 2 * dilationJacobian n R) * ((R⁻¹) ^ 2 * ∫ x, v x) := by ring
    _ = _ := by rw [dilationAmplitude_sq_mul hR, one_mul]

private theorem norm_bound_of_spinor {n : ℕ} {ψ : Spinor n} (hψ : testState ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s x, ψ s x ≠ 0 → ‖x‖ ≤ B := by
  let K := ⋃ s : Spins n, tsupport (ψ s)
  have hK : IsCompact K := isCompact_iUnion fun s => (hψ.2.1 s).2.isCompact
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  refine ⟨max 0 B, le_max_left _ _, fun s x hx => ?_⟩
  have hx' := hB (mem_iUnion.mpr ⟨s, subset_tsupport (ψ s) hx⟩)
  rw [mem_closedBall_zero_iff] at hx'
  exact hx'.trans (le_max_right _ _)

private theorem norm_bound_dilatedSpinor {n : ℕ} {R B : ℝ} {ψ : Spinor n}
    (hR : 0 < R) (hB : ∀ s x, ψ s x ≠ 0 → ‖x‖ ≤ B) (s : Spins n) (x : Positions n)
    (hx : dilatedSpinor R ψ s x ≠ 0) : ‖x‖ ≤ R * B := by
  have hne : ψ s (R⁻¹ • x) ≠ 0 := fun h => hx (by simp [dilatedSpinor, h])
  have hn := hB s (R⁻¹ • x) hne
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le), ← div_eq_inv_mul] at hn
  exact (div_le_iff₀ hR).mp hn |>.trans_eq (mul_comm _ _)

private theorem fragmentAttraction_lower_one_electron (m : Molecule) (Y : Configuration m)
    {u : Spinor 1} (hu : testState u) {A : ℝ}
    (hbound : ∀ s x, u s x ≠ 0 → ∀ i a, dist (x i) (Y.val a) ≤ A) :
    A⁻¹ * (m.electrons : ℝ) ≤ fragmentElectronNuclearAttraction m Y 1 u := by
  have hpair (s : Spins 1) (i : Fin 1) (a : Fin m.nuclei) :
      A⁻¹ * (∫ x, ‖u s x‖ ^ 2) ≤ ∫ x, invDistance (x i) (Y.val a) * ‖u s x‖ ^ 2 := by
    rw [← integral_const_mul]
    have hc : HasCompactSupport (fun x => ‖u s x‖ ^ 2) := (hu.2.1 s).2.norm.mono (by simp)
    refine integral_mono_ae ((continuous_compact_mass_integrable (hu.2.1 s).1.continuous
      (hu.2.1 s).2).const_mul _) (integrable_weighted_electron_nucleus i (Y.val a)
      ((hu.2.1 s).1.continuous.norm.pow 2) hc) ?_
    have hne : ∀ᵐ z : Spatial ∂volume, z ≠ Y.val a := by
      rw [ae_iff]
      simp
    have heval := Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => (volume : Measure Spatial)) i
    filter_upwards [heval.tendsto_ae hne] with x hx
    by_cases h : u s x = 0
    · simp [h]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact inv_anti₀ (dist_pos.mpr hx) (hbound s x h i a)
  calc
    _ = ∑ s : Spins 1, ∑ i : Fin 1, ∑ a : Fin m.nuclei,
        (m.charge a : ℝ) * (A⁻¹ * ∫ x, ‖u s x‖ ^ 2) := by
      rw [show (m.electrons : ℝ) = ∑ a, (m.charge a : ℝ) by simp [Molecule.electrons]]
      simp only [Fin.sum_univ_one, ← Finset.sum_mul, mul_left_comm _ A⁻¹, ← Finset.mul_sum]
      rw [← mass, hu.2.2, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpair s i a) (Nat.cast_nonneg _)

/-- A positive clamped fragment binds its first electron strictly below the vacuum threshold. -/
theorem fragmentGroundEnergy_one_lt_vacuum (m : Molecule) (Y : Configuration m)
    (hcharge : 0 < m.electrons) : fragmentGroundEnergy m Y 1 < fragmentGroundEnergy m Y 0 := by
  obtain ⟨ψ, hψ⟩ := testState_nonempty 1
  obtain ⟨B, hB, hb⟩ := norm_bound_of_spinor hψ
  let M := ∑ a, ‖Y.val a‖
  let D := B + M + 1
  let K := kineticEnergy ψ
  let R := K * D + 1
  let u := dilatedSpinor R ψ
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hD : 0 < D := by dsimp only [D]; linarith
  have hK : 0 ≤ K := kineticEnergy_nonneg ψ
  have hRD : 1 ≤ R := le_add_of_nonneg_left (mul_nonneg hK hD.le)
  have hR : 0 < R := zero_lt_one.trans_le hRD
  have hu := testState_dilatedSpinor hR hψ
  have hA : 0 < R * D := mul_pos hR hD
  have hdist (s : Spins 1) (x : Positions 1) (hx : u s x ≠ 0) (i : Fin 1) (a : Fin m.nuclei) :
      dist (x i) (Y.val a) ≤ R * D := by
    have hn : ‖x‖ ≤ R * B := norm_bound_dilatedSpinor hR hb s x hx
    have hY : ‖Y.val a‖ ≤ M := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    rw [dist_eq_norm_sub]
    calc
      _ ≤ ‖x i‖ + ‖Y.val a‖ := norm_sub_le _ _
      _ ≤ R * B + M := add_le_add ((norm_le_pi_norm x i).trans hn) hY
      _ ≤ R * D := by
        dsimp only [D]
        nlinarith only [mul_le_mul_of_nonneg_right hRD hM, hR.le]
  have hAtt := fragmentAttraction_lower_one_electron m Y hu hdist
  have hZ : (1 : ℝ) ≤ m.electrons := by exact_mod_cast hcharge
  have hcross : K * D < R * (m.electrons : ℝ) := by
    calc
      K * D < R := lt_add_of_pos_right _ zero_lt_one
      _ ≤ R * (m.electrons : ℝ) := le_mul_of_one_le_right hR.le hZ
  have hdiff : (R⁻¹) ^ 2 * K < (R * D)⁻¹ * (m.electrons : ℝ) := by
    rw [inv_pow, ← div_eq_inv_mul, ← div_eq_inv_mul]
    refine (div_lt_div_iff₀ (sq_pos_of_pos hR) hA).mpr ?_
    nlinarith only [mul_lt_mul_of_pos_left hcross hR]
  have hrep : electronRepulsionEnergy u = 0 := by simp [electronRepulsionEnergy, repulsionSum]
  have hkin : kineticEnergy u = (R⁻¹) ^ 2 * K := kineticEnergy_dilatedSpinor hR hψ
  rw [fragmentGroundEnergy_vacuum]
  apply (fragmentGroundEnergy_le_trial m Y hu).trans_lt
  unfold fragmentEnergyForm
  linarith only [hAtt, hdiff, hrep, hkin]

/-- The additional electron sees a quantitative net attraction outside a
ball containing the nuclei and the first `k` electrons. -/
theorem fragment_lastElectronInteraction_le (m : Molecule) (Y : Configuration m)
    {k : ℕ} (x : Positions k) (y : Spatial) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i, ‖x i‖ ≤ B) (hY : ∀ a, ‖Y.val a‖ ≤ B) (hy : B < ‖y‖)
    (hk : k < m.electrons)
    (hfar : 2 * ((m.electrons : ℝ) + k) * B ≤ ((m.electrons : ℝ) - k) * ‖y‖) :
    (∑ i, invDistance y (x i)) - (∑ a, (m.charge a : ℝ) * invDistance y (Y.val a)) ≤
      -(((m.electrons : ℝ) - k) / (2 * (‖y‖ + B))) := by
  let r := ‖y‖
  let Z : ℝ := m.electrons
  have hr : 0 < r := hB.trans_lt hy
  have hminus : 0 < r - B := sub_pos.mpr hy
  have hplus : 0 < r + B := add_pos_of_pos_of_nonneg hr hB
  have hSurplus : 0 < Z - (k : ℝ) := sub_pos.mpr (by dsimp [Z]; exact_mod_cast hk)
  have hmin {z : Spatial} (hz : ‖z‖ ≤ B) : r - B ≤ dist y z := by
    have ht := dist_triangle y z 0
    rw [dist_zero_right, dist_zero_right] at ht
    change ‖y‖ - B ≤ _
    linarith only [ht, hz]
  have hmax {z : Spatial} (hz : ‖z‖ ≤ B) : dist y z ≤ r + B := by
    have ht := dist_triangle y 0 z
    rw [dist_zero_right, dist_zero_left] at ht
    exact ht.trans (add_le_add_left hz _)
  have hrep : (∑ i, invDistance y (x i)) ≤ (k : ℝ) / (r - B) := by
    calc
      _ ≤ ∑ _i : Fin k, (r - B)⁻¹ :=
        Finset.sum_le_sum (fun i _ => inv_anti₀ hminus (hmin (hx i)))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hAtt : Z / (r + B) ≤ (∑ a, (m.charge a : ℝ) * invDistance y (Y.val a)) := by
    calc
      _ = ∑ a, (m.charge a : ℝ) * (r + B)⁻¹ := by
        rw [← Finset.sum_mul]
        simp [Z, div_eq_mul_inv, Molecule.electrons]
      _ ≤ _ := Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (inv_anti₀ (hminus.trans_le (hmin (hY a))) (hmax (hY a))) (Nat.cast_nonneg _))
  calc
    _ ≤ (k : ℝ) / (r - B) - Z / (r + B) := sub_le_sub hrep hAtt
    _ = ((((k : ℝ) - Z) * r + ((k : ℝ) + Z) * B) / (r - B)) / (r + B) := by
      field_simp
      ring
    _ ≤ (-(Z - (k : ℝ)) / 2) / (r + B) := by
      apply (div_le_div_iff_of_pos_right hplus).mpr
      apply (div_le_iff₀ hminus).mpr
      change 2 * (Z + (k : ℝ)) * B ≤ (Z - (k : ℝ)) * r at hfar
      nlinarith only [hfar, mul_nonneg hSurplus.le hB]
    _ = _ := by
      change _ = -((Z - (k : ℝ)) / (2 * (r + B)))
      field_simp

private theorem kineticEnergy_translate_for_separation {n : ℕ} (c : Spatial) (ψ : Spinor n) :
    kineticEnergy (translateSpinor c ψ) = kineticEnergy ψ := by
  unfold kineticEnergy electronKineticEnergy translateSpinor
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => ?_))
  simp_rw [fderiv_comp_add_right]
  exact integral_add_right_eq_self
    (fun x => ∑ k, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2) (fun _ => -c)

/-- Single-electron trial functions in annuli of increasing radius with
exact inverse-square decay of their kinetic energy. -/
theorem exists_annular_oneElectron_trial :
    ∃ K L : ℝ, 0 ≤ K ∧ 1 ≤ L ∧ ∀ {R : ℝ}, 0 < R → ∃ u : Spinor 1,
      testState u ∧ kineticEnergy u = (R⁻¹) ^ 2 * K ∧
      ∀ s x, u s x ≠ 0 → R ≤ ‖x 0‖ ∧ ‖x 0‖ ≤ L * R := by
  obtain ⟨ψ, hψ⟩ := testState_nonempty 1
  obtain ⟨B, hB, hb⟩ := norm_bound_of_spinor hψ
  refine ⟨kineticEnergy ψ, 2 * B + 1, kineticEnergy_nonneg ψ, by linarith, ?_⟩
  intro R hR
  let c := (R * (B + 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let u := translateSpinor c (dilatedSpinor R ψ)
  refine ⟨u, translateSpinor_testState (testState_dilatedSpinor hR hψ) c, ?_, ?_⟩
  · rw [kineticEnergy_translate_for_separation, kineticEnergy_dilatedSpinor hR hψ]
  · intro s x hx
    have hc : ‖c‖ = R * (B + 1) := by
      rw [norm_smul, EuclideanSpace.norm_single]
      simp [Real.norm_eq_abs, abs_of_nonneg hR.le, abs_of_nonneg (show 0 ≤ B + 1 by positivity)]
    have hδ := norm_bound_dilatedSpinor hR hb s (x + fun _ => -c) hx
    have hclose : ‖x 0 - c‖ ≤ R * B := by
      exact (norm_le_pi_norm (x + fun _ => -c) (0 : Fin 1)).trans hδ
    have hc_eq : x 0 + (c - x 0) = c := by abel
    have hx_eq : (x 0 - c) + c = x 0 := by abel
    have hlow := norm_add_le (x 0) (c - x 0)
    rw [hc_eq, norm_sub_rev c (x 0), hc] at hlow
    have hhi := norm_add_le (x 0 - c) c
    rw [hx_eq, hc] at hhi
    constructor <;> nlinarith only [hlow, hhi, hclose]

/-- The exterior electron gives an inverse-radius gain uniform in the inner ball. -/
theorem exists_exteriorElectron_trial_quantitative (m : Molecule) (Y : Configuration m)
    {k : ℕ} (hk : k < m.electrons) :
    ∃ c : ℝ, 0 < c ∧ ∀ {B : ℝ}, 0 ≤ B → (∀ a, ‖Y.val a‖ ≤ B) →
    ∃ u : Spinor 1, testState u ∧ (∀ s y, u s y ≠ 0 → B < ‖y 0‖) ∧
      ∀ x : Positions k, (∀ i, ‖x i‖ ≤ B) →
        kineticEnergy u + (∑ s, ∫ y : Positions 1,
          ((∑ i, invDistance (y 0) (x i)) -
            (∑ a, (m.charge a : ℝ) * invDistance (y 0) (Y.val a))) * ‖u s y‖ ^ 2) ≤ -(c / (B + 1)) := by
  obtain ⟨K, L, hK, hL, hex⟩ := exists_annular_oneElectron_trial
  let Z : ℝ := m.electrons
  let S := Z - (k : ℝ)
  have hZ : 0 ≤ Z := Nat.cast_nonneg _
  have hS : 0 < S := sub_pos.mpr (by dsimp [Z]; exact_mod_cast hk)
  let C := S / (2 * (L + 1))
  have hC : 0 < C := div_pos hS (by linarith)
  let Q := 2 * (Z + (k : ℝ)) / S
  have hQ : 0 ≤ Q := div_nonneg (mul_nonneg zero_le_two (add_nonneg hZ (Nat.cast_nonneg _))) hS.le
  let A := 2 * K / C + max 1 Q + 1
  have hKdiv : 0 ≤ 2 * K / C := div_nonneg (mul_nonneg zero_le_two hK) hC.le
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [le_max_left (1 : ℝ) Q]
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have hAk : 2 * K / C ≤ A := by dsimp [A]; linarith [le_max_left (1 : ℝ) Q]
  have hQA : Q < A := by dsimp [A]; linarith [le_max_right (1 : ℝ) Q]
  refine ⟨C / (2 * A), div_pos hC (mul_pos zero_lt_two hA), ?_⟩
  intro B hB hY
  let R := A * (B + 1)
  have hB1 : 0 < B + 1 := by linarith
  have hAR : A ≤ R := le_mul_of_one_le_right hA.le (by linarith)
  have hBlt : B < R := (lt_add_of_pos_right B zero_lt_one).trans_le
    (le_mul_of_one_le_left hB1.le hA1)
  have hFlt : Q * B < R := (mul_le_mul_of_nonneg_left (by linarith) hQ).trans_lt
    (mul_lt_mul_of_pos_right hQA hB1)
  have hR : 0 < R := hB.trans_lt hBlt
  have hKR : 2 * K ≤ R * C := (div_le_iff₀ hC).mp (hAk.trans hAR)
  have hkin : (R⁻¹) ^ 2 * K ≤ C / (2 * R) := by
    rw [inv_pow, ← div_eq_inv_mul]
    apply (div_le_div_iff₀ (sq_pos_of_pos hR) (mul_pos zero_lt_two hR)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hKR hR.le]
  obtain ⟨u, hu, hKu, hsupp⟩ := hex hR
  refine ⟨u, hu, fun s y hy => hBlt.trans_le (hsupp s y hy).1, ?_⟩
  intro x hx
  let W (y : Positions 1) := (∑ i, invDistance (y 0) (x i)) -
    (∑ a, (m.charge a : ℝ) * invDistance (y 0) (Y.val a))
  have hW (s : Spins 1) (y : Positions 1) (hy : u s y ≠ 0) : W y ≤ -(C / R) := by
    obtain ⟨hl, hh⟩ := hsupp s y hy
    have hyB := hBlt.trans_le hl
    have hys : 0 < 2 * (‖y 0‖ + B) := mul_pos zero_lt_two (add_pos_of_pos_of_nonneg (hR.trans_le hl) hB)
    have hfar : 2 * (Z + (k : ℝ)) * B ≤ S * ‖y 0‖ := by
      have hQE : Q * S = 2 * (Z + (k : ℝ)) := div_mul_cancel₀ _ hS.ne'
      rw [← hQE]
      calc
        _ = Q * B * S := by ring
        _ ≤ ‖y 0‖ * S := mul_le_mul_of_nonneg_right (hFlt.le.trans hl) hS.le
        _ = _ := mul_comm _ _
    refine (fragment_lastElectronInteraction_le m Y x (y 0) hB hx hY hyB hk hfar).trans ?_
    change -(S / (2 * (‖y 0‖ + B))) ≤ -(C / R)
    rw [show C / R = S / (2 * (L * R + R)) by dsimp [C]; field_simp]
    exact neg_le_neg (div_le_div_of_nonneg_left hS.le hys (by linarith))
  have hInt (s : Spins 1) : Integrable (fun y => W y * ‖u s y‖ ^ 2) := by
    have hc : HasCompactSupport (fun y => ‖u s y‖ ^ 2) := (hu.2.1 s).2.norm.mono (by simp)
    have hpair (z : Spatial) := integrable_weighted_electron_nucleus (0 : Fin 1) z
      ((hu.2.1 s).1.continuous.norm.pow 2) hc
    simp only [W, sub_mul, Finset.sum_mul, mul_assoc]
    exact (integrable_finset_sum _ (fun i _ => hpair (x i))).sub
      (integrable_finset_sum _ (fun a _ => (hpair (Y.val a)).const_mul (m.charge a : ℝ)))
  have hSum : (∑ s : Spins 1, ∫ y, W y * ‖u s y‖ ^ 2) ≤ -(C / R) := by
    calc
      _ ≤ ∑ s : Spins 1, -(C / R) * (∫ y, ‖u s y‖ ^ 2) := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        rw [← integral_const_mul]
        refine integral_mono (hInt s) ((continuous_compact_mass_integrable (hu.2.1 s).1.continuous
          (hu.2.1 s).2).const_mul _) (fun y => ?_)
        by_cases hy : u s y = 0
        · simp [hy]
        · exact mul_le_mul_of_nonneg_right (hW s y hy) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, ← mass, hu.2.2, mul_one]
  change kineticEnergy u + (∑ s : Spins 1, ∫ y, W y * ‖u s y‖ ^ 2) ≤ -((C / (2 * A)) / (B + 1))
  have hmargin : (C / (2 * A)) / (B + 1) = C / (2 * R) := by dsimp [R]; field_simp
  rw [hKu, hmargin]
  rw [show C / R = 2 * (C / (2 * R)) by field_simp] at hSum
  linarith only [hSum, hkin]

/-- Below neutral occupation, a separated one-electron trial has negative
kinetic plus net Coulomb energy uniformly over frozen inner electrons. -/
theorem exists_exteriorElectron_trial_negative (m : Molecule) (Y : Configuration m)
    {k : ℕ} (hk : k < m.electrons) {B : ℝ} (hB : 0 ≤ B) (hY : ∀ a, ‖Y.val a‖ ≤ B) :
    ∃ (u : Spinor 1) (δ : ℝ), testState u ∧ 0 < δ ∧ (∀ s y, u s y ≠ 0 → B < ‖y 0‖) ∧
      ∀ x : Positions k, (∀ i, ‖x i‖ ≤ B) →
        kineticEnergy u + (∑ s, ∫ y : Positions 1,
          ((∑ i, invDistance (y 0) (x i)) -
            (∑ a, (m.charge a : ℝ) * invDistance (y 0) (Y.val a))) * ‖u s y‖ ^ 2) ≤ -δ := by
  obtain ⟨c, hc, hex⟩ := exists_exteriorElectron_trial_quantitative m Y hk
  obtain ⟨u, hu, hsupp, hbound⟩ := hex hB hY
  exact ⟨u, c / (B + 1), hu, div_pos hc (by linarith), hsupp, hbound⟩

end Isomerization
