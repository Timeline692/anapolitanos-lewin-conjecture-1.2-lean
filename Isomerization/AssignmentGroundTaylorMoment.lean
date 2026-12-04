import Isomerization.AssignmentGroundCutoffMoments
import Isomerization.PhysicalMultipoleCutoffMatrix

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section
namespace Isomerization

private theorem abs_coulombHomogeneousCoeff_le {T x y : ℝ} (hT : 1 ≤ T)
    (hx : |x| ≤ T) (hy : |y| ≤ T ^ 2) (k : Fin 6) :
    |coulombHomogeneousCoeff x y k| ≤ 20 * T ^ 5 := by
  have hmono (i j : ℕ) (hij : i + 2 * j ≤ 5) : |x ^ i * y ^ j| ≤ T ^ 5 := by
    rw [abs_mul, abs_pow, abs_pow]
    calc
      _ ≤ T ^ i * (T ^ 2) ^ j := mul_le_mul
        (pow_le_pow_left₀ (abs_nonneg x) hx _) (pow_le_pow_left₀ (abs_nonneg y) hy _)
        (pow_nonneg (abs_nonneg y) _) (pow_nonneg (zero_le_one.trans hT) _)
      _ = T ^ (i + 2 * j) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hT hij
  have h0 : 1 ≤ T ^ 5 := one_le_pow₀ hT
  have h1 : |x| ≤ T ^ 5 := by simpa using hmono 1 0 (by decide)
  have h2 : |x ^ 2| ≤ T ^ 5 := by simpa using hmono 2 0 (by decide)
  have h3 : |x ^ 3| ≤ T ^ 5 := by simpa using hmono 3 0 (by decide)
  have h4 : |x ^ 4| ≤ T ^ 5 := by simpa using hmono 4 0 (by decide)
  have h5 : |x ^ 5| ≤ T ^ 5 := by simpa using hmono 5 0 (by decide)
  have hY : |y| ≤ T ^ 5 := by simpa using hmono 0 1 (by decide)
  have hYY : |y ^ 2| ≤ T ^ 5 := by simpa using hmono 0 2 (by decide)
  have hXY : |x * y| ≤ T ^ 5 := by simpa using hmono 1 1 (by decide)
  have hXXY : |x ^ 2 * y| ≤ T ^ 5 := by simpa using hmono 2 1 (by decide)
  have hXXXY : |x ^ 3 * y| ≤ T ^ 5 := by simpa using hmono 3 1 (by decide)
  have hXYY : |x * y ^ 2| ≤ T ^ 5 := by simpa using hmono 1 2 (by decide)
  have hSub (a b : ℝ) : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  fin_cases k
  · change |(1 : ℝ)| ≤ _
    rw [abs_one]
    linarith only [h0]
  · change |-x| ≤ _
    rw [abs_neg]
    linarith only [h0, h1]
  · change |(3 * x ^ 2 - y) / 2| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := hSub (3 * x ^ 2) y
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
    linarith only [h, h2, hY, h0]
  · change |(3 * x * y - 5 * x ^ 3) / 2| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := hSub (3 * (x * y)) (5 * x ^ 3)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_mul (5 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 5), ← mul_assoc] at h
    linarith only [h, hXY, h3, h0]
  · change |(35 * x ^ 4 - 30 * x ^ 2 * y + 3 * y ^ 2) / 8| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    have h := (abs_add_le (35 * x ^ 4 - 30 * (x ^ 2 * y)) (3 * y ^ 2)).trans
      (add_le_add_right (hSub (35 * x ^ 4) (30 * (x ^ 2 * y))) _)
    rw [abs_mul (35 : ℝ), abs_mul (30 : ℝ), abs_mul (3 : ℝ),
      abs_of_pos (by norm_num : (0 : ℝ) < 35), abs_of_pos (by norm_num : (0 : ℝ) < 30),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), ← mul_assoc] at h
    linarith only [h, h4, hXXY, hYY, h0]
  · change |(-63 * x ^ 5 + 70 * x ^ 3 * y - 15 * x * y ^ 2) / 8| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    have h := (hSub (-63 * x ^ 5 + 70 * (x ^ 3 * y)) (15 * (x * y ^ 2))).trans
      (add_le_add_right (abs_add_le (-63 * x ^ 5) (70 * (x ^ 3 * y))) _)
    rw [abs_mul (-63 : ℝ), abs_mul (70 : ℝ), abs_mul (15 : ℝ),
      abs_of_neg (by norm_num : (-63 : ℝ) < 0), abs_of_pos (by norm_num : (0 : ℝ) < 70),
      abs_of_pos (by norm_num : (0 : ℝ) < 15), ← mul_assoc, ← mul_assoc] at h
    linarith only [h, h5, hXXXY, hXYY, h0]

/-- A polynomial majorant for the uncut Taylor kernel over all displacements. -/
theorem abs_coulombFarFieldTaylor_le_poly {r T : ℝ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    (e w : Spatial) (he : ‖e‖ ≤ 1) (hw : ‖w‖ ≤ T) :
    |coulombFarFieldTaylor r e w| ≤ 120 * T ^ 5 := by
  have hx : |⟪e, w⟫_ℝ| ≤ T :=
    (abs_real_inner_le_norm e w).trans ((mul_le_of_le_one_left (norm_nonneg _) he).trans hw)
  have hy : |‖w‖ ^ 2| ≤ T ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg ‖w‖)]
    exact pow_le_pow_left₀ (norm_nonneg _) hw _
  unfold coulombFarFieldTaylor
  calc
    _ ≤ ∑ k : Fin 6, |coulombMultipoleCoeff e w k / r ^ (k.val + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 6, 20 * T ^ 5 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_div, abs_of_nonneg (pow_nonneg (zero_le_one.trans hr) _)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ hr)).trans
        (abs_coulombHomogeneousCoeff_le hT hx hy k)
    _ = 120 * T ^ 5 := by simp; ring

private theorem memLp_product_values {a b : ℕ} {f : Positions a → ℂ} {g : Positions b → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfM : StronglyMeasurable f) (hgM : StronglyMeasurable g) :
    MemLp (fun p : Positions a × Positions b => f p.1 * g p.2) 2 volume := by
  rw [Measure.volume_eq_prod]
  apply (memLp_two_iff_integrable_sq_norm
    (((hfM.comp_measurable measurable_fst).mul (hgM.comp_measurable measurable_snd)).aestronglyMeasurable)).mpr
  change Integrable (fun p : Positions a × Positions b => ‖f p.1 * g p.2‖ ^ 2) _
  simpa only [norm_mul, mul_pow] using
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mul_prod
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)

set_option maxHeartbeats 1800000 in
/-- The body-frame exponential localization of the true isolated ground
states supplies a uniform exponential moment for every assigned product sum. -/
theorem exists_assignmentGroundProductSum_splitExponentialMoment {n : ℕ} {ι : Type*} [Fintype ι]
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (σ : Fin n → Bool) (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v i)) :
    let U (c : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ)) :=
      assignmentGroundProductSum σ c Finset.univ (fun i => z i) (hS ▸ u) (hS ▸ v)
    let e := electronicClusterFinSplit S
    ∃ τ M : ℝ, 0 < τ ∧ 0 ≤ M ∧
      ∀ (c : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 →
      let ρ (p : Positions S.card × Positions (n - S.card)) :=
        max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖
      (∀ s : Spins n, Integrable (fun p => Real.exp (2 * τ * ρ p) * ‖U c z s (e.symm p)‖ ^ 2)) ∧
      (∑ s : Spins n, ∫ p, Real.exp (2 * τ * ρ p) * ‖U c z s (e.symm p)‖ ^ 2) ≤ M := by
  classical
  subst S
  dsimp only
  let S := electronicRegionIndices (some ∘ σ) false
  let X := Positions S.card × Positions (n - S.card)
  let e := electronicClusterFinSplit S
  obtain ⟨a, ha, hA⟩ := exists_ground_exponentialValues_memLp m₁ Z₁ h₁ hZ₁
  obtain ⟨b, hb, hB⟩ := exists_ground_exponentialValues_memLp m₂ Z₂ h₂ hZ₂
  let τ := min a b
  let t (s : Spins n) := electronicClusterSpinSplit S s
  let A (s : Spins n) (i : ι) (x : Positions S.card) :=
    Real.exp (a * ‖x‖) • (u i).val ((t s).1, none) x
  let B (s : Spins n) (i : ι) (x : Positions (n - S.card)) :=
    Real.exp (b * ‖x‖) • (v i).val ((t s).2, none) x
  let H (s : Spins n) (p : X) := ∑ i, ‖A s i p.1 * B s i p.2‖
  have hH (s : Spins n) : MemLp (H s) 2 volume := by
    apply memLp_finset_sum Finset.univ
    intro i _
    apply MemLp.norm
    apply memLp_product_values (hA (u i) (hu i) (t s).1) (hB (v i) (hv i) (t s).2)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable.smul
        (Lp.stronglyMeasurable ((u i).val ((t s).1, none)))
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable.smul
        (Lp.stronglyMeasurable ((v i).val ((t s).2, none)))
  let M := ∑ s : Spins n, ∫ p, H s p ^ 2
  have hτ : 0 < τ := lt_min ha hb
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hHi (s : Spins n) : Integrable (fun p => H s p ^ 2) := by
    have h := (memLp_two_iff_integrable_sq_norm (hH s).aestronglyMeasurable).mp (hH s)
    exact h.congr (ae_of_all _ fun p => by
      change ‖H s p‖ ^ 2 = H s p ^ 2
      rw [Real.norm_eq_abs, sq_abs])
  refine ⟨τ, M, hτ, hM, fun c z hz => ?_⟩
  let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
  let d (p : X) : X := p + (fun _ => -c false, fun _ => -c true)
  have hd : MeasurePreserving d volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume (fun _ : Fin S.card => -c false)).prod
      (measurePreserving_add_right volume (fun _ : Fin (n - S.card) => -c true))
  let ρ (p : X) := max ‖(d p).1‖ ‖(d p).2‖
  have hρ : Continuous ρ :=
    (((continuous_fst.add continuous_const).norm).max ((continuous_snd.add continuous_const).norm))
  have hsub (p : X) : e (e.symm p - fun i => c (σ i)) = d p := by
    rw [electronicClusterFinSplit_sub_assignment_centers]
    change ( (fun i => (e (e.symm p)).1 i - c false),
      (fun j => (e (e.symm p)).2 j - c true) ) = d p
    rw [MeasurableEquiv.apply_symm_apply]
    rfl
  have hU (s : Spins n) :
      (fun p : X => U s (e.symm p)) =ᵐ[volume] fun p =>
        ∑ i, z i * ((u i).val ((t s).1, none) (d p).1 * (v i).val ((t s).2, none) (d p).2) := by
    have h := (measurePreserving_electronicClusterFinSplit S).symm.quasiMeasurePreserving.ae
      (assignmentGroundProductSum_ae σ c Finset.univ (fun i => z i) u v s)
    filter_upwards [h] with p hp
    change U s (e.symm p) =
      ∑ i, z i * ((u i).val ((t s).1, none) (e (e.symm p - fun j => c (σ j))).1 *
        (v i).val ((t s).2, none) (e (e.symm p - fun j => c (σ j))).2) at hp
    rwa [hsub] at hp
  have hpoint (s : Spins n) : ∀ᵐ p : X,
      Real.exp (2 * τ * ρ p) * ‖U s (e.symm p)‖ ^ 2 ≤ H s (d p) ^ 2 := by
    filter_upwards [hU s] with p hp
    have he : τ * ρ p ≤ a * ‖(d p).1‖ + b * ‖(d p).2‖ := by
      have hleft := mul_le_mul_of_nonneg_right (min_le_left a b) (norm_nonneg (d p).1)
      have hright := mul_le_mul_of_nonneg_right (min_le_right a b) (norm_nonneg (d p).2)
      have h₁' : 0 ≤ a * ‖(d p).1‖ := by positivity
      have h₂' : 0 ≤ b * ‖(d p).2‖ := by positivity
      rcases le_total ‖(d p).1‖ ‖(d p).2‖ with h | h
      · rw [show ρ p = ‖(d p).2‖ from max_eq_right h]
        exact hright.trans (le_add_of_nonneg_left h₁')
      · rw [show ρ p = ‖(d p).1‖ from max_eq_left h]
        exact hleft.trans (le_add_of_nonneg_right h₂')
    have hnorm : Real.exp (τ * ρ p) * ‖U s (e.symm p)‖ ≤ H s (d p) := by
      rw [hp]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hzi := (PiLp.norm_apply_le z i).trans hz
      simp only [A, B, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ Real.exp (τ * ρ p) *
            (‖(u i).val ((t s).1, none) (d p).1‖ * ‖(v i).val ((t s).2, none) (d p).2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hzi) (Real.exp_nonneg _)
        _ ≤ _ := by
          have hExp := Real.exp_le_exp.mpr he
          rw [Real.exp_add] at hExp
          exact (mul_le_mul_of_nonneg_right hExp (by positivity)).trans_eq (by ring)
    rw [show Real.exp (2 * τ * ρ p) = Real.exp (τ * ρ p) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hnorm _
  have hbody (s : Spins n) : Integrable (fun p => H s (d p) ^ 2) := hd.integrable_comp_of_integrable (hHi s)
  have hFull (s : Spins n) : Integrable (fun p => Real.exp (2 * τ * ρ p) * ‖U s (e.symm p)‖ ^ 2) := by
    refine (hbody s).mono' ?_ ((hpoint s).mono fun p hp => ?_)
    · have hs := (Lp.aestronglyMeasurable (U s)).comp_quasiMeasurePreserving
        (measurePreserving_electronicClusterFinSplit S).symm.quasiMeasurePreserving
      exact (Real.continuous_exp.comp (continuous_const.mul hρ)).aestronglyMeasurable.mul (hs.norm.pow 2)
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg ‖U s (e.symm p)‖))]
        using hp
  have hL (s : Spins n) :
      (∫ p, Real.exp (2 * τ * ρ p) * ‖U s (e.symm p)‖ ^ 2) ≤ ∫ p, H s p ^ 2 := by
    refine (integral_mono_ae (hFull s) (hbody s) (hpoint s)).trans_eq ?_
    exact hd.integral_comp (MeasurableEquiv.addRight
      ((fun _ : Fin S.card => -c false), (fun _ : Fin (n - S.card) => -c true))).measurableEmbedding
      (fun p => H s p ^ 2)
  change (∀ s : Spins n, Integrable (fun p => Real.exp (2 * τ *
      max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖) * ‖U s (e.symm p)‖ ^ 2)) ∧ _
  simpa only [ρ, d, Prod.mk_add_mk, sub_eq_add_neg, Pi.neg_def] using
    And.intro hFull (Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (Spins n))) => hL s))

private theorem fragmentChargePosition_dist_le_max (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c : Bool → Spatial) {B : ℝ}
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B)
    (a : Bool) {k : ℕ} (x : Positions k) (i : FragmentChargeIndex m ν a k) :
    ‖fragmentChargePosition m Y ν a x i - c a‖ ≤ max B ‖x - fun _ => c a‖ := by
  cases i with
  | inl i =>
    apply le_trans _ (le_max_left _ _)
    rw [← dist_eq_norm]
    change dist ((nuclearFragmentConfiguration m Y ν a).val i) (c a) ≤ B
    simpa only [nuclearFragmentConfiguration_apply, nuclearFragmentEmbedding_label] using
      hY (nuclearFragmentEmbedding m ν a i)
  | inr i =>
    exact (norm_le_pi_norm (x - fun _ => c a) i).trans (le_max_right _ _)

/-- The uncut Taylor multiplier consumes half the exponential weight. -/
theorem exp_mul_abs_clusterCrossTaylor_le {a b : ℕ} (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c : Bool → Spatial) {B τ r : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ)
    (hr : 1 ≤ r) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (e : Spatial) (he : ‖e‖ ≤ 1)
    (p : Positions a × Positions b) :
    let ρ := max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖
    Real.exp (2 * (τ / 2) * ρ) *
      |clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2| ≤
      (60 * clusterCrossSixthMomentFactor m ν a b *
        ((Nat.factorial 5 : ℝ) / (τ / 2) ^ 5) * Real.exp ((τ / 2) * (1 + 2 * B))) *
      Real.exp (2 * τ * ρ) := by
  let ρ := max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖
  let T := 1 + 2 * B + 2 * ρ
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (le_max_left _ _)
  have hT : 1 ≤ T := by dsimp [T]; linarith only [hB, hρ]
  have hp (i : FragmentChargeIndex m ν false a) (j : FragmentChargeIndex m ν true b) :
      ‖(fragmentChargePosition m Y ν true p.2 j - c true) -
        (fragmentChargePosition m Y ν false p.1 i - c false)‖ ≤ T := by
    have hl := (fragmentChargePosition_dist_le_max m Y ν c hY false p.1 i).trans
      (max_le_iff.mpr ⟨le_add_of_nonneg_right hρ,
        (le_max_left _ _).trans (le_add_of_nonneg_left hB)⟩)
    have hr' := (fragmentChargePosition_dist_le_max m Y ν c hY true p.2 j).trans
      (max_le_iff.mpr ⟨le_add_of_nonneg_right hρ,
        (le_max_right _ _).trans (le_add_of_nonneg_left hB)⟩)
    exact (norm_sub_le _ _).trans (by dsimp [T]; linarith only [hl, hr'])
  let q := fragmentPointCharge m ν false (n := a)
  let q' := fragmentPointCharge m ν true (n := b)
  let K := clusterCrossSixthMomentFactor m ν a b
  have hK : 0 ≤ K := clusterCrossSixthMomentFactor_nonneg _ _ _ _
  have hP : |clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2| ≤
      60 * K * T ^ 5 := by
    unfold clusterCrossKernelSum signedChargeCrossSum
    calc
      _ ≤ ∑ i, ∑ j, |q i| * |q' j| * (120 * T ^ 5) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_coulombFarFieldTaylor_le_poly hr hT e _ he (hp i j))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        change absChargeSum q * absChargeSum q' * (120 * T ^ 5) = _
        rw [absChargeSum_fragmentPointCharge, absChargeSum_fragmentPointCharge]
        simp only [K, clusterCrossSixthMomentFactor]
        ring
  have hτ₂ : 0 < τ / 2 := by positivity
  have hF : (0 : ℝ) < (Nat.factorial 5 : ℝ) := by norm_num [Nat.factorial]
  have hpow : T ^ 5 ≤ (Nat.factorial 5 : ℝ) / (τ / 2) ^ 5 * Real.exp ((τ / 2) * T) := by
    have h := (div_le_iff₀ hF).mp (Real.pow_div_factorial_le_exp ((τ / 2) * T)
      (mul_nonneg hτ₂.le (zero_le_one.trans hT)) 5)
    rw [mul_pow] at h
    calc
      _ ≤ (Real.exp ((τ / 2) * T) * (Nat.factorial 5 : ℝ)) / (τ / 2) ^ 5 := by
        apply (le_div_iff₀ (pow_pos hτ₂ 5)).mpr
        simpa only [mul_comm (T ^ 5)] using h
      _ = _ := by ring
  change Real.exp (2 * (τ / 2) * ρ) * _ ≤ _
  have hexp : Real.exp (2 * (τ / 2) * ρ) * Real.exp ((τ / 2) * T) =
      Real.exp ((τ / 2) * (1 + 2 * B)) * Real.exp (2 * τ * ρ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [T]
    ring
  calc
    _ ≤ Real.exp (2 * (τ / 2) * ρ) * (60 * K * T ^ 5) :=
      mul_le_mul_of_nonneg_left hP (Real.exp_nonneg _)
    _ ≤ (60 * K * ((Nat.factorial 5 : ℝ) / (τ / 2) ^ 5)) *
        (Real.exp (2 * (τ / 2) * ρ) * Real.exp ((τ / 2) * T)) := by
      convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 60 * K))
        (Real.exp_nonneg (2 * (τ / 2) * ρ)) using 1
      ring
    _ = _ := by rw [hexp]; ring

/-- The spinwise Taylor moment needed for the mixed cutoff comparison follows
from the stronger exponential moment of the uncut product ground state. -/
theorem clusterCrossTaylor_splitMoment_of_exponentialMoment {n : ℕ} (m : Molecule)
    (Y : Configuration m) (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (c : Bool → Spatial)
    {B τ r : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) (hr : 1 ≤ r)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (e : Spatial) (he : ‖e‖ ≤ 1)
    (u : FermionAmbientL2 n) :
    let E := electronicClusterFinSplit S
    let ρ (p : Positions S.card × Positions (n - S.card)) :=
      max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖
    let W (p : Positions S.card × Positions (n - S.card)) := Real.exp (2 * (τ / 2) * ρ p) *
      |clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2|
    let C := 60 * clusterCrossSixthMomentFactor m ν S.card (n - S.card) *
      ((Nat.factorial 5 : ℝ) / (τ / 2) ^ 5) * Real.exp ((τ / 2) * (1 + 2 * B))
    (∀ s : Spins n, Integrable (fun p => Real.exp (2 * τ * ρ p) * ‖u s (E.symm p)‖ ^ 2)) →
    (∀ s : Spins n, Integrable (fun p => W p * ‖u s (E.symm p)‖ ^ 2)) ∧
      (∑ s : Spins n, ∫ p, W p * ‖u s (E.symm p)‖ ^ 2) ≤
        C * (∑ s : Spins n, ∫ p, Real.exp (2 * τ * ρ p) * ‖u s (E.symm p)‖ ^ 2) := by
  dsimp only
  intro hExp
  let X := Positions S.card × Positions (n - S.card)
  let E := electronicClusterFinSplit S
  let ρ (p : X) := max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖
  let P (p : X) := clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2
  let W (p : X) := Real.exp (2 * (τ / 2) * ρ p) * |P p|
  let C := 60 * clusterCrossSixthMomentFactor m ν S.card (n - S.card) *
    ((Nat.factorial 5 : ℝ) / (τ / 2) ^ 5) * Real.exp ((τ / 2) * (1 + 2 * B))
  have hρ : Continuous ρ := ((continuous_fst.sub continuous_const).norm).max
    ((continuous_snd.sub continuous_const).norm)
  have hP : Continuous P := continuous_clusterCrossKernelSum m Y ν _ _ _
    (continuous_coulombFarFieldTaylor r e)
  have hW : Continuous W := (Real.continuous_exp.comp (continuous_const.mul hρ)).mul hP.abs
  have hW0 (p : X) : 0 ≤ W p := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have hpoint (s : Spins n) (p : X) :
      W p * ‖u s (E.symm p)‖ ^ 2 ≤ C * (Real.exp (2 * τ * ρ p) * ‖u s (E.symm p)‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right (exp_mul_abs_clusterCrossTaylor_le m Y ν c hB hτ hr hY e he p)
      (sq_nonneg _)).trans_eq (mul_assoc _ _ _)
  have hI (s : Spins n) : Integrable (fun p => W p * ‖u s (E.symm p)‖ ^ 2) := by
    have hs := (Lp.aestronglyMeasurable (u s)).comp_quasiMeasurePreserving
      (measurePreserving_electronicClusterFinSplit S).symm.quasiMeasurePreserving
    exact ((hExp s).const_mul C).mono' (hW.aestronglyMeasurable.mul (hs.norm.pow 2))
      (ae_of_all _ fun p => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 p) (sq_nonneg ‖u s (E.symm p)‖))]
          using hpoint s p)
  refine ⟨hI, ?_⟩
  change (∑ s : Spins n, ∫ p, W p * ‖u s (E.symm p)‖ ^ 2) ≤
    C * (∑ s : Spins n, ∫ p, Real.exp (2 * τ * ρ p) * ‖u s (E.symm p)‖ ^ 2)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul]
  exact integral_mono (hI s) ((hExp s).const_mul C) (hpoint s)

end Isomerization
