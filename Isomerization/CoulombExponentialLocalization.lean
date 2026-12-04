import Isomerization.AgmonWeights
import Isomerization.ClosedAgmonBounds
import Isomerization.ClosedAgmonEstimate
import Isomerization.ClosedJetIntegrals
import Isomerization.SmoothClusterDistance

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The summed squared weighted `L²` norm, allowing a priori infinite values. -/
def weightedL2Moment {α : Type*} [Fintype α] (f : Positions n → ℝ) (u : α → SpinorL2 n) : ℝ≥0∞ :=
  ∑ j, ∫⁻ x, ENNReal.ofReal (f x ^ 2 * ‖u j x‖ ^ 2)

private theorem weightedL2Moment_graph_split (f : Positions n → ℝ) (u : sobolevGraphClosure n) :
    weightedL2Moment f (fun a : JetIndex n => u.val a) =
      weightedL2Moment f (fun s : Spins n => u.val (s, none)) +
      weightedL2Moment f (fun a : Spins n × (Fin n × Fin 3) => u.val (a.1, some a.2)) := by
  unfold weightedL2Moment
  simp only [JetIndex, Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_add_distrib]

private theorem lintegral_norm_sq (u : SpinorL2 n) :
    (∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2)) = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [spinorL2_norm_sq_eq_integral]
  exact (ofReal_integral_eq_lintegral_ofReal (spinorL2_integrable_norm_sq u)
    (ae_of_all _ fun _ => sq_nonneg _)).symm

private theorem weightedL2Moment_le_of_sq_le {α : Type*} [Fintype α]
    (u : α → SpinorL2 n) (f g : Positions n → ℝ) {C D M : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hN : (∑ j, ‖u j‖ ^ 2) ≤ M)
    (hpoint : ∀ x, f x ^ 2 ≤ C * (D + g x ^ 2)) :
    weightedL2Moment f u ≤ ENNReal.ofReal C * (ENNReal.ofReal (D * M) + weightedL2Moment g u) := by
  unfold weightedL2Moment
  calc
    _ ≤ ∑ j, ENNReal.ofReal C *
        (ENNReal.ofReal (D * ‖u j‖ ^ 2) + ∫⁻ x, ENNReal.ofReal (g x ^ 2 * ‖u j x‖ ^ 2)) := by
      apply Finset.sum_le_sum
      intro j _
      let w (x : Positions n) := ENNReal.ofReal (‖u j x‖ ^ 2)
      let h (x : Positions n) := ENNReal.ofReal (g x ^ 2 * ‖u j x‖ ^ 2)
      have hw : AEMeasurable w volume := (Lp.aestronglyMeasurable (u j)).norm.aemeasurable.pow_const 2 |>.ennreal_ofReal
      have hDw : AEMeasurable (fun x => ENNReal.ofReal D * w x) volume := aemeasurable_const.mul hw
      calc
        _ ≤ ∫⁻ x, ENNReal.ofReal C * (ENNReal.ofReal D * w x + h x) := by
          apply lintegral_mono
          intro x
          have hp := mul_le_mul_of_nonneg_right (hpoint x) (sq_nonneg (‖u j x‖))
          apply (ENNReal.ofReal_le_ofReal hp).trans_eq
          rw [mul_assoc, ENNReal.ofReal_mul hC, add_mul, ENNReal.ofReal_add (mul_nonneg hD (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ENNReal.ofReal_mul hD]
        _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hDw,
            lintegral_const_mul'' _ hw, lintegral_norm_sq, ← ENNReal.ofReal_mul hD]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        ← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg hD (sq_nonneg (‖u j‖))), ← Finset.mul_sum]
      exact mul_le_mul_left' (add_le_add_right
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN hD)) _) _

private theorem exponential_sq_le_of_smoothClusterDistance {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → Spatial)
    (hn : 0 < n) {T a : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (x : Positions n) :
    Real.exp (a * farthestClusterDistance c x hn) ^ 2 ≤
      Real.exp (2 * a * Real.log (Fintype.card ι : ℝ)) *
        (Real.exp (2 * a * (T + 1)) +
          (agmonCutoff hT (smoothClusterDistance c x) * Real.exp (a * smoothClusterDistance c x)) ^ 2) := by
  let ρ := smoothClusterDistance c x
  let d := Real.log (Fintype.card ι : ℝ)
  have hle : Real.exp (a * farthestClusterDistance c x hn) ^ 2 ≤
      Real.exp (2 * a * d) * Real.exp (2 * a * ρ) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have he := mul_le_mul_of_nonneg_left (farthestClusterDistance_le_smooth c x hn) (by positivity : 0 ≤ 2 * a)
    linarith only [he]
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  by_cases h : T + 1 ≤ ρ
  · change Real.exp (2 * a * ρ) ≤ _ + (agmonCutoff hT ρ * Real.exp (a * ρ)) ^ 2
    rw [agmonCutoff_eq_one hT h, one_mul, ← Real.exp_nat_mul]
    push_cast
    rw [← mul_assoc]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · have hnear : Real.exp (2 * a * ρ) ≤ Real.exp (2 * a * (T + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity))
    exact hnear.trans (le_add_of_nonneg_right (sq_nonneg _))

set_option maxHeartbeats 1000000 in
/-- On compact internal shapes at large separation, all normalized ground
states have uniformly bounded exponential moments of both their values and
their closed first derivatives in the farthest-nearest distance. -/
theorem uniform_ground_exponential_jet_on_compact {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) {n : ℕ} (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L M : ℝ, 0 < a ∧ 0 < L ∧ 0 ≤ M ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ u : sobolevGraphClosure n,
      IsClosedFragmentGroundMinimizer m Y n u →
      weightedL2Moment (fun x => Real.exp (a * farthestClusterDistance c x hn)) (fun s : JetIndex n => u.val s)
        ≤ ENNReal.ofReal M := by
  obtain ⟨g, R, L, hg, hR, hRL, hgap⟩ := multiClusterExterior_uniform_closed_form_gap_on_compact m ν hn hnZ hK hne
  obtain ⟨L₁, hL₁, hUpper⟩ := fragmentGroundEnergy_le_clusterThreshold_on_compact m ν n hK
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨U₀, hU₀⟩ := hK.exists_bound_of_continuousOn
    (fragmentThreshold_continuous (nuclearFragment m ν) n).continuousOn
  let Emax := U₀ + 1
  let T := 2 * R + 1 + Real.log ((n : ℝ) + 1)
  have hT : 0 < T := by
    have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
    dsimp only [T]
    linarith
  let H : ℝ := 1 + 12 * (n : ℝ)
  let a := Real.sqrt (g / H)
  have hH : 0 < H := by dsimp only [H]; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hg hH)
  let b := (6 * (n : ℝ)) * a ^ 2
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hbg : b < g := by
    dsimp only [b, a]
    rw [Real.sq_sqrt (div_nonneg hg.le hH.le), ← mul_div_assoc]
    apply (div_lt_iff₀ hH).mpr
    dsimp only [H]
    nlinarith only [hg, mul_nonneg hg.le (Nat.cast_nonneg n)]
  obtain ⟨A, hA, hGrad⟩ := agmonWeight_gradient_sq_le_uniform (n := n) hT ha.le
  let D := Real.exp (2 * a * (T + 1))
  let J := Real.exp (2 * a * Real.log (Fintype.card ι : ℝ))
  let M := A / (g - b)
  let Vmax := 2 * (A + max (Emax + (coulombFormShift m n + 1) + b) 0 * M)
  let N := M + 2 * Vmax + 2 * (A + b * M)
  let Umax := max (2 * (Emax + (coulombFormShift m n + 1))) 0
  have hM : 0 ≤ M := div_nonneg hA (sub_nonneg.mpr hbg.le)
  have hV : 0 ≤ Vmax := by dsimp only [Vmax]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hUmax : 0 ≤ Umax := le_max_right _ _
  refine ⟨a, max L L₁, J * (D * Umax + N), ha, hL₁.trans_le (le_max_right _ _),
    mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (Real.exp_pos _).le hUmax) hN), ?_⟩
  intro Q hQ Y c hY hsep u hu
  have hE : fragmentGroundEnergy m Y n ≤ Emax := by
    apply (hUpper Q hQ Y c hY (fun j k hjk => (le_max_right _ _).trans (hsep hjk))).trans
    exact add_le_add_right ((le_abs_self _).trans (hU₀ Q hQ)) 1
  let ρ (x : Positions n) := smoothClusterDistance c x
  let f (k : ℕ) := agmonWeight ρ hT a k
  let fLim (x : Positions n) := agmonCutoff hT (ρ x) * Real.exp (a * ρ x)
  let U (s : JetIndex n) := u.val s
  have hm : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) :=
    agmonWeight_smooth (smoothClusterDistance_smooth c) (smoothClusterDistance_nonneg c) hT a k
  have hp (k : ℕ) (p : Equiv.Perm (Fin n)) (x : Positions n) : f k (x ∘ p) = f k x :=
    agmonWeight_perm (smoothClusterDistance_perm c) hT a k p x
  have hρD (x : Positions n) (i : Fin n) (j : Fin 3) : |fderiv ℝ ρ x (coordinateDirection i j)| ≤ 1 := by
    simpa only [← Real.norm_eq_abs] using smoothClusterDistance_derivative_le c x i j
  have hfinite (k : ℕ) : weightedL2Moment (f k) U ≤ ENNReal.ofReal N := by
    obtain ⟨B₁, D₁, _, _, hB, hD⟩ := agmonWeight_bounded (smoothClusterDistance_smooth c)
      (smoothClusterDistance_nonneg c) hρD hT ha.le k
    have hB' (x : Positions n) : ‖f k x‖ ≤ B₁ := by simpa only [Real.norm_eq_abs] using hB x
    have hD' (x : Positions n) (i : Fin n) (j : Fin 3) :
        ‖fderiv ℝ (f k) x (coordinateDirection i j)‖ ≤ D₁ := by
      simpa only [Real.norm_eq_abs] using hD x i j
    let v := scalarMultiplier (f k) (hf k) hB' hD' (hp k) u
    have hsupp (x : Positions n) (hx : f k x ≠ 0) : x ∈ multiClusterExteriorRegion R c := by
      have hnT : T < ρ x := lt_of_not_ge fun hxT => hx
        (agmonWeight_eq_zero hT a k x (smoothClusterDistance_nonneg c x) hxT)
      exact exists_far_electron_of_smoothClusterDistance_gt c x hR.le hnT
    have hvext : v ∈ closedMultiClusterExteriorDomain R c :=
      scalarMultiplier_mem_closedMultiClusterExteriorDomain R c (f k) (hf k) hB' hD' (hp k) hsupp u
    have hext := hgap Q hQ Y c hY (fun j l hjl => (le_max_left _ _).trans (hsep hjl)) v hvext
    have hbound : ∀ x, (∑ i, ∑ j : Fin 3, (fderiv ℝ (f k) x (coordinateDirection i j)) ^ 2) ≤
        A + b * f k x ^ 2 := hGrad ρ (smoothClusterDistance_smooth c)
      (smoothClusterDistance_nonneg c) hρD k
    have hAgmon := closedFragmentEnergyForm_scalarMultiplier_le m Y u hu (f k) (hf k) hB' hD' (hp k) hbound
    change closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v ≤
      A * closedMass u + b * closedMass v at hAgmon
    rw [hm, mul_one] at hAgmon
    obtain ⟨hmass, hgraph⟩ := closedAgmon_mass_and_graphNorm_sq_le m Y n v hE hA hb hbg hext hAgmon
    have hmass0 : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
    have hder := lintegral_weighted_jet_sq_le (f k) (hf k) hB' hD' (hp k) u hbound
    change weightedL2Moment (f k) (fun a : Spins n × (Fin n × Fin 3) => u.val (a.1, some a.2)) ≤
      ENNReal.ofReal (2 * (‖v‖ ^ 2 - closedMass v) + 2 * (A * closedMass u + b * closedMass v)) at hder
    rw [hm, mul_one] at hder
    have hder' := hder.trans (ENNReal.ofReal_le_ofReal (show
        2 * (‖v‖ ^ 2 - closedMass v) + 2 * (A + b * closedMass v) ≤ 2 * Vmax + 2 * (A + b * M) by
      linarith only [hgraph, hmass0, mul_le_mul_of_nonneg_left hmass hb]))
    have hvMass : weightedL2Moment (f k) (fun s : Spins n => u.val (s, none)) = ENNReal.ofReal (closedMass v) :=
      (ofReal_closedMass_scalarMultiplier_eq_lintegral (f k) (hf k) hB' hD' (hp k) u).symm
    change weightedL2Moment (f k) (fun s : JetIndex n => u.val s) ≤ _
    rw [weightedL2Moment_graph_split, hvMass]
    rw [show N = M + (2 * Vmax + 2 * (A + b * M)) by dsimp only [N]; ring,
      ENNReal.ofReal_add hM (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal hmass) hder'
  have hlim : weightedL2Moment fLim U ≤ ENNReal.ofReal N :=
    weightedL2_lintegral_sum_le_of_tendsto U f fLim (fun k => (hf k).continuous.aemeasurable)
      (fun x => agmonWeight_tendsto hT a x (smoothClusterDistance_nonneg c x)) hfinite
  have hU : (∑ s, ‖U s‖ ^ 2) ≤ Umax := by
    change (∑ s, ‖u.val s‖ ^ 2) ≤ Umax
    rw [← PiLp.norm_sq_eq_of_L2]
    exact (closedFragmentGroundMinimizer_graphNorm_sq_le m Y n u hu hE).trans (le_max_left _ _)
  have hNear := weightedL2Moment_le_of_sq_le U (fun x => Real.exp (a * farthestClusterDistance c x hn)) fLim
    (Real.exp_pos _).le (Real.exp_pos _).le hU
    (exponential_sq_le_of_smoothClusterDistance c hn hT ha.le)
  refine hNear.trans ?_
  change ENNReal.ofReal J * (ENNReal.ofReal (D * Umax) + weightedL2Moment fLim U) ≤
    ENNReal.ofReal (J * (D * Umax + N))
  calc
    _ ≤ ENNReal.ofReal J * (ENNReal.ofReal (D * Umax) + ENNReal.ofReal N) :=
      mul_le_mul_left' (add_le_add_left hlim _) _
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hUmax) hN,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]

end Isomerization
