import Isomerization.DirichletAgmonIdentity
import Isomerization.ExponentialExteriorTail

open MeasureTheory Set Filter
open scoped BigOperators ENNReal ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

private theorem lintegral_exterior_le_of_cutoff_exponential_moment
    (c : ι → Spatial) (hn : 0 < n) {T a R : ℝ} (hT : 0 < T) (ha : 0 ≤ a)
    (hR : T + 1 + Real.log (Fintype.card ι : ℝ) ≤ 2 * R) (u : sobolevGraphClosure n) :
    (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion R c, ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-4 * a * R + 2 * a * Real.log (Fintype.card ι : ℝ))) *
        weightedL2Moment
          (fun x => agmonCutoff hT (smoothClusterDistance c x) * Real.exp (a * smoothClusterDistance c x))
          (fun j : JetIndex n => u.val j) := by
  let S := multiClusterExteriorRegion (n := n) R c
  let d := Real.log (Fintype.card ι : ℝ)
  let C := Real.exp (-4 * a * R + 2 * a * d)
  let f (x : Positions n) := agmonCutoff hT (smoothClusterDistance c x) * Real.exp (a * smoothClusterDistance c x)
  change (∑ j : JetIndex n, ∫⁻ x in S, ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤
    ENNReal.ofReal C * weightedL2Moment f (fun j : JetIndex n => u.val j)
  rw [weightedL2Moment, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let G (x : Positions n) := ENNReal.ofReal (f x ^ 2 * ‖u.val j x‖ ^ 2)
  calc
    _ ≤ ∫⁻ x in S, ENNReal.ofReal C * G x := by
      refine setLIntegral_mono' (measurableSet_multiClusterExteriorRegion R c) fun x hx => ?_
      have hFar := two_mul_le_farthestClusterDistance_of_mem_exterior c hn hx
      have hNear := farthestClusterDistance_le_smooth c x hn
      have hχ : T + 1 ≤ smoothClusterDistance c x := by
        change T + 1 + d ≤ 2 * R at hR
        change farthestClusterDistance c x hn ≤ smoothClusterDistance c x + d at hNear
        linarith
      have hRho : 2 * R ≤ smoothClusterDistance c x + d := hFar.trans hNear
      have hWeight : 1 ≤ C * f x ^ 2 := by
        dsimp only [C, f]
        rw [agmonCutoff_eq_one hT hχ, one_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_left hRho ha]
      have hPoint : ‖u.val j x‖ ^ 2 ≤ C * (f x ^ 2 * ‖u.val j x‖ ^ 2) := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) hWeight
      dsimp only [G]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hPoint
    _ = ENNReal.ofReal C * (∫⁻ x in S, G x) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * (∫⁻ x, G x) :=
      mul_le_mul_left' (setLIntegral_le_lintegral S G) _

set_option maxHeartbeats 1400000 in
/-- A Dirichlet ground state inherits a uniform exterior graph tail when
its spectral bottom lies within half the full exterior form gap.
The estimate is uniform over all centres and all Dirichlet domains
satisfying these energy bounds. -/
theorem exists_uniform_dirichletGround_exterior_jet_tail_of_gap
    (m : Molecule) (hn : 0 < n) {R g U : ℝ} (hR : 0 < R) (hg : 0 < g) :
    ∃ a R₁ M : ℝ, 0 < a ∧ 0 < R₁ ∧ 0 ≤ M ∧
      ∀ (Y : Configuration m) (c : ι → Spatial) (Ω : Set (Positions n)) (u : sobolevGraphClosure n),
        u ∈ closedDirichletFormDomain Ω → closedMass u = 1 →
        closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y Ω →
        fragmentGroundEnergy m Y n ≤ U →
        closedDirichletGroundEnergy m Y Ω ≤ fragmentGroundEnergy m Y n + g / 2 →
        (∀ v ∈ closedMultiClusterExteriorDomain (n := n) R c,
          (fragmentGroundEnergy m Y n + g) * closedMass v ≤ closedFragmentEnergyForm m Y n v) →
        ∀ R' ≥ R₁, (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion R' c,
          ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal (Real.exp (-4 * a * R') * M) := by
  let T := 2 * R + 1 + Real.log ((n : ℝ) + 1)
  have hT : 0 < T := by
    have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
    dsimp only [T]
    linarith
  let d := Real.log (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Real.log_nonneg (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι))
  let H : ℝ := 1 + 12 * (n : ℝ)
  have hH : 0 < H := by dsimp only [H]; positivity
  let a := Real.sqrt ((g / 2) / H)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos (by positivity) hH)
  let b := 6 * (n : ℝ) * a ^ 2
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hbg : b < g / 2 := by
    dsimp only [b, a]
    rw [Real.sq_sqrt (div_nonneg (by positivity) hH.le), ← mul_div_assoc]
    apply (div_lt_iff₀ hH).mpr
    dsimp only [H]
    nlinarith only [hg, mul_nonneg hg.le (Nat.cast_nonneg n)]
  let b' := b + g / 2
  have hb' : 0 ≤ b' := by dsimp only [b']; positivity
  have hb'g : b' < g := by dsimp only [b']; linarith
  obtain ⟨A, hA, hGrad⟩ := agmonWeight_gradient_sq_le_uniform (n := n) hT ha.le
  let W := A / (g - b')
  let V := 2 * (A + max (U + (coulombFormShift m n + 1) + b') 0 * W)
  let N := W + (2 * V + 2 * (A + b * W))
  have hW : 0 ≤ W := div_nonneg hA (sub_nonneg.mpr hb'g.le)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨a, (T + 1 + d) / 2, Real.exp (2 * a * d) * N, ha, by positivity, by positivity, ?_⟩
  intro Y c Ω u hu hm he hU hClose hExterior R' hR'
  let ρ (x : Positions n) := smoothClusterDistance c x
  let f (k : ℕ) := agmonWeight ρ hT a k
  let fLim (x : Positions n) := agmonCutoff hT (ρ x) * Real.exp (a * ρ x)
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) :=
    agmonWeight_smooth (smoothClusterDistance_smooth c) (smoothClusterDistance_nonneg c) hT a k
  have hp (k : ℕ) (p : Equiv.Perm (Fin n)) (x : Positions n) : f k (x ∘ p) = f k x :=
    agmonWeight_perm (smoothClusterDistance_perm c) hT a k p x
  have hρD (x : Positions n) (i : Fin n) (j : Fin 3) : |fderiv ℝ ρ x (coordinateDirection i j)| ≤ 1 := by
    simpa only [← Real.norm_eq_abs] using smoothClusterDistance_derivative_le c x i j
  have hFinite (k : ℕ) : weightedL2Moment (f k) (fun j : JetIndex n => u.val j) ≤ ENNReal.ofReal N := by
    obtain ⟨B₁, D₁, _, _, hB₁, hD₁⟩ := agmonWeight_bounded (smoothClusterDistance_smooth c)
      (smoothClusterDistance_nonneg c) hρD hT ha.le k
    have hB (x : Positions n) : ‖f k x‖ ≤ B₁ := by simpa only [Real.norm_eq_abs] using hB₁ x
    have hD (x : Positions n) (i : Fin n) (j : Fin 3) :
        ‖fderiv ℝ (f k) x (coordinateDirection i j)‖ ≤ D₁ := by
      simpa only [Real.norm_eq_abs] using hD₁ x i j
    let v := scalarMultiplier (f k) (hf k) hB hD (hp k) u
    have hsupp (x : Positions n) (hx : f k x ≠ 0) : x ∈ multiClusterExteriorRegion R c := by
      have hnT : T < ρ x := lt_of_not_ge fun hxT => hx
        (agmonWeight_eq_zero hT a k x (smoothClusterDistance_nonneg c x) hxT)
      exact exists_far_electron_of_smoothClusterDistance_gt c x hR.le hnT
    have hv : v ∈ closedMultiClusterExteriorDomain R c :=
      scalarMultiplier_mem_closedMultiClusterExteriorDomain R c (f k) (hf k) hB hD (hp k) hsupp u
    have hGradk : ∀ x, (∑ i, ∑ j : Fin 3, (fderiv ℝ (f k) x (coordinateDirection i j)) ^ 2) ≤
        A + b * f k x ^ 2 := hGrad ρ (smoothClusterDistance_smooth c)
      (smoothClusterDistance_nonneg c) hρD k
    have hDiri := closedDirichlet_groundMinimizer_scalarMultiplier_agmon_le m Y hu hm he
      (f k) (hf k) hB hD (hp k) hGradk
    change closedFragmentEnergyForm m Y n v - closedDirichletGroundEnergy m Y Ω * closedMass v ≤
      A * closedMass u + b * closedMass v at hDiri
    rw [hm, mul_one] at hDiri
    have hmass0 : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
    have hAgmon : closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v ≤
        A + b' * closedMass v := by
      dsimp only [b']
      linarith only [hDiri, mul_le_mul_of_nonneg_right hClose hmass0]
    obtain ⟨hmass, hgraph⟩ := closedAgmon_mass_and_graphNorm_sq_le m Y n v hU hA hb' hb'g
      (hExterior v hv) hAgmon
    have hDer := lintegral_weighted_jet_sq_le (f k) (hf k) hB hD (hp k) u hGradk
    change weightedL2Moment (f k) (fun j : Spins n × (Fin n × Fin 3) => u.val (j.1, some j.2)) ≤
      ENNReal.ofReal (2 * (‖v‖ ^ 2 - closedMass v) + 2 * (A * closedMass u + b * closedMass v)) at hDer
    rw [hm, mul_one] at hDer
    have hDer' := hDer.trans (ENNReal.ofReal_le_ofReal (show
        2 * (‖v‖ ^ 2 - closedMass v) + 2 * (A + b * closedMass v) ≤ 2 * V + 2 * (A + b * W) by
      linarith only [hgraph, hmass0, mul_le_mul_of_nonneg_left hmass hb]))
    have hMass : weightedL2Moment (f k) (fun s : Spins n => u.val (s, none)) =
        ENNReal.ofReal (closedMass v) :=
      (ofReal_closedMass_scalarMultiplier_eq_lintegral (f k) (hf k) hB hD (hp k) u).symm
    have hSplit : weightedL2Moment (f k) (fun j : JetIndex n => u.val j) =
        weightedL2Moment (f k) (fun s : Spins n => u.val (s, none)) +
        weightedL2Moment (f k) (fun j : Spins n × (Fin n × Fin 3) => u.val (j.1, some j.2)) := by
      unfold weightedL2Moment
      simp only [JetIndex, Fintype.sum_prod_type, Fintype.sum_option, Finset.sum_add_distrib]
    rw [hSplit, hMass, show N = W + (2 * V + 2 * (A + b * W)) from rfl,
      ENNReal.ofReal_add hW (by positivity)]
    exact add_le_add (ENNReal.ofReal_le_ofReal hmass) hDer'
  have hLim : weightedL2Moment fLim (fun j : JetIndex n => u.val j) ≤ ENNReal.ofReal N :=
    weightedL2_lintegral_sum_le_of_tendsto (fun j : JetIndex n => u.val j) f fLim
      (fun k => (hf k).continuous.aemeasurable)
      (fun x => agmonWeight_tendsto hT a x (smoothClusterDistance_nonneg c x)) hFinite
  have hfar : T + 1 + d ≤ 2 * R' := by linarith only [hR']
  have hBound := lintegral_exterior_le_of_cutoff_exponential_moment c hn hT ha.le hfar u
  refine hBound.trans ?_
  change ENNReal.ofReal (Real.exp (-4 * a * R' + 2 * a * d)) * weightedL2Moment fLim _ ≤ _
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-4 * a * R' + 2 * a * d)) * ENNReal.ofReal N :=
      mul_le_mul_left' hLim _
    _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.exp_add, mul_assoc]

end Isomerization
