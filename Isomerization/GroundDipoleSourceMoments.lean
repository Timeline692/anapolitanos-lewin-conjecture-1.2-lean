import Isomerization.FragmentRigidCutoff
import Isomerization.PolynomialJetMoments
import Isomerization.DipoleVariance

open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1500000

private theorem farthest_zeroCluster_eq_norm {n : ℕ} (hn : 0 < n) (x : Positions n) :
    farthestClusterDistance (fun _ : Unit => (0 : Spatial)) x hn = ‖x‖ := by
  have hNear (z : Spatial) : nearestClusterDistance (fun _ : Unit => (0 : Spatial)) z = ‖z‖ := by
    simp [nearestClusterDistance, Finset.univ_unique, dist_zero_right]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    rw [hNear]
    exact norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (farthestClusterDistance_nonneg _ x hn)).mpr
    intro i
    rw [← hNear]
    exact Finset.le_sup' (fun j : Fin n => nearestClusterDistance (fun _ : Unit => (0 : Spatial)) (x j))
      (Finset.mem_univ i)

private theorem stronglyMeasurable_exponentialJet {n : ℕ} (a : ℝ) (g : SpinorL2 n) :
    StronglyMeasurable (fun x : Positions n => Real.exp (a * ‖x‖) • g x) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable.smul
    (Lp.stronglyMeasurable g)

/-- The actual ground values on an isolated molecular fragment retain their
square integrability under a positive exponential weight in body coordinates. -/
theorem exists_ground_exponentialValues_memLp (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hn : 0 < n) (hnZ : n ≤ m.electrons) :
    ∃ a : ℝ, 0 < a ∧ ∀ (u : sobolevGraphClosure n), IsClosedFragmentGroundMinimizer m Y n u →
      ∀ s : Spins n, MemLp (fun x => Real.exp (a * ‖x‖) • u.val (s, none) x) 2 volume := by
  let ν : Fin m.nuclei → Unit := fun _ => ()
  let Q (j : Unit) := nuclearFragmentConfiguration m Y ν j
  obtain ⟨a, L, M, ha, _, _, hexp⟩ := uniform_ground_exponential_jet_on_compact
    m ν hn hnZ (K := {Q}) isCompact_singleton (singleton_nonempty _)
  refine ⟨a, ha, fun u hu s => ?_⟩
  have hQ : ∀ j : Unit, nuclearFragmentConfiguration m Y ν j =
      translate (nuclearFragment m ν j) 0 (Q j) := by
    intro j
    apply Subtype.ext
    funext i
    simp [Q, translate]
  have hSep : Pairwise fun j k : Unit => L ≤ dist (0 : Spatial) 0 :=
    fun j k hjk => (hjk (Subsingleton.elim j k)).elim
  have hM := hexp Q (mem_singleton _) Y (fun _ : Unit => 0) hQ hSep u hu
  have hsum : weightedL2Moment (fun x => Real.exp (a * ‖x‖)) (fun j : JetIndex n => u.val j)
      ≤ ENNReal.ofReal M := by
    simpa only [farthest_zeroCluster_eq_norm hn] using hM
  have hsingle : (∫⁻ x, ENNReal.ofReal (Real.exp (a * ‖x‖) ^ 2 * ‖u.val (s, none) x‖ ^ 2)) < ∞ :=
    lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ (s, none))).trans hsum)
      ENNReal.ofReal_lt_top
  let g (x : Positions n) := Real.exp (a * ‖x‖) • u.val (s, none) x
  have hg : StronglyMeasurable g := stronglyMeasurable_exponentialJet a (u.val (s, none))
  apply (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
  refine ⟨(hg.measurable.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he (x : Positions n) :
      ‖‖g x‖ ^ 2‖ = Real.exp (a * ‖x‖) ^ 2 * ‖u.val (s, none) x‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ‖Real.exp (a * ‖x‖) • u.val (s, none) x‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), mul_pow]
  simpa only [he] using hsingle

theorem norm_electronicDipoleInteraction_bound {n k : ℕ} (e d₁ d₂ : Spatial)
    (x : Positions n) (y : Positions k) :
    ‖electronicDipoleInteraction e d₁ d₂ (x, y)‖ ≤
      (1 + 3 * ‖e‖ ^ 2) * ((‖d₁‖ + (n : ℝ) * ‖x‖) * (‖d₂‖ + (k : ℝ) * ‖y‖)) := by
  let a := d₁ - ∑ i : Fin n, x i
  let b := d₂ - ∑ j : Fin k, y j
  have ha : ‖a‖ ≤ ‖d₁‖ + (n : ℝ) * ‖x‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    exact (norm_sum_le _ _).trans (by simpa using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => norm_le_pi_norm x i))
  have hb : ‖b‖ ≤ ‖d₂‖ + (k : ℝ) * ‖y‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    exact (norm_sum_le _ _).trans (by simpa using
      (Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => norm_le_pi_norm y j))
  change ‖inner ℝ a b - 3 * inner ℝ e a * inner ℝ e b‖ ≤ _
  have hthree : ‖(3 : ℝ)‖ = 3 := Real.norm_of_nonneg (by norm_num)
  calc
    _ ≤ ‖inner ℝ a b‖ + 3 * ‖inner ℝ e a‖ * ‖inner ℝ e b‖ := by
      simpa only [norm_mul, hthree] using norm_sub_le (inner ℝ a b) (3 * inner ℝ e a * inner ℝ e b)
    _ ≤ ‖a‖ * ‖b‖ + 3 * (‖e‖ * ‖a‖) * (‖e‖ * ‖b‖) := by
      gcongr <;> apply norm_inner_le_norm
    _ = (1 + 3 * ‖e‖ ^ 2) * (‖a‖ * ‖b‖) := by ring
    _ ≤ _ := by gcongr

theorem affine_mul_exp_half_le {a d N t : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hN : 0 ≤ N) (ht : 0 ≤ t) :
    (d + N * t) * Real.exp (a / 2 * t) ≤
      (d + N / (a / 2)) * Real.exp (a * t) := by
  have hh : 0 < a / 2 := by positivity
  have he : 1 ≤ Real.exp (a / 2 * t) := Real.one_le_exp (mul_nonneg hh.le ht)
  have hte : a / 2 * t ≤ Real.exp (a / 2 * t) := by
    simpa using Real.pow_div_factorial_le_exp (a / 2 * t) (mul_nonneg hh.le ht) 1
  have ht' : N * t ≤ N / (a / 2) * Real.exp (a / 2 * t) := by
    calc
      _ ≤ N * (Real.exp (a / 2 * t) / (a / 2)) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hh).mpr (by rwa [mul_comm])) hN
      _ = _ := by ring
  have heq : Real.exp (a * t) = Real.exp (a / 2 * t) * Real.exp (a / 2 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (d * Real.exp (a / 2 * t) + (N / (a / 2)) * Real.exp (a / 2 * t)) *
      Real.exp (a / 2 * t) :=
        mul_le_mul_of_nonneg_right (add_le_add (le_mul_of_one_le_right hd he) ht') (Real.exp_nonneg _)
    _ = _ := by rw [heq]; ring

/-- The actual dipole multiplier preserves an exponential moment of
products of two exponentially localized electronic states, with half the original rates. -/
theorem memLp_exponential_electronicDipoleInteraction_product {n k : ℕ}
    (e d₁ d₂ : Spatial) (u : SpinorL2 n) (v : SpinorL2 k) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hu : MemLp (fun x => Real.exp (a * ‖x‖) • u x) 2 volume)
    (hv : MemLp (fun y => Real.exp (b * ‖y‖) • v y) 2 volume) :
    MemLp (fun p : Positions n × Positions k =>
      Real.exp (a / 2 * ‖p.1‖ + b / 2 * ‖p.2‖) •
        (electronicDipoleInteraction e d₁ d₂ p • (u p.1 * v p.2))) 2 volume := by
  let U (x : Positions n) := Real.exp (a * ‖x‖) • u x
  let V (y : Positions k) := Real.exp (b * ‖y‖) • v y
  let D₁ := ‖d₁‖ + (n : ℝ) / (a / 2)
  let D₂ := ‖d₂‖ + (k : ℝ) / (b / 2)
  let C := 1 + 3 * ‖e‖ ^ 2
  have hP : MemLp (fun p : Positions n × Positions k => U p.1 * V p.2) 2 volume := by
    rw [Measure.volume_eq_prod]
    have hmeas : StronglyMeasurable (fun p : Positions n × Positions k => U p.1 * V p.2) :=
      ((stronglyMeasurable_exponentialJet a u).comp_measurable measurable_fst).mul
        ((stronglyMeasurable_exponentialJet b v).comp_measurable measurable_snd)
    apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
    simpa only [norm_mul, mul_pow] using
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).mul_prod
        ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv)
  have hW := (continuous_electronicDipoleInteraction (n := n) (k := k) e d₁ d₂).stronglyMeasurable
  have hexp : Continuous (fun p : Positions n × Positions k =>
      Real.exp (a / 2 * ‖p.1‖ + b / 2 * ‖p.2‖)) :=
    Real.continuous_exp.comp
      ((continuous_const.mul continuous_fst.norm).add (continuous_const.mul continuous_snd.norm))
  apply hP.of_le_mul (c := C * (D₁ * D₂))
  · exact (hexp.stronglyMeasurable.smul (hW.smul
      (((Lp.stronglyMeasurable u).comp_measurable measurable_fst).mul
        ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)))).aestronglyMeasurable
  · apply Eventually.of_forall
    rintro ⟨x, y⟩
    let l := Real.exp (a / 2 * ‖x‖)
    let r := Real.exp (b / 2 * ‖y‖)
    let A := ‖d₁‖ + (n : ℝ) * ‖x‖
    let B := ‖d₂‖ + (k : ℝ) * ‖y‖
    have hl : A * l ≤ D₁ * Real.exp (a * ‖x‖) :=
      affine_mul_exp_half_le ha (norm_nonneg _) (by positivity) (norm_nonneg _)
    have hr : B * r ≤ D₂ * Real.exp (b * ‖y‖) :=
      affine_mul_exp_half_le hb (norm_nonneg _) (by positivity) (norm_nonneg _)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hprod : 0 ≤ l * r := by dsimp [l, r]; positivity
    have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
    change ‖Real.exp (a / 2 * ‖x‖ + b / 2 * ‖y‖) •
      (electronicDipoleInteraction e d₁ d₂ (x, y) • (u x * v y))‖ ≤
      C * (D₁ * D₂) * ‖U x * V y‖
    rw [Real.exp_add, norm_smul, norm_smul, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [norm_mul]
    change (l * r) * (‖electronicDipoleInteraction e d₁ d₂ (x, y)‖ * (‖u x‖ * ‖v y‖)) ≤ _
    calc
      _ ≤ (l * r) * ((C * (A * B)) * (‖u x‖ * ‖v y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_electronicDipoleInteraction_bound e d₁ d₂ x y)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hprod
      _ = C * ((A * l) * (B * r)) * (‖u x‖ * ‖v y‖) := by ring
      _ ≤ C * ((D₁ * Real.exp (a * ‖x‖)) * (D₂ * Real.exp (b * ‖y‖))) * (‖u x‖ * ‖v y‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hl hr (mul_nonneg hB (Real.exp_nonneg _))
            (mul_nonneg hD₁ (Real.exp_nonneg _))) hC) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by
        simp only [U, V, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        ring

/-- For each isolated pair of Coulomb fragments the physical dipole source
on every product of exact normalized ground states has a positive exponential moment. -/
theorem exists_groundProduct_dipole_source_exponential_memLp
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hnZ : n ≤ m₁.electrons) (hkZ : k ≤ m₂.electrons) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (u : sobolevGraphClosure n) (v : sobolevGraphClosure k),
      IsClosedFragmentGroundMinimizer m₁ Y₁ n u → IsClosedFragmentGroundMinimizer m₂ Y₂ k v →
      ∀ (s : Spins n) (t : Spins k) (e d₁ d₂ : Spatial),
        MemLp (fun p : Positions n × Positions k =>
          Real.exp (a / 2 * ‖p.1‖ + b / 2 * ‖p.2‖) •
            (electronicDipoleInteraction e d₁ d₂ p • (u.val (s, none) p.1 * v.val (t, none) p.2)))
          2 volume := by
  obtain ⟨a, ha, hU⟩ := exists_ground_exponentialValues_memLp m₁ Y₁ hn hnZ
  obtain ⟨b, hb, hV⟩ := exists_ground_exponentialValues_memLp m₂ Y₂ hk hkZ
  exact ⟨a, b, ha, hb, fun u v hu hv s t e d₁ d₂ =>
    memLp_exponential_electronicDipoleInteraction_product e d₁ d₂ (u.val (s, none)) (v.val (t, none))
      ha hb (hU u hu s) (hV v hv t)⟩

/-- The same moment holds on finite linear combinations of the ground
products, with a single pair of decay rates for the two fixed fragments. -/
theorem exists_groundProduct_dipole_source_exponential_finiteSum_memLp
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hnZ : n ≤ m₁.electrons) (hkZ : k ≤ m₂.electrons)
    {ι : Type*} :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (I : Finset ι) (c : ι → ℂ) (u : ι → sobolevGraphClosure n) (v : ι → sobolevGraphClosure k),
        (∀ i ∈ I, IsClosedFragmentGroundMinimizer m₁ Y₁ n (u i)) →
        (∀ i ∈ I, IsClosedFragmentGroundMinimizer m₂ Y₂ k (v i)) →
        ∀ (s : Spins n) (t : Spins k) (e d₁ d₂ : Spatial),
          MemLp (fun p : Positions n × Positions k =>
            Real.exp (a / 2 * ‖p.1‖ + b / 2 * ‖p.2‖) •
              (electronicDipoleInteraction e d₁ d₂ p •
                (∑ i ∈ I, c i * ((u i).val (s, none) p.1 * (v i).val (t, none) p.2)))) 2 volume := by
  obtain ⟨a, b, ha, hb, h⟩ :=
    exists_groundProduct_dipole_source_exponential_memLp m₁ Y₁ m₂ Y₂ hn hk hnZ hkZ
  refine ⟨a, b, ha, hb, fun I c u v hu hv s t e d₁ d₂ => ?_⟩
  let term (i : ι) (p : Positions n × Positions k) :=
    c i * (Real.exp (a / 2 * ‖p.1‖ + b / 2 * ‖p.2‖) •
      (electronicDipoleInteraction e d₁ d₂ p • ((u i).val (s, none) p.1 * (v i).val (t, none) p.2)))
  have hTerm (i : ι) (hi : i ∈ I) : MemLp (term i) 2 volume :=
    (h (u i) (v i) (hu i hi) (hv i hi) s t e d₁ d₂).const_mul (c i)
  refine MemLp.ae_eq (Eventually.of_forall fun p => ?_) (memLp_finset_sum I hTerm)
  simp only [term, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Isomerization
