import Isomerization.Coulomb
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory Metric
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

/-- The local integrability of the Coulomb kernel in dimension three. -/
theorem integrableOn_inv_norm_spatial (R : ℝ) :
    IntegrableOn (fun z : Spatial => ‖z‖⁻¹) (closedBall 0 R) := by
  apply (integrable_indicator_iff isClosed_closedBall.measurableSet).mp
  let f : ℝ → ℝ := (Iic R).indicator fun r => r⁻¹
  have h : Integrable (fun z : Spatial => f ‖z‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure Spatial)).mpr
    have hdim : Module.finrank ℝ Spatial - 1 = 2 := by simp
    rw [hdim]
    have hb : IntegrableOn (fun r : ℝ => r) (Iic R) (volume.restrict (Ioi 0)) := by
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
      exact (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        (fun _ hr => ⟨hr.2.le, hr.1⟩)
    refine (hb.integrable_indicator measurableSet_Iic).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hr
    by_cases hR : r ≤ R
    · have hr' : r ∈ Iic R := hR
      simp only [f, indicator_of_mem hr', smul_eq_mul]
      field_simp
    · have hr' : r ∉ Iic R := hR
      simp only [f, indicator_of_notMem hr', smul_zero]
  refine h.congr (.of_forall fun z => ?_)
  by_cases hz : ‖z‖ ≤ R
  · have hz' : z ∈ closedBall (0 : Spatial) R := by simpa using hz
    simp [f, hz, hz']
  · have hz' : z ∉ closedBall (0 : Spatial) R := by simpa using hz
    simp [f, hz, hz']

theorem continuous_compact_mass_integrable {n : ℕ} {f : Positions n → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖f x‖ ^ 2) := by
  exact (hf.norm.pow _).integrable_of_hasCompactSupport
    (hc.norm.mono fun x => by simp)

/-- The sum of squared directional derivatives is an integrable kinetic
density on a compactly supported smooth spin component. -/
theorem smooth_compact_kinetic_integrable {n : ℕ} {f : Positions n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => ∑ i : Fin n, ∑ k : Fin 3,
      ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2) := by
  apply integrable_finset_sum
  intro i _
  apply integrable_finset_sum
  intro k _
  exact continuous_compact_mass_integrable
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ (coordinateDirection i k))

private theorem integrable_cutoff_translated_kernel {F : Type*}
    [NormedAddCommGroup F] [MeasureSpace F] [BorelSpace F]
    [ProperSpace F] [IsLocallyFiniteMeasure (volume : Measure F)]
    [SigmaFinite (volume : Measure F)]
    (center : F → Spatial) (hcenter : Continuous center) (L R : ℝ) :
    Integrable (fun p : Spatial × F =>
      (closedBall (0 : F) R).indicator
        (fun y => (closedBall (0 : Spatial) L).indicator
          (fun z => ‖z‖⁻¹) (p.1 - center y)) p.2) := by
  let H := (closedBall (0 : Spatial) L).indicator (fun z => ‖z‖⁻¹)
  let K := closedBall (0 : F) R
  let G : Spatial × F → ℝ :=
    fun p => K.indicator (fun y => H (p.1 - center y)) p.2
  change Integrable G
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet
  have hH : Integrable H :=
    (integrableOn_inv_norm_spatial L).integrable_indicator isClosed_closedBall.measurableSet
  have hmH : Measurable H :=
    (continuous_norm.measurable.inv).indicator isClosed_closedBall.measurableSet
  have hmG : Measurable G := by
    rw [show G = (Prod.snd ⁻¹' K).indicator (fun p => H (p.1 - center p.2)) by
      funext p
      by_cases hp : p.2 ∈ K <;> simp [G, hp]]
    exact (hmH.comp (measurable_fst.sub (hcenter.measurable.comp measurable_snd))).indicator
      (measurable_snd hK)
  apply (integrable_prod_iff' hmG.aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro y
    by_cases hy : y ∈ K
    · simpa only [G, indicator_of_mem hy, sub_eq_add_neg] using
        hH.comp_add_right (-center y)
    · simp [G, indicator_of_notMem hy]
  · have hi (y : F) : (∫ z : Spatial, ‖G (z, y)‖) =
        K.indicator (fun _ => ∫ z : Spatial, ‖H z‖) y := by
      by_cases hy : y ∈ K
      · simp only [G, indicator_of_mem hy, sub_eq_add_neg]
        exact integral_add_right_eq_self (fun z : Spatial => ‖H z‖) (-center y)
      · simp [G, indicator_of_notMem hy]
    simp_rw [hi]
    have hfin : (volume : Measure F) K ≠ ⊤ :=
      (isCompact_closedBall (0 : F) R).measure_lt_top.ne
    exact (integrableOn_const hfin).integrable_indicator hK

private theorem exists_compact_bounds {n : ℕ} {g : Positions n → ℝ}
    (hc : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x, g x ≠ 0 → ‖x‖ ≤ R) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isBounded
  refine ⟨max 0 R, le_max_left .., ?_⟩
  intro x hx
  have hx' := hR (subset_tsupport (f := g) hx)
  rw [mem_closedBall_zero_iff] at hx'
  exact hx'.trans (le_max_right ..)

private theorem integrable_weighted_distance_split {n : ℕ} (i : Fin (n + 1))
    {g : Positions (n + 1) → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (center : Positions n → Spatial) (hcenter : Continuous center)
    (B : ℝ) (hB : ∀ y, ‖y‖ ≤ B → ‖center y‖ ≤ B) (hBpos : 0 ≤ B)
    (hsupp : ∀ x, g x ≠ 0 → ‖x‖ ≤ B) :
    Integrable (fun x => invDistance (x i) (center (fun j => x (i.succAbove j))) * g x) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hg
  have hMnonneg : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  let K := closedBall (0 : Positions n) B
  let H := (closedBall (0 : Spatial) (2 * B)).indicator (fun z => ‖z‖⁻¹)
  let G : Spatial × Positions n → ℝ :=
    fun p => K.indicator (fun y => H (p.1 - center y)) p.2
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Spatial) i
  have hp : MeasurePreserving split :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Spatial) i
  have hG : Integrable G := integrable_cutoff_translated_kernel center hcenter (2 * B) B
  have hmaj : Integrable (fun x => M * G (split x)) :=
    ((hp.integrable_comp_emb split.measurableEmbedding).mpr hG).const_mul M
  refine hmaj.mono' (Measurable.aestronglyMeasurable ?_) (.of_forall fun x => ?_)
  · have hmeas : Measurable (fun x : Positions (n + 1) =>
        center (fun j => x (i.succAbove j))) :=
      hcenter.measurable.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply _)
    exact ((measurable_pi_apply i).dist hmeas).inv.mul hg.measurable
  · change ‖invDistance (x i) (center (fun j => x (i.succAbove j))) * g x‖ ≤ M * G (split x)
    have hnonneg : 0 ≤ G (split x) := by
      apply indicator_nonneg
      intro y _
      apply indicator_nonneg
      intro z _
      exact inv_nonneg.mpr (norm_nonneg z)
    by_cases hx : g x = 0
    · simpa only [hx, mul_zero, norm_zero] using mul_nonneg hMnonneg hnonneg
    have hxB := hsupp x hx
    let y : Positions n := fun j => x (i.succAbove j)
    have hy : ‖y‖ ≤ B := (pi_norm_le_iff_of_nonneg hBpos).mpr fun j =>
      (norm_le_pi_norm x (i.succAbove j)).trans hxB
    have hyK : y ∈ K := mem_closedBall_zero_iff.mpr hy
    have hzL : x i - center y ∈ closedBall (0 : Spatial) (2 * B) := by
      apply mem_closedBall_zero_iff.mpr
      calc
        ‖x i - center y‖ ≤ ‖x i‖ + ‖center y‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add ((norm_le_pi_norm x i).trans hxB) (hB y hy)
        _ = 2 * B := (two_mul B).symm
    change ‖invDistance (x i) (center y) * g x‖ ≤
      M * K.indicator (fun w => H (x i - center w)) y
    rw [indicator_of_mem hyK, show H (x i - center y) = ‖x i - center y‖⁻¹
      from indicator_of_mem hzL _, invDistance, dist_eq_norm_sub, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM x) (inv_nonneg.mpr (norm_nonneg _))

/-- An electron--nucleus Coulomb term times a continuous compactly supported
weight is genuinely integrable on the full electronic configuration space. -/
theorem integrable_weighted_electron_nucleus {n : ℕ} (i : Fin n) (a : Spatial)
    {g : Positions n → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => invDistance (x i) a * g x) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨R, hR, hs⟩ := exists_compact_bounds hc
    exact integrable_weighted_distance_split i hg hc (fun _ => a) continuous_const
      (max R ‖a‖) (fun _ _ => le_max_right ..) (hR.trans (le_max_left ..))
      (fun x hx => (hs x hx).trans (le_max_left ..))

/-- The corresponding electron--electron Coulomb term is integrable,
including when the two labels coincide under the chosen total-field convention. -/
theorem integrable_weighted_electron_electron {n : ℕ} (i j : Fin n)
    {g : Positions n → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => invDistance (x i) (x j) * g x) := by
  by_cases hij : i = j
  · subst j
    simp [invDistance]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) (Ne.symm hij)
    obtain ⟨R, hR, hs⟩ := exists_compact_bounds hc
    exact integrable_weighted_distance_split i hg hc (fun y => y k) (continuous_apply k)
      R (fun y hy => (norm_le_pi_norm y k).trans hy) hR hs

theorem integrable_potential_weight (m : Molecule) (Y : Configuration m)
    {g : Positions m.electrons → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => potential m Y x * g x) := by
  simp only [potential, sub_mul, add_mul]
  apply Integrable.sub
  · apply Integrable.add (hg.integrable_of_hasCompactSupport hc |>.const_mul _)
    simp only [repulsionSum, Finset.sum_mul]
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    by_cases hij : i < j
    · simpa [hij] using integrable_weighted_electron_electron i j hg hc
    · simp [hij]
  · simp only [Finset.sum_mul]
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro a _
    simp only [mul_assoc]
    exact (integrable_weighted_electron_nucleus i (Y.val a) hg hc).const_mul _

/-- Every spin component of the displayed Coulomb-form integral in the
definition of the variational energy is absolutely integrable. -/
theorem testState_integrable_energy_density (m : Molecule) (Y : Configuration m)
    {ψ : Spinor m.electrons} (hψ : testState ψ) (s : Spins m.electrons) :
    Integrable (fun x => (∑ i, ∑ k, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2) +
      potential m Y x * ‖ψ s x‖ ^ 2) := by
  obtain ⟨hsmooth, hsupp⟩ := hψ.2.1 s
  exact (smooth_compact_kinetic_integrable hsmooth hsupp).add
    (integrable_potential_weight m Y (hsmooth.continuous.norm.pow 2)
      (hsupp.norm.mono fun _ => by simp))

end Isomerization
