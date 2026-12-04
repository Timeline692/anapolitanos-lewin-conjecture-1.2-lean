import Isomerization.ClosedCutoffEstimates
import Isomerization.PhysicalLabelledOverlapCutoff

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Some electron is in the inner ball of either distinguished cluster. -/
def labelledOccupiedRegion (L : ℝ) (c : ι → Spatial) (a b : ι) : Set (Positions n) :=
  {x | ∃ i : Fin n, dist (x i) (c a) ≤ L ∨ dist (x i) (c b) ≤ L}

omit [Fintype ι] in theorem measurableSet_labelledOccupiedRegion (L : ℝ) (c : ι → Spatial) (a b : ι) :
    MeasurableSet (labelledOccupiedRegion (n := n) L c a b) := by
  have hEq : labelledOccupiedRegion (n := n) L c a b =
      ⋃ i : Fin n, {x : Positions n | dist (x i) (c a) ≤ L} ∪
        {x : Positions n | dist (x i) (c b) ≤ L} := by
    ext x
    simp [labelledOccupiedRegion]
  rw [hEq]
  exact MeasurableSet.iUnion fun i =>
    ((isClosed_le ((continuous_apply i).dist continuous_const) continuous_const).measurableSet).union
      ((isClosed_le ((continuous_apply i).dist continuous_const) continuous_const).measurableSet)

/-- Outside the exterior region every electron can be assigned to a close centre.
An electron in a distinguished inner ball can be assigned to that centre. -/
theorem exists_occupied_assignment_of_not_mem_exterior {L : ℝ} (hL : 0 ≤ L)
    (c : ι → Spatial) (a b : ι) {x : Positions n}
    (hx : x ∈ labelledOccupiedRegion L c a b)
    (hNear : x ∉ multiClusterExteriorRegion (L / 2) c) :
    ∃ ℓ : Fin n → ι, (∃ i, ℓ i = a ∨ ℓ i = b) ∧ x ∈ closedBall (c ∘ ℓ) L := by
  classical
  obtain ⟨i₀, hi₀⟩ := hx
  obtain ⟨a₀, hOcc, hDist⟩ : ∃ a₀, (a₀ = a ∨ a₀ = b) ∧ dist (x i₀) (c a₀) ≤ L := by
    rcases hi₀ with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨b, Or.inr rfl, h⟩
  have hCover (i : Fin n) : ∃ j, dist (x i) (c j) ≤ L := by
    by_contra! h
    apply hNear
    exact ⟨i, fun j => by linarith [h j]⟩
  choose near hnear using hCover
  let ℓ (i : Fin n) := if i = i₀ then a₀ else near i
  refine ⟨ℓ, ⟨i₀, by simpa [ℓ] using hOcc⟩, mem_closedBall.mpr ?_⟩
  apply (dist_pi_le_iff hL).2
  intro i
  by_cases hi : i = i₀
  · simpa [ℓ, hi] using hDist
  · simpa [ℓ, hi] using hnear i

/-- The squared spin amplitude integrates to the closed physical mass. -/
theorem closedMassOn_eq_integral_spinMassAmplitude_sq (u : sobolevGraphClosure n)
    (A : Set (Positions n)) :
    closedMassOn A u = ∫ x in A, spinMassAmplitude (fun s x => u.val (s, none) x) x ^ 2 := by
  simp only [closedMassOn, spinMassAmplitude, spinMassDensity,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (integral_finset_sum _ fun s _ => (spinorL2_integrable_norm_sq (u.val (s, none))).integrableOn).symm

private def closedPhysicalMassMeasure (u : sobolevGraphClosure n) : Measure (Positions n) :=
  volume.withDensity (fun x => ENNReal.ofReal (spinMassAmplitude (fun s x => u.val (s, none) x) x ^ 2))

private theorem closedPhysicalMassMeasure_apply (u : sobolevGraphClosure n) {A : Set (Positions n)}
    (hA : MeasurableSet A) : closedPhysicalMassMeasure u A = ENNReal.ofReal (closedMassOn A u) := by
  rw [closedPhysicalMassMeasure, withDensity_apply _ hA, closedMassOn_eq_integral_spinMassAmplitude_sq,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (integrable_finset_sum _ fun s _ => (spinorL2_integrable_norm_sq (u.val (s, none))).integrableOn).congr
      (ae_of_all _ fun x => (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm)
  · exact ae_of_all _ fun _ => sq_nonneg _

/-- If the occupation event has mass δ and exterior loss is at most δ/2,
one concrete occupied assignment box carries mass at least δ/(2·mⁿ). -/
theorem exists_occupied_assignment_box_mass [Nonempty ι] {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (c : ι → Spatial) (a b : ι) (u : sobolevGraphClosure n)
    (hOcc : δ ≤ closedMassOn (labelledOccupiedRegion L c a b) u)
    (hTail : closedMassOn (multiClusterExteriorRegion (L / 2) c) u ≤ δ / 2) :
    ∃ ℓ : Fin n → ι, (∃ i, ℓ i = a ∨ ℓ i = b) ∧
      δ / (2 * (Fintype.card ι : ℝ) ^ n) ≤
        ∫ x in closedBall (c ∘ ℓ) L, spinMassAmplitude (fun s x => u.val (s, none) x) x ^ 2 := by
  classical
  let μ := closedPhysicalMassMeasure u
  let S (ℓ : Fin n → ι) := if ∃ i, ℓ i = a ∨ ℓ i = b then closedBall (c ∘ ℓ) L else ∅
  let E := multiClusterExteriorRegion (n := n) (L / 2) c
  have hS (ℓ : Fin n → ι) : MeasurableSet (S ℓ) := by
    dsimp only [S]
    split_ifs
    · exact measurableSet_closedBall
    · exact MeasurableSet.empty
  have hCover : labelledOccupiedRegion (n := n) L c a b ⊆ (⋃ ℓ, S ℓ) ∪ E := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inr he
    · obtain ⟨ℓ, hℓ, hxℓ⟩ := exists_occupied_assignment_of_not_mem_exterior hL c a b hx he
      exact Or.inl (mem_iUnion.mpr ⟨ℓ, by simpa [S, hℓ] using hxℓ⟩)
  have hSum := (measure_mono (μ := μ) hCover).trans (measure_union_le _ _)
  have hUnion : μ (⋃ ℓ, S ℓ) ≤ ∑ ℓ, μ (S ℓ) := by
    simpa only [Finset.mem_univ, iUnion_true] using measure_biUnion_finset_le (μ := μ) Finset.univ S
  have hMass := hSum.trans (add_le_add_right hUnion (μ E))
  dsimp only [μ] at hMass
  rw [closedPhysicalMassMeasure_apply u (measurableSet_labelledOccupiedRegion L c a b),
    closedPhysicalMassMeasure_apply u (measurableSet_multiClusterExteriorRegion (L / 2) c)] at hMass
  simp_rw [closedPhysicalMassMeasure_apply u (hS _)] at hMass
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => closedMassOn_nonneg _ _),
    ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => closedMassOn_nonneg _ _) (closedMassOn_nonneg _ _)] at hMass
  have hReal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun _ _ =>
    closedMassOn_nonneg _ _) (closedMassOn_nonneg _ _))).mp hMass
  let p := δ / (2 * (Fintype.card ι : ℝ) ^ n)
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hp : 0 < p := div_pos hδ (by positivity)
  by_contra! h
  have hEach (ℓ : Fin n → ι) : closedMassOn (S ℓ) u < p := by
    by_cases hℓ : ∃ i, ℓ i = a ∨ ℓ i = b
    · simpa only [S, if_pos hℓ, closedMassOn_eq_integral_spinMassAmplitude_sq] using h ℓ hℓ
    · simpa only [S, if_neg hℓ, closedMassOn, Measure.restrict_empty, integral_zero_measure, Finset.sum_const_zero] using hp
  have hStrict : (∑ ℓ, closedMassOn (S ℓ) u) < ∑ _ℓ : Fin n → ι, p :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ℓ _ => hEach ℓ)
  have hCount : (∑ _ℓ : Fin n → ι, p) = δ / 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
    push_cast
    dsimp only [p]
    field_simp
  linarith

/-- The exterior hypothesis can be supplied by the exact all-jet tail used for ground states. -/
theorem exists_occupied_assignment_box_mass_of_jetTail [Nonempty ι] {L δ : ℝ}
    (hL : 0 ≤ L) (hδ : 0 < δ) (c : ι → Spatial) (a b : ι) (u : sobolevGraphClosure n)
    (hOcc : δ ≤ closedMassOn (labelledOccupiedRegion L c a b) u)
    (hTail : (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion (L / 2) c,
      ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal (δ / 2)) :
    ∃ ℓ : Fin n → ι, (∃ i, ℓ i = a ∨ ℓ i = b) ∧
      δ / (2 * (Fintype.card ι : ℝ) ^ n) ≤
        ∫ x in closedBall (c ∘ ℓ) L, spinMassAmplitude (fun s x => u.val (s, none) x) x ^ 2 :=
  exists_occupied_assignment_box_mass hL hδ c a b u hOcc
    (closedMassOn_le_of_jetLIntegral_le _ u (by positivity) hTail)

end Isomerization
