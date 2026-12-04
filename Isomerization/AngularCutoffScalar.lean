import Isomerization.AngularPicone
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Topology.Connected.LocPathConnected

open MeasureTheory Filter Set Function
open scoped Topology

namespace Isomerization

/-- A decreasing-to-zero upper bound admits positive clipping heights
outside the countable set of levels that carry positive measure. -/
theorem exists_positive_cutoff_ae_avoids_level {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {u : X → ℝ} (hu : Measurable u) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n ∧ ∀ᵐ x ∂ν, u x ≠ ε n := by
  classical
  let s (a : ℝ) := u ⁻¹' {a}
  have hM (a : ℝ) : MeasurableSet (s a) := (measurableSet_singleton a).preimage hu
  have hD : Pairwise (Disjoint on s) := by
    intro a b hab
    refine Set.disjoint_left.2 ?_
    intro x hxa hxb
    exact hab ((mem_singleton_iff.mp hxa).symm.trans (mem_singleton_iff.mp hxb))
  have hCount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hM hD
  have hExists (r : ℝ) (hr : 0 < r) : ∃ a ∈ Ioo 0 r, ν (s a) = 0 := by
    by_contra hNo
    have hSub : Ioo (0 : ℝ) r ⊆ {a | 0 < ν (s a)} := by
      intro a ha
      exact pos_iff_ne_zero.mpr fun h => hNo ⟨a, ha, h⟩
    exact (not_le.mpr hr) ((Cardinal.Real.Ioo_countable_iff (x := 0) (y := r)).mp (hCount.mono hSub))
  obtain ⟨r, _, hr, hLim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose ε hε hZero using fun n : ℕ => hExists (r n) (hr n)
  refine ⟨ε, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
    (fun n => (hε n).1.le) (fun n => (hε n).2.le), ?_⟩
  intro n
  refine ⟨(hε n).1, ?_⟩
  rw [ae_iff]
  simp only [not_not]
  exact hZero n

/-- The real clipping derivative agrees with the indicator expression used
in the weak tests at every point off the level where the clip bends. -/
theorem hasDerivAt_eigenfunctionClip {u : ℝ → ℝ} {t d ε : ℝ}
    (hu : HasDerivAt u d t) (hε : u t ≠ ε) :
    HasDerivAt (eigenfunctionClip ε u) (if ε < u t then d else 0) t := by
  by_cases h : ε < u t
  · rw [if_pos h]
    refine HasDerivAt.congr_of_eventuallyEq (hu.sub_const ε) ?_
    exact (hu.continuousAt.eventually (lt_mem_nhds h)).mono fun s hs =>
      max_eq_left (sub_nonneg.mpr hs.le)
  · rw [if_neg h]
    have ht : u t < ε := lt_of_le_of_ne (le_of_not_gt h) hε
    refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const t (0 : ℝ)) ?_
    exact (hu.continuousAt.eventually (gt_mem_nhds ht)).mono fun s hs =>
      max_eq_right (sub_nonpos.mpr hs.le)

/-- Off the clipping level, the derivative of the squared clip divided by
the reference eigenfunction is the gradient used in the Picone identity. -/
theorem hasDerivAt_piconeTest {u p : ℝ → ℝ} {t du dp ε : ℝ}
    (hu : HasDerivAt u du t) (hp : HasDerivAt p dp t) (hAt : p t ≠ 0)
    (hε : u t ≠ ε) :
    HasDerivAt (fun s => eigenfunctionClip ε u s ^ 2 / p s)
      ((2 * eigenfunctionClip ε u t / p t) * (if ε < u t then du else 0) -
        (eigenfunctionClip ε u t ^ 2 / p t ^ 2) * dp) t := by
  convert ((hasDerivAt_eigenfunctionClip hu hε).pow 2).div hp hAt using 1
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hAt]

/-- A positive-height cut of one nodal component stays away from its
boundary. On a compact space it is a compact support for the weak test. -/
theorem isCompact_nodalComponent_cutoff {Y : Type*} [TopologicalSpace Y]
    [LocPathConnectedSpace Y] [CompactSpace Y]
    {u : Y → ℝ} (hu : Continuous u) (a : Y) {ε : ℝ} (hε : 0 < ε) :
    IsCompact (pathComponentIn {y | 0 < u y} a ∩ {y | ε ≤ u y}) := by
  let s : Set Y := {y | 0 < u y}
  let c := pathComponentIn s a
  have hs : IsOpen s := isOpen_lt continuous_const hu
  have hLevel : IsClosed {y | ε ≤ u y} := isClosed_le continuous_const hu
  apply IsClosed.isCompact
  apply closure_subset_iff_isClosed.mp
  change closure (c ∩ {y | ε ≤ u y}) ⊆ c ∩ {y | ε ≤ u y}
  intro y hy
  have hyLevel : ε ≤ u y := closure_minimal inter_subset_right hLevel hy
  have hyS : y ∈ s := hε.trans_le hyLevel
  obtain ⟨z, hz, hzCut⟩ := mem_closure_iff.mp hy (pathComponentIn s y)
    (hs.pathComponentIn y) (mem_pathComponentIn_self hyS)
  exact ⟨(show JoinedIn s a z from hzCut.1).trans (show JoinedIn s y z from hz).symm, hyLevel⟩

/-- The positive reference eigenfunction has a uniform positive lower
bound on the compact support of each clipped test, even when it vanishes
on the nodal boundary. -/
theorem exists_pos_reference_bound_on_nodalComponent_cutoff
    {Y : Type*} [TopologicalSpace Y] [LocPathConnectedSpace Y] [CompactSpace Y]
    {u p : Y → ℝ} (hu : Continuous u) (hp : Continuous p) (a : Y)
    (hPos : ∀ y ∈ pathComponentIn {y | 0 < u y} a, 0 < p y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ pathComponentIn {y | 0 < u y} a ∩ {y | ε ≤ u y}, δ ≤ p y := by
  let S := pathComponentIn {y | 0 < u y} a ∩ {y | ε ≤ u y}
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy, hMin⟩ := (isCompact_nodalComponent_cutoff hu a hε).exists_isMinOn
      hS hp.continuousOn
    exact ⟨p y, hPos y hy.1, fun z hz => hMin hz⟩
  · exact ⟨1, one_pos, fun y hy => (hS ⟨y, hy⟩).elim⟩

end Isomerization
