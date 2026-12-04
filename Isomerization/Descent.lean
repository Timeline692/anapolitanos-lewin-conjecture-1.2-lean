import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.MetricSpace.ProperSpace

open Set

namespace Isomerization

/-- The closure of a path component of an open set has no new points inside
that set in a locally path-connected space. -/
theorem mem_pathComponentIn_of_mem_closure_of_isOpen
    {X : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    {U : Set X} (hU : IsOpen U) {a z : X} (hzU : z ∈ U)
    (hz : z ∈ closure (pathComponentIn U a)) :
    z ∈ pathComponentIn U a := by
  obtain ⟨w, hw⟩ := mem_closure_iff.mp hz
    (pathComponentIn U z) (hU.pathComponentIn z) (mem_pathComponentIn_self hzU)
  exact (show JoinedIn U a w from hw.2).trans (show JoinedIn U z w from hw.1).symm

/-- If the closure of a strict-sublevel path component is compact and stays
in the open domain, minimization on that closure gives an interior local minimum. -/
theorem strict_component_has_localMin_of_compact_closure
    {X : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    {O : Set X} (hO : IsOpen O) {f : X → ℝ} (hf : ContinuousOn f O)
    {h : ℝ} {y : X} (hy : y ∈ O ∩ {z | f z < h})
    (hCompact : IsCompact (closure (pathComponentIn (O ∩ {z | f z < h}) y)))
    (hClosure : closure (pathComponentIn (O ∩ {z | f z < h}) y) ⊆ O) :
    ∃ z ∈ O, IsLocalMin f z := by
  let U := O ∩ {z | f z < h}
  let C := pathComponentIn U y
  have hopen : IsOpen U := hf.isOpen_inter_preimage hO isOpen_Iio
  have hyC : y ∈ C := mem_pathComponentIn_self hy
  obtain ⟨z, hz, hminz⟩ := hCompact.exists_isMinOn
    ⟨y, subset_closure hyC⟩ (hf.mono hClosure)
  have hzO : z ∈ O := hClosure hz
  have hzy : f z ≤ f y := hminz (subset_closure hyC)
  have hyf : f y < h := hy.2
  have hzU : z ∈ U := ⟨hzO, hzy.trans_lt hyf⟩
  have hzC : z ∈ C := mem_pathComponentIn_of_mem_closure_of_isOpen hopen hzU hz
  have hLocal : IsMinOn f C z := fun _ hw' => hminz (subset_closure hw')
  exact ⟨z, hzO, hLocal.isLocalMin ((hopen.pathComponentIn y).mem_nhds hzC)⟩

/-- A path component of an open strict sublevel in a larger ball cannot
stay in a smaller closed ball if the function has no local minimum there.
This applies to the energy plus the quadratic term in Section 1. -/
theorem strict_component_leaves_closedBall {X : Type*} [MetricSpace X]
    [ProperSpace X] [LocPathConnectedSpace X] {x y : X} {R S h : ℝ}
    {f : X → ℝ} (hf : Continuous f) (hRS : R < S)
    (hy : y ∈ Metric.ball x S ∩ {z | f z < h})
    (hmin : ∀ z ∈ Metric.ball x S, ¬ IsLocalMin f z) :
    ∃ z, JoinedIn (Metric.ball x S ∩ {w | f w < h}) y z ∧
      z ∉ Metric.closedBall x R := by
  let U := Metric.ball x S ∩ {z | f z < h}
  let C := pathComponentIn U y
  by_contra hex
  have hsub : C ⊆ Metric.closedBall x R := by
    intro z hz
    by_contra hz'
    exact hex ⟨z, hz, hz'⟩
  have hclose : closure C ⊆ Metric.closedBall x R :=
    closure_minimal hsub Metric.isClosed_closedBall
  obtain ⟨z, hz, hLocal⟩ := strict_component_has_localMin_of_compact_closure
    Metric.isOpen_ball hf.continuousOn hy
    ((isCompact_closedBall x R).of_isClosed_subset isClosed_closure hclose)
    (hclose.trans (Metric.closedBall_subset_ball hRS))
  exact hmin z hz hLocal

end Isomerization
