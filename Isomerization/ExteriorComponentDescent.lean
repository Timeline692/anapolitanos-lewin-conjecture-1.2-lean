import Isomerization.Descent
import Mathlib.Topology.Order.IntermediateValue

open Set

namespace Isomerization

/-- A bounded strict-sublevel component of a function with no interior local
minimum in an exterior domain reaches every intervening inner sphere. -/
theorem strict_exteriorComponent_reaches_sphere {X : Type*} [MetricSpace X]
    [ProperSpace X] [LocPathConnectedSpace X] {x a : X} {s ρ h : ℝ} {f : X → ℝ}
    (hf : ContinuousOn f {y | s < dist y x})
    (hMin : ∀ y, s < dist y x → ¬ IsLocalMin f y)
    (hOutside : ∃ R : ℝ, ∀ y, R ≤ dist y x → h ≤ f y)
    (hsρ : s < ρ) (hρa : ρ < dist a x) (ha : f a < h) :
    ∃ y, dist y x = ρ ∧ JoinedIn ({z | s < dist z x} ∩ {z | f z < h}) a y := by
  let U := {z | s < dist z x} ∩ {z | f z < h}
  let C := pathComponentIn U a
  have hDist : Continuous (fun z : X => dist z x) := continuous_id.dist continuous_const
  have haU : a ∈ U := ⟨hsρ.trans hρa, ha⟩
  have haC : a ∈ C := mem_pathComponentIn_self haU
  obtain ⟨R, hR⟩ := hOutside
  have hSub : C ⊆ Metric.closedBall x R := by
    intro z hz
    exact Metric.mem_closedBall.mpr (le_of_lt
      (lt_of_not_ge fun hb => ((pathComponentIn_subset hz : z ∈ U).2).not_ge (hR z hb)))
  have hClosedBall : closure C ⊆ Metric.closedBall x R :=
    closure_minimal hSub Metric.isClosed_closedBall
  have hCompact : IsCompact (closure C) :=
    (isCompact_closedBall x R).of_isClosed_subset isClosed_closure hClosedBall
  have hNear : ∃ y ∈ C, dist y x < ρ := by
    by_contra! hn
    have hClosure : closure C ⊆ {z | ρ ≤ dist z x} :=
      closure_minimal hn (isClosed_le continuous_const hDist)
    obtain ⟨z, hz, hLocal⟩ := strict_component_has_localMin_of_compact_closure
      (isOpen_lt continuous_const hDist) hf haU hCompact
      (fun z hz => hsρ.trans_le (hClosure hz))
    exact hMin z hz hLocal
  obtain ⟨b, hb, hbρ⟩ := hNear
  have hImage : IsPathConnected ((fun z => dist z x) '' C) :=
    (isPathConnected_pathComponentIn haU).image hDist
  have hρ : ρ ∈ ((fun z => dist z x) '' C) :=
    hImage.isConnected.isPreconnected.ordConnected.out ⟨b, hb, rfl⟩ ⟨a, haC, rfl⟩
      ⟨hbρ.le, hρa.le⟩
  obtain ⟨y, hy, hyeq⟩ := hρ
  exact ⟨y, hyeq, hy⟩

end Isomerization
