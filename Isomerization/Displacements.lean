import Isomerization.Coulomb
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! Finite displacements in the compactification used in Section 6. -/

open Filter Topology

namespace Isomerization

noncomputable def pairDisplacements {m : ℕ} (x : Positions m) :
    Fin m × Fin m → OnePoint Spatial :=
  fun p => ↑(x p.1 - x p.2)

theorem continuous_pairDisplacements (m : ℕ) :
    Continuous (pairDisplacements (m := m)) := by
  apply continuous_pi
  intro p
  exact OnePoint.continuous_coe.comp ((continuous_apply p.1).sub (continuous_apply p.2))

theorem pairDisplacements_injective_on_anchored {m : ℕ} (a : Fin m) :
    Set.InjOn (pairDisplacements (m := m)) {x : Positions m | x a = 0} := by
  intro x hx y hy h
  funext b
  have hb := OnePoint.coe_injective (congrFun h (b, a))
  change x a = 0 at hx
  change y a = 0 at hy
  change x b - x a = y b - y a at hb
  simpa only [hx, hy, sub_zero] using hb

/-- At a limit of nuclear configurations, two finite relative displacements
imply that the third is finite and equal to their sum. -/
theorem finite_displacement_trans {α : Type*} {m : ℕ}
    {l : Filter α} [NeBot l] {x : α → Positions m}
    {ξ : Fin m × Fin m → OnePoint Spatial}
    (h : Tendsto (fun v => pairDisplacements (x v)) l (𝓝 ξ))
    {a b c : Fin m} {u v : Spatial} (hab : ξ (a, b) = ↑u) (hbc : ξ (b, c) = ↑v) :
    ξ (a, c) = ↑(u + v) := by
  have h₁ := (tendsto_pi_nhds.mp h) (a, b)
  have h₂ := (tendsto_pi_nhds.mp h) (b, c)
  rw [hab] at h₁
  rw [hbc] at h₂
  have hu : Tendsto (fun j => x j a - x j b) l (𝓝 u) :=
    OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.mpr h₁
  have hv : Tendsto (fun j => x j b - x j c) l (𝓝 v) :=
    OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.mpr h₂
  have hsum : Tendsto (fun j => x j a - x j c) l (𝓝 (u + v)) := by
    simpa only [Pi.add_apply, sub_add_sub_cancel] using hu.add hv
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp h) (a, c))
    (OnePoint.continuous_coe.continuousAt.tendsto.comp hsum)

end Isomerization
