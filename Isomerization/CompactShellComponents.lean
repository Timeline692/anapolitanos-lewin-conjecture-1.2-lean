import Isomerization.Descent
import Mathlib.Topology.Sequences

open Set Filter
open scoped Topology

namespace Isomerization

/-- A sequence of entrances connected to a compact shell with a uniform
strict margin has a subsequence in a single strict-sublevel component. -/
theorem exists_single_component_of_compact_shell
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocPathConnectedSpace X]
    {S : Set X} (hS : IsCompact S) {E : X → ℝ} (hE : Continuous E)
    {D δ : ℝ} (hδ : 0 < δ) (a p : ℕ → X) (hp : ∀ n, p n ∈ S)
    (hGap : ∀ n, E (p n) ≤ D - δ)
    (hPath : ∀ n, JoinedIn {x | E x < D} (a n) (p n)) :
    ∃ q ∈ S, E q ≤ D - δ ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (p ∘ σ) atTop (𝓝 q) ∧
      ∀ n, JoinedIn {x | E x < D} q (a (σ n)) := by
  obtain ⟨q, hq, τ, hτ, hLim⟩ := hS.tendsto_subseq hp
  have hLimE : Tendsto (fun n => E (p (τ n))) atTop (𝓝 (E q)) :=
    hE.continuousAt.tendsto.comp hLim
  have hqE : E q ≤ D - δ :=
    isClosed_Iic.mem_of_tendsto hLimE (Eventually.of_forall fun n => hGap (τ n))
  let U := {x | E x < D}
  have hU : IsOpen U := isOpen_lt hE continuous_const
  have hqU : q ∈ U := hqE.trans_lt (sub_lt_self _ hδ)
  have hNear : ∀ᶠ n in atTop, p (τ n) ∈ pathComponentIn U q :=
    hLim.eventually ((hU.pathComponentIn q).mem_nhds (mem_pathComponentIn_self hqU))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hNear
  let σ (n : ℕ) := τ (N + n)
  have hσ : StrictMono σ := fun _ _ h => hτ (Nat.add_lt_add_left h N)
  have hShift : StrictMono (fun n : ℕ => N + n) := fun _ _ h => Nat.add_lt_add_left h N
  refine ⟨q, hq, hqE, σ, hσ, hLim.comp hShift.tendsto_atTop, fun n => ?_⟩
  have hJoined : JoinedIn U q (p (σ n)) :=
    hN (N + n) (Nat.le_add_right _ _)
  exact hJoined.trans (hPath (σ n)).symm

/-- On a fixed sphere, compactness of the direction permits replacing a
converging sequence of trial states and frames by its limit. A uniform
strict margin retains membership in the specified true component. -/
theorem exists_frozenTrial_in_component_on_compact_shell
    {X P A : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    [TopologicalSpace P] [TopologicalSpace A] [FirstCountableTopology A]
    {S : Set A} (hS : IsCompact S) {E : X → ℝ} (hE : Continuous E)
    (realize : P × A → X) (hRealize : Continuous realize) (J : P × A → ℝ) (hJ : Continuous J)
    {a : X} {D δ : ℝ} (hδ : 0 < δ) (p : ℕ → P) {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀))
    (u : ℕ → A) (hu : ∀ n, u n ∈ S)
    (hUpper : ∀ q e, e ∈ S → E (realize (q, e)) - D ≤ J (q, e))
    (hMargin : ∀ n, J (p n, u n) ≤ -δ)
    (hPath : ∀ n, JoinedIn {x | E x < D} a (realize (p n, u n))) :
    ∃ e ∈ S, J (p₀, e) ≤ -δ ∧ JoinedIn {x | E x < D} a (realize (p₀, e)) := by
  obtain ⟨e, he, σ, hσ, hDir⟩ := hS.tendsto_subseq hu
  have hPair : Tendsto (fun n => (p (σ n), u (σ n))) atTop (𝓝 (p₀, e)) :=
    (hp.comp hσ.tendsto_atTop).prodMk_nhds hDir
  have hJE : Tendsto (fun n => J (p (σ n), u (σ n))) atTop (𝓝 (J (p₀, e))) :=
    hJ.continuousAt.tendsto.comp hPair
  have hStrict : J (p₀, e) ≤ -δ :=
    isClosed_Iic.mem_of_tendsto hJE (Eventually.of_forall fun n => hMargin (σ n))
  let U := {x | E x < D}
  have hU : IsOpen U := isOpen_lt hE continuous_const
  have hAt : realize (p₀, e) ∈ U := by
    change E (realize (p₀, e)) < D
    linarith only [hUpper p₀ e he, hStrict, hδ]
  have hRealized : Tendsto (fun n => realize (p (σ n), u (σ n))) atTop
      (𝓝 (realize (p₀, e))) := hRealize.continuousAt.tendsto.comp hPair
  have hClose : realize (p₀, e) ∈ closure (pathComponentIn U a) :=
    mem_closure_of_tendsto hRealized (Eventually.of_forall fun n => hPath (σ n))
  exact ⟨e, he, hStrict, mem_pathComponentIn_of_mem_closure_of_isOpen hU hAt hClose⟩

end Isomerization
