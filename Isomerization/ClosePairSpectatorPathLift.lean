import Isomerization.ClosePairSpectatorProductLift
import Mathlib.Topology.Connected.PathConnected

open Function Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]
variable (m : Molecule) (ν : Fin m.nuclei → ι) {i j k : ι}
  (hik : i ≠ k) (hjk : j ≠ k) (hLabels : ∀ a : ι, a = i ∨ a = j ∨ a = k)

include hik hjk hLabels

/-- Enumerate the actual full labels by the pair nuclei followed by the
spectator nuclei, retaining their original labels in each group. -/
def closePairSpectatorNuclearEquiv :
    (Fin (nuclearSubset m ν {i, j}).nuclei ⊕ Fin (nuclearFragment m ν k).nuclei) ≃ Fin m.nuclei := by
  let eP := nuclearSubsetEmbedding m ν {i, j}
  let eS := nuclearFragmentEmbedding m ν k
  have hDis (a b) : eP a ≠ eS b := by
    intro h
    have ha := nuclearSubsetEmbedding_mem m ν {i, j} a
    rw [show nuclearSubsetEmbedding m ν {i, j} a = eS b from h,
      show ν (eS b) = k from nuclearFragmentEmbedding_label m ν k b] at ha
    simp [hik.symm, hjk.symm] at ha
  refine Equiv.ofBijective (Sum.elim eP eS) ⟨?_, ?_⟩
  · intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (eP.injective hab)
    · exact (hDis a b hab).elim
    · exact (hDis b a hab.symm).elim
    · exact congrArg Sum.inr (eS.injective hab)
  · intro a
    by_cases ha : ν a = k
    · have hMem : a ∈ range eS := by rw [show range eS = _ from nuclearFragmentEmbedding_range m ν k]; exact ha
      obtain ⟨b, hb⟩ := hMem
      exact ⟨Sum.inr b, hb⟩
    · have hMem : a ∈ range eP := by
        rw [show range eP = _ from nuclearSubsetEmbedding_range m ν {i, j}]
        simp only [mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton]
        rcases hLabels (ν a) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (ha h).elim
      obtain ⟨b, hb⟩ := hMem
      exact ⟨Sum.inl b, hb⟩

/-- Assemble disjoint collision-free pair and spectator configurations in
the original nuclear labelling. -/
def closePairSpectatorConfiguration
    (W : Configuration (nuclearSubset m ν {i, j})) (Z : Configuration (nuclearFragment m ν k))
    (hDis : ∀ a b, W.val a ≠ Z.val b) : Configuration m := by
  let e := closePairSpectatorNuclearEquiv m ν hik hjk hLabels
  refine ⟨(Sum.elim W.val Z.val) ∘ e.symm, ?_⟩
  apply Function.Injective.comp _ e.symm.injective
  intro a b hab
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (W.property hab)
  · exact (hDis a b hab).elim
  · exact (hDis b a hab.symm).elim
  · exact congrArg Sum.inr (Z.property hab)

theorem nuclearSubsetConfiguration_closePairSpectator
    (W : Configuration (nuclearSubset m ν {i, j})) (Z : Configuration (nuclearFragment m ν k))
    (hDis : ∀ a b, W.val a ≠ Z.val b) :
    nuclearSubsetConfiguration m (closePairSpectatorConfiguration m ν hik hjk hLabels W Z hDis) ν {i, j} = W := by
  apply Subtype.ext
  funext a
  let e := closePairSpectatorNuclearEquiv m ν hik hjk hLabels
  change Sum.elim W.val Z.val (e.symm (e (Sum.inl a))) = W.val a
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

theorem nuclearFragmentConfiguration_closePairSpectator
    (W : Configuration (nuclearSubset m ν {i, j})) (Z : Configuration (nuclearFragment m ν k))
    (hDis : ∀ a b, W.val a ≠ Z.val b) :
    nuclearFragmentConfiguration m (closePairSpectatorConfiguration m ν hik hjk hLabels W Z hDis) ν k = Z := by
  apply Subtype.ext
  funext a
  let e := closePairSpectatorNuclearEquiv m ν hik hjk hLabels
  change Sum.elim W.val Z.val (e.symm (e (Sum.inr a))) = Z.val a
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

theorem configuration_eq_of_closePairSpectator_projections
    {Y Y' : Configuration m}
    (hP : nuclearSubsetConfiguration m Y ν {i, j} = nuclearSubsetConfiguration m Y' ν {i, j})
    (hS : nuclearFragmentConfiguration m Y ν k = nuclearFragmentConfiguration m Y' ν k) : Y = Y' := by
  apply Subtype.ext
  funext a
  obtain ⟨b, rfl⟩ := (closePairSpectatorNuclearEquiv m ν hik hjk hLabels).surjective a
  rcases b with b | b
  · exact congrArg (fun W : Configuration (nuclearSubset m ν {i, j}) => W.val b) hP
  · exact congrArg (fun Z : Configuration (nuclearFragment m ν k) => Z.val b) hS

theorem continuous_closePairSpectatorConfiguration {X : Type*} [TopologicalSpace X]
    {W : X → Configuration (nuclearSubset m ν {i, j})}
    {Z : X → Configuration (nuclearFragment m ν k)} (hW : Continuous W) (hZ : Continuous Z)
    (hDis : ∀ x a b, (W x).val a ≠ (Z x).val b) :
    Continuous (fun x => closePairSpectatorConfiguration m ν hik hjk hLabels (W x) (Z x) (hDis x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  let e := closePairSpectatorNuclearEquiv m ν hik hjk hLabels
  change Continuous (fun x => Sum.elim (W x).val (Z x).val (e.symm a))
  rcases e.symm a with b | b
  · exact (continuous_apply b).comp (continuous_subtype_val.comp hW)
  · exact (continuous_apply b).comp (continuous_subtype_val.comp hZ)

set_option maxHeartbeats 1600000 in
/-- A compact strict pair family and every spectator position past one
radius give a continuous labelled configuration in the strict full-energy
sublevel. Both molecular projections are exact. -/
theorem exists_closePairSpectator_strict_layout_on_compact
    {np ns : ℕ} (hCount : np + ns = m.electrons)
    {K : Set (Configuration (nuclearSubset m ν {i, j}))} (hK : IsCompact K) (hne : K.Nonempty)
    (Z : Configuration (nuclearFragment m ν k)) (D : ℝ)
    (hBelow : ∀ W ∈ K, fragmentGroundEnergy (nuclearSubset m ν {i, j}) W np < D) :
    ∃ L : ℝ, 0 < L ∧ ∃ F : K × {z : Spatial // L ≤ ‖z‖} → Configuration m,
      Continuous F ∧ ∀ p,
        nuclearSubsetConfiguration m (F p) ν {i, j} = p.1.val ∧
        nuclearFragmentConfiguration m (F p) ν k = translate (nuclearFragment m ν k) p.2.val Z ∧
        groundEnergy m (F p) < D + fragmentGroundEnergy (nuclearFragment m ν k) Z ns := by
  obtain ⟨L₀, hL₀, hEnergy⟩ := exists_uniform_closePairSpectator_groundEnergy_lt_on_compact
    m ν hik hjk hLabels hCount hK hne Z D hBelow
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_subtype_val : Continuous (fun W : Configuration (nuclearSubset m ν {i, j}) => W.val)).continuousOn
  let L := max L₀ (B + ‖Z.val‖ + 1)
  let Param := K × {z : Spatial // L ≤ ‖z‖}
  let S (p : Param) := translate (nuclearFragment m ν k) p.2.val Z
  have hDis (p : Param) (a b) : p.1.val.val a ≠ (S p).val b := by
    intro he
    change p.1.val.val a = Z.val b + p.2.val at he
    have hShift : p.1.val.val a - Z.val b = p.2.val := by rw [he]; abel
    have hNorm := norm_sub_le (p.1.val.val a) (Z.val b)
    rw [hShift] at hNorm
    have hA := (norm_le_pi_norm p.1.val.val a).trans (hB p.1.val p.1.property)
    have hS := norm_le_pi_norm Z.val b
    have hFar := (le_max_right L₀ (B + ‖Z.val‖ + 1)).trans p.2.property
    linarith only [hNorm, hA, hS, hFar]
  let F (p : Param) := closePairSpectatorConfiguration m ν hik hjk hLabels p.1.val (S p) (hDis p)
  have hS : Continuous S := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro b
    exact continuous_const.add (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous F := continuous_closePairSpectatorConfiguration m ν hik hjk hLabels
    (continuous_subtype_val.comp continuous_fst) hS hDis
  refine ⟨L, hL₀.trans_le (le_max_left _ _), F, hF, fun p => ?_⟩
  have hPair := nuclearSubsetConfiguration_closePairSpectator m ν hik hjk hLabels p.1.val (S p) (hDis p)
  have hSpec := nuclearFragmentConfiguration_closePairSpectator m ν hik hjk hLabels p.1.val (S p) (hDis p)
  exact ⟨hPair, hSpec, hEnergy (F p) (hPair.symm ▸ p.1.property) p.2.val
    ((le_max_left _ _).trans p.2.property) hSpec⟩

/-- Lift a continuous strict pair path into an actual full collision-free
path with one fixed remote spectator and the exact final electron count. -/
theorem exists_closePairSpectator_strict_pathLift
    {np ns : ℕ} (hCount : np + ns = m.electrons)
    {W₀ W₁ : Configuration (nuclearSubset m ν {i, j})} (p : Path W₀ W₁)
    (Z : Configuration (nuclearFragment m ν k)) (D : ℝ)
    (hBelow : ∀ t, fragmentGroundEnergy (nuclearSubset m ν {i, j}) (p t) np < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : Spatial, L ≤ ‖z‖ →
      ∃ (Y₀ Y₁ : Configuration m) (q : Path Y₀ Y₁), ∀ t,
        nuclearSubsetConfiguration m (q t) ν {i, j} = p t ∧
        nuclearFragmentConfiguration m (q t) ν k = translate (nuclearFragment m ν k) z Z ∧
        groundEnergy m (q t) < D + fragmentGroundEnergy (nuclearFragment m ν k) Z ns := by
  let K := range (p : unitInterval → Configuration (nuclearSubset m ν {i, j}))
  have hK : IsCompact K := isCompact_range p.continuous
  have hne : K.Nonempty := ⟨p 0, mem_range_self 0⟩
  have hKbelow : ∀ W ∈ K, fragmentGroundEnergy (nuclearSubset m ν {i, j}) W np < D := by
    rintro W ⟨t, rfl⟩
    exact hBelow t
  obtain ⟨L, hL, F, hF, hPoint⟩ :=
    exists_closePairSpectator_strict_layout_on_compact m ν hik hjk hLabels hCount hK hne Z D hKbelow
  refine ⟨L, hL, fun z hz => ?_⟩
  let P (t : unitInterval) : K × {x : Spatial // L ≤ ‖x‖} := (⟨p t, mem_range_self t⟩, ⟨z, hz⟩)
  let Y := F ∘ P
  have hP : Continuous P := (p.continuous.subtype_mk _).prodMk continuous_const
  let q : Path (Y 0) (Y 1) :=
    { toFun := Y
      continuous_toFun := hF.comp hP
      source' := rfl
      target' := rfl }
  exact ⟨Y 0, Y 1, q, fun t => hPoint (P t)⟩

/-- The lifted pair path joins prescribed physical endpoints whenever their
pair projections match the path endpoints and the spectator projection
is the same remote translated configuration at both ends. -/
theorem exists_closePairSpectator_joinedIn_of_strict_pairPath
    {np ns : ℕ} (hCount : np + ns = m.electrons)
    {W₀ W₁ : Configuration (nuclearSubset m ν {i, j})} (p : Path W₀ W₁)
    (Z : Configuration (nuclearFragment m ν k)) (D : ℝ)
    (hBelow : ∀ t, fragmentGroundEnergy (nuclearSubset m ν {i, j}) (p t) np < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : Spatial, L ≤ ‖z‖ →
      ∀ Y₀ Y₁ : Configuration m,
      nuclearSubsetConfiguration m Y₀ ν {i, j} = W₀ →
      nuclearSubsetConfiguration m Y₁ ν {i, j} = W₁ →
      nuclearFragmentConfiguration m Y₀ ν k = translate (nuclearFragment m ν k) z Z →
      nuclearFragmentConfiguration m Y₁ ν k = translate (nuclearFragment m ν k) z Z →
      JoinedIn {Y : Configuration m | groundEnergy m Y < D + fragmentGroundEnergy (nuclearFragment m ν k) Z ns}
        Y₀ Y₁ := by
  obtain ⟨L, hL, hLift⟩ := exists_closePairSpectator_strict_pathLift
    m ν hik hjk hLabels hCount p Z D hBelow
  refine ⟨L, hL, fun z hz Y₀ Y₁ hp₀ hp₁ hs₀ hs₁ => ?_⟩
  obtain ⟨A, B, q, hPoint⟩ := hLift z hz
  have hpA : nuclearSubsetConfiguration m A ν {i, j} = W₀ := by
    simpa only [q.source, p.source] using (hPoint 0).1
  have hpB : nuclearSubsetConfiguration m B ν {i, j} = W₁ := by
    simpa only [q.target, p.target] using (hPoint 1).1
  have hsA : nuclearFragmentConfiguration m A ν k = translate (nuclearFragment m ν k) z Z := by
    simpa only [q.source] using (hPoint 0).2.1
  have hsB : nuclearFragmentConfiguration m B ν k = translate (nuclearFragment m ν k) z Z := by
    simpa only [q.target] using (hPoint 1).2.1
  have hA : Y₀ = A := configuration_eq_of_closePairSpectator_projections m ν hik hjk hLabels
    (hp₀.trans hpA.symm) (hs₀.trans hsA.symm)
  have hB : Y₁ = B := configuration_eq_of_closePairSpectator_projections m ν hik hjk hLabels
    (hp₁.trans hpB.symm) (hs₁.trans hsB.symm)
  exact ⟨q.cast hA hB, fun t => (hPoint t).2.2⟩

end Isomerization
