import Isomerization.MultiClusterCompactPathLift
import Isomerization.NuclearSubset

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

abbrev NuclearSubsetSpectator {ι : Type*} (A : Finset ι) := {a : ι // a ∉ A}

private def subsetSpectatorLabel {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (a : ι) : Option (NuclearSubsetSpectator A) :=
  if h : a ∈ A then none else some ⟨a, h⟩

private theorem subsetSpectatorLabel_eq_none {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (a : ι) : subsetSpectatorLabel A a = none ↔ a ∈ A := by
  by_cases h : a ∈ A <;> simp [subsetSpectatorLabel, h]

private theorem subsetSpectatorLabel_eq_some {ι : Type*} [DecidableEq ι]
    {A : Finset ι} (a : ι) (b : NuclearSubsetSpectator A) :
    subsetSpectatorLabel A a = some b ↔ a = b.val := by
  by_cases h : a ∈ A
  · have hne : a ≠ b.val := fun he => b.property (he ▸ h)
    simp [subsetSpectatorLabel, h, hne]
  · simp [subsetSpectatorLabel, h, Subtype.ext_iff]

/-- The merged configuration and all of the original spectator
configurations determine the full labelled nuclear configuration. -/
theorem configuration_eq_of_nuclearSubsetSpectator_projections
    {ι : Type*} [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (A : Finset ι) {Y Y' : Configuration m}
    (hA : nuclearSubsetConfiguration m Y ν A = nuclearSubsetConfiguration m Y' ν A)
    (hRest : ∀ a : NuclearSubsetSpectator A,
      nuclearFragmentConfiguration m Y ν a = nuclearFragmentConfiguration m Y' ν a) :
    Y = Y' := by
  apply Subtype.ext
  funext j
  by_cases h : ν j ∈ A
  · have hj : j ∈ range (nuclearSubsetEmbedding m ν A) := by
      rw [nuclearSubsetEmbedding_range]
      exact h
    obtain ⟨k, rfl⟩ := hj
    exact congrArg (fun W : Configuration (nuclearSubset m ν A) => W.val k) hA
  · let a : NuclearSubsetSpectator A := ⟨ν j, h⟩
    have hj : j ∈ range (nuclearFragmentEmbedding m ν a.val) := by
      rw [nuclearFragmentEmbedding_range]
      rfl
    obtain ⟨k, hk⟩ := hj
    have hCoord := congrArg (fun W : Configuration (nuclearFragment m ν a.val) => W.val k) (hRest a)
    change Y.val (nuclearFragmentEmbedding m ν a.val k) =
      Y'.val (nuclearFragmentEmbedding m ν a.val k) at hCoord
    simpa only [hk] using hCoord

set_option maxHeartbeats 6000000 in
/-- A compact family of merged-subset configurations lifts to the original
molecule with fixed spectator shapes, positions, and electron counts. -/
theorem exists_nuclearSubsetSpectators_strict_layout_on_compact_family
    {ι X : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (P : X → Configuration (nuclearSubset m ν A)) (hP : Continuous P)
    (Z : ∀ a : NuclearSubsetSpectator A, Configuration (nuclearFragment m ν a))
    (np : ℕ) (ns : NuclearSubsetSpectator A → ℕ) (hCount : np + ∑ a, ns a = m.electrons)
    (D : ℝ) (hBelow : ∀ t, fragmentGroundEnergy (nuclearSubset m ν A) (P t) np < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ c : NuclearSubsetSpectator A → Spatial,
      (∀ a, L ≤ ‖c a‖) → (Pairwise fun a b => L ≤ dist (c a) (c b)) →
      ∃ F : X → Configuration m, Continuous F ∧
        (∀ t, nuclearSubsetConfiguration m (F t) ν A = P t) ∧
        (∀ t (a : NuclearSubsetSpectator A), nuclearFragmentConfiguration m (F t) ν a.val =
          translate (nuclearFragment m ν a.val) (c a) (Z a)) ∧
        ∀ t, groundEnergy m (F t) <
          D + ∑ a : NuclearSubsetSpectator A, fragmentGroundEnergy (nuclearFragment m ν a.val) (Z a) (ns a) := by
  let J := Option (NuclearSubsetSpectator A)
  let μ : Fin m.nuclei → J := subsetSpectatorLabel A ∘ ν
  have hRange₀ : range (nuclearFragmentEmbedding m μ none) = range (nuclearSubsetEmbedding m ν A) := by
    rw [nuclearFragmentEmbedding_range, nuclearSubsetEmbedding_range]
    ext j
    exact subsetSpectatorLabel_eq_none A (ν j)
  obtain ⟨e₀, he₀⟩ := exists_nuclearReindex_of_range_eq
    (nuclearFragmentEmbedding m μ none) (nuclearSubsetEmbedding m ν A)
    (nuclearFragmentEmbedding m μ none).injective (nuclearSubsetEmbedding m ν A).injective hRange₀
  have hRange (a : NuclearSubsetSpectator A) :
      range (nuclearFragmentEmbedding m μ (some a)) = range (nuclearFragmentEmbedding m ν a.val) := by
    rw [nuclearFragmentEmbedding_range, nuclearFragmentEmbedding_range]
    ext j
    exact subsetSpectatorLabel_eq_some (ν j) a
  choose e he using fun a : NuclearSubsetSpectator A => exists_nuclearReindex_of_range_eq
    (nuclearFragmentEmbedding m μ (some a)) (nuclearFragmentEmbedding m ν a.val)
    (nuclearFragmentEmbedding m μ (some a)).injective
    (nuclearFragmentEmbedding m ν a.val).injective (hRange a)
  let Q (t : X) : ∀ a : J, Configuration (nuclearFragment m μ a)
    | none => ⟨(P t).val ∘ e₀, (P t).property.comp e₀.injective⟩
    | some a => ⟨(Z a).val ∘ e a, (Z a).property.comp (e a).injective⟩
  have hQ : Continuous Q := by
    apply continuous_pi
    rintro (_ | a)
    · apply Continuous.subtype_mk
      apply continuous_pi
      intro j
      exact (continuous_apply (e₀ j)).comp (continuous_subtype_val.comp hP)
    · exact continuous_const
  let count : J → ℕ := fun a => a.elim np ns
  let q : ElectronAllocation J m.electrons :=
    ⟨count, by rw [Fintype.sum_option]; exact hCount⟩
  let H := D + ∑ a : NuclearSubsetSpectator A, fragmentGroundEnergy (nuclearFragment m ν a.val) (Z a) (ns a)
  have hStrict (t : X) :
      (∑ a, fragmentGroundEnergy (nuclearFragment m μ a) (Q t a) (q.val a)) < H := by
    have hE₀ : fragmentGroundEnergy (nuclearFragment m μ none) (Q t none) (q.val none) =
        fragmentGroundEnergy (nuclearSubset m ν A) (P t) np :=
      (fragmentGroundEnergy_reindex_nuclei _ _ (Q t none) (P t) e₀
        (fun j => congrArg m.charge (he₀ j)) (fun _ => rfl) np).symm
    have hE (a : NuclearSubsetSpectator A) :
        fragmentGroundEnergy (nuclearFragment m μ (some a)) (Q t (some a)) (q.val (some a)) =
          fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (ns a) :=
      (fragmentGroundEnergy_reindex_nuclei _ _ (Q t (some a)) (Z a) (e a)
        (fun j => congrArg m.charge (he a j)) (fun _ => rfl) (ns a)).symm
    rw [Fintype.sum_option, hE₀]
    simp_rw [hE]
    exact add_lt_add_right (hBelow t) _
  obtain ⟨L, hL, hLift⟩ := exists_strict_occupationLayout_on_compact_family m μ Q hQ q H hStrict
  refine ⟨L, hL, fun c hFar hSep => ?_⟩
  let place : J → Spatial := fun a => a.elim 0 c
  have hPlace : Pairwise fun a b : J => L ≤ dist (place a) (place b) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b => simpa only [place, Option.elim, dist_zero_left] using hFar b
    | some a =>
      cases b with
      | none => simpa only [place, Option.elim, dist_zero_right] using hFar a
      | some b => exact hSep (fun h => hab (congrArg some h))
  obtain ⟨F, hF, hLayout, hEnergy⟩ := hLift place hPlace
  refine ⟨F, hF, ?_, ?_, hEnergy⟩
  · intro t
    apply Subtype.ext
    funext k
    obtain ⟨j, rfl⟩ := e₀.surjective k
    have h := congrArg (fun W : Configuration (nuclearFragment m μ none) => W.val j) (hLayout t none)
    change (F t).val (nuclearFragmentEmbedding m μ none j) = (P t).val (e₀ j) + 0 at h
    change (F t).val (nuclearSubsetEmbedding m ν A (e₀ j)) = (P t).val (e₀ j)
    rw [he₀ j]
    exact h.trans (add_zero _)
  · intro t a
    apply Subtype.ext
    funext k
    obtain ⟨j, rfl⟩ := (e a).surjective k
    have h := congrArg (fun W : Configuration (nuclearFragment m μ (some a)) => W.val j)
      (hLayout t (some a))
    change (F t).val (nuclearFragmentEmbedding m μ (some a) j) = (Z a).val (e a j) + c a at h
    change (F t).val (nuclearFragmentEmbedding m ν a (e a j)) = (Z a).val (e a j) + c a
    exact (congrArg (F t).val (he a j)).trans h

/-- A strict path of the merged subsystem lifts between any prescribed full
endpoints with the matching merged and fixed spectator projections. -/
theorem exists_nuclearSubsetSpectators_strict_pathLift
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    {W₀ W₁ : Configuration (nuclearSubset m ν A)} (p : Path W₀ W₁)
    (Z : ∀ a : NuclearSubsetSpectator A, Configuration (nuclearFragment m ν a))
    (np : ℕ) (ns : NuclearSubsetSpectator A → ℕ) (hCount : np + ∑ a, ns a = m.electrons)
    (D : ℝ) (hBelow : ∀ t, fragmentGroundEnergy (nuclearSubset m ν A) (p t) np < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ c : NuclearSubsetSpectator A → Spatial,
      (∀ a, L ≤ ‖c a‖) → (Pairwise fun a b => L ≤ dist (c a) (c b)) →
      ∀ Y₀ Y₁ : Configuration m,
      nuclearSubsetConfiguration m Y₀ ν A = W₀ → nuclearSubsetConfiguration m Y₁ ν A = W₁ →
      (∀ a : NuclearSubsetSpectator A, nuclearFragmentConfiguration m Y₀ ν a.val =
        translate (nuclearFragment m ν a.val) (c a) (Z a)) →
      (∀ a : NuclearSubsetSpectator A, nuclearFragmentConfiguration m Y₁ ν a.val =
        translate (nuclearFragment m ν a.val) (c a) (Z a)) →
      ∃ q : Path Y₀ Y₁, ∀ t,
        nuclearSubsetConfiguration m (q t) ν A = p t ∧
        (∀ a : NuclearSubsetSpectator A, nuclearFragmentConfiguration m (q t) ν a.val =
          translate (nuclearFragment m ν a.val) (c a) (Z a)) ∧
        groundEnergy m (q t) <
          D + ∑ a : NuclearSubsetSpectator A, fragmentGroundEnergy (nuclearFragment m ν a.val) (Z a) (ns a) := by
  obtain ⟨L, hL, hLift⟩ := exists_nuclearSubsetSpectators_strict_layout_on_compact_family
    m ν A p p.continuous Z np ns hCount D hBelow
  refine ⟨L, hL, fun c hFar hSep Y₀ Y₁ hW₀ hW₁ hZ₀ hZ₁ => ?_⟩
  obtain ⟨F, hF, hW, hZ, hE⟩ := hLift c hFar hSep
  have h₀ : Y₀ = F 0 := configuration_eq_of_nuclearSubsetSpectator_projections m ν A
    (hW₀.trans ((hW 0).trans p.source).symm) (fun a => (hZ₀ a).trans (hZ 0 a).symm)
  have h₁ : Y₁ = F 1 := configuration_eq_of_nuclearSubsetSpectator_projections m ν A
    (hW₁.trans ((hW 1).trans p.target).symm) (fun a => (hZ₁ a).trans (hZ 1 a).symm)
  let q : Path (F 0) (F 1) := ⟨⟨F, hF⟩, rfl, rfl⟩
  exact ⟨q.cast h₀ h₁, fun t => ⟨hW t, hZ t, hE t⟩⟩

end Isomerization
