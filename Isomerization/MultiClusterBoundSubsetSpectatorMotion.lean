import Isomerization.MultiClusterSubsetSpectatorPathLift
import Isomerization.CoulombSubcriticalBoundaryPatch

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 4800000 in
/-- With a strictly bound merged subsystem fixed, sufficiently remote
spectators can move between any two separated sets of sites in the
actual molecular strict sublevel. Their internal shapes stay fixed. -/
theorem exists_nuclearSubsetSpectators_strict_siteConnection
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (P : Configuration (nuclearSubset m ν A))
    (Z : ∀ a : NuclearSubsetSpectator A, Configuration (nuclearFragment m ν a))
    (np : ℕ) (ns : NuclearSubsetSpectator A → ℕ) (hCount : np + ∑ a, ns a = m.electrons)
    (D : ℝ) (hBelow : fragmentGroundEnergy (nuclearSubset m ν A) P np < D) :
    let E := D + ∑ a : NuclearSubsetSpectator A, fragmentGroundEnergy (nuclearFragment m ν a.val) (Z a) (ns a)
    ∃ L : ℝ, 0 < L ∧ ∀ c₀ c₁ : NuclearSubsetSpectator A → Spatial,
      (∀ a, L ≤ ‖c₀ a‖) → (Pairwise fun a b => L ≤ dist (c₀ a) (c₀ b)) →
      (∀ a, L ≤ ‖c₁ a‖) → (Pairwise fun a b => L ≤ dist (c₁ a) (c₁ b)) →
      ∀ Y₀ Y₁ : Configuration m,
      nuclearSubsetConfiguration m Y₀ ν A = P → nuclearSubsetConfiguration m Y₁ ν A = P →
      (∀ a : NuclearSubsetSpectator A, nuclearFragmentConfiguration m Y₀ ν a.val =
        translate (nuclearFragment m ν a.val) (c₀ a) (Z a)) →
      (∀ a : NuclearSubsetSpectator A, nuclearFragmentConfiguration m Y₁ ν a.val =
        translate (nuclearFragment m ν a.val) (c₁ a) (Z a)) →
      ∃ p : Path Y₀ Y₁, ∀ t,
        nuclearSubsetConfiguration m (p t) ν A = P ∧ groundEnergy m (p t) < E := by
  intro E
  obtain ⟨L, hL, hLayout⟩ := exists_nuclearSubsetSpectators_strict_layout_on_compact_family
    m ν A (fun _ : Unit => P) continuous_const Z np ns hCount D (fun _ => hBelow)
  let Sites := {c : NuclearSubsetSpectator A → Spatial //
    (∀ a, L ≤ ‖c a‖) ∧ Pairwise fun a b => L ≤ dist (c a) (c b)}
  have hForEach (c : Sites) : ∃ Y : Configuration m,
      nuclearSubsetConfiguration m Y ν A = P ∧
      (∀ a : NuclearSubsetSpectator A, nuclearFragmentConfiguration m Y ν a.val =
        translate (nuclearFragment m ν a.val) (c.val a) (Z a)) ∧ groundEnergy m Y < E := by
    obtain ⟨f, _, hPair, hZ, hEnergy⟩ := hLayout c.val c.property.1 c.property.2
    exact ⟨f (), hPair (), hZ (), hEnergy ()⟩
  choose F hCore hSpectator hEnergy using hForEach
  have hF : Continuous F := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro j
    change Continuous (fun c : Sites => (F c).val j)
    by_cases hj : ν j ∈ A
    · have hRange : j ∈ Set.range (nuclearSubsetEmbedding m ν A) := by
        rw [nuclearSubsetEmbedding_range]
        exact hj
      obtain ⟨k, rfl⟩ := hRange
      have h (c : Sites) : (F c).val (nuclearSubsetEmbedding m ν A k) = P.val k :=
        congrArg (fun Y : Configuration (nuclearSubset m ν A) => Y.val k) (hCore c)
      simp_rw [h]
      exact continuous_const
    · let a : NuclearSubsetSpectator A := ⟨ν j, hj⟩
      have hRange : j ∈ Set.range (nuclearFragmentEmbedding m ν a.val) := by
        rw [nuclearFragmentEmbedding_range]
        rfl
      obtain ⟨k, hk⟩ := hRange
      have h (c : Sites) : (F c).val j = (Z a).val k + c.val a := by
        rw [← hk]
        exact congrArg (fun Y : Configuration (nuclearFragment m ν a.val) => Y.val k) (hSpectator c a)
      simp_rw [h]
      exact continuous_const.add ((continuous_apply a).comp continuous_subtype_val)
  let J := Option (NuclearSubsetSpectator A)
  let coarse (c : Sites) (a : J) : Spatial := a.elim 0 c.val
  have hCoarse (c : Sites) : Pairwise fun a b => L ≤ dist (coarse c a) (coarse c b) := by
    rintro (_ | a) (_ | b) h
    · exact (h rfl).elim
    · simpa only [coarse, Option.elim, dist_zero_left] using c.property.1 b
    · simpa only [coarse, Option.elim, dist_zero_right] using c.property.1 a
    · exact c.property.2 (fun h' => h (congrArg some h'))
  refine ⟨L, hL, fun c₀ c₁ hFar₀ hSep₀ hFar₁ hSep₁ Y₀ Y₁ hP₀ hP₁ hZ₀ hZ₁ => ?_⟩
  let s₀ : Sites := ⟨c₀, hFar₀, hSep₀⟩
  let s₁ : Sites := ⟨c₁, hFar₁, hSep₁⟩
  obtain ⟨p, hp⟩ := joinedIn_pairwise_separated_centres hL (hCoarse s₀) (hCoarse s₁)
  let site (t : unitInterval) (a : NuclearSubsetSpectator A) := p t (some a) - p t none
  have hSite (t : unitInterval) : (∀ a, L ≤ ‖site t a‖) ∧ Pairwise fun a b => L ≤ dist (site t a) (site t b) := by
    constructor
    · intro a
      change L ≤ ‖p t (some a) - p t none‖
      rw [← dist_eq_norm]
      exact hp t (by simp)
    · intro a b hab
      change L ≤ dist (p t (some a) - p t none) (p t (some b) - p t none)
      rw [dist_sub_right]
      exact hp t (fun h => hab (Option.some.inj h))
  let C (t : unitInterval) : Sites := ⟨site t, hSite t⟩
  have hC : Continuous C := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    exact ((continuous_apply (some a)).comp p.continuous).sub ((continuous_apply none).comp p.continuous)
  have hStart : (C 0).val = c₀ := by
    funext a
    change p 0 (some a) - p 0 none = c₀ a
    rw [p.source]
    exact sub_zero _
  have hEnd : (C 1).val = c₁ := by
    funext a
    change p 1 (some a) - p 1 none = c₁ a
    rw [p.target]
    exact sub_zero _
  have hY₀ : F (C 0) = Y₀ := configuration_eq_of_nuclearSubsetSpectator_projections m ν A
    ((hCore (C 0)).trans hP₀.symm) (fun a => (hSpectator (C 0) a).trans (by rw [hZ₀ a, hStart]))
  have hY₁ : F (C 1) = Y₁ := configuration_eq_of_nuclearSubsetSpectator_projections m ν A
    ((hCore (C 1)).trans hP₁.symm) (fun a => (hSpectator (C 1) a).trans (by rw [hZ₁ a, hEnd]))
  exact ⟨⟨⟨F ∘ C, hF.comp hC⟩, hY₀, hY₁⟩, fun t => ⟨hCore (C t), hEnergy (C t)⟩⟩

end Isomerization
