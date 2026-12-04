import Isomerization.CoulombSubcriticalBoundaryPatch
import Isomerization.DissociationUpper

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

open private subcriticalNuclearIndex from Isomerization.CoulombSubcriticalBoundaryPatch in
set_option maxHeartbeats 4000000 in
/-- A compact family with one prescribed occupation strictly below a
level lifts at all sufficiently separated fixed centres. This applies
to a strict path of an isolated pair or triple while every other
fragment stays at its fixed shape and location. -/
theorem exists_strict_occupationLayout_on_compact_family
    {ι X : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : X → ∀ a, Configuration (nuclearFragment m ν a)) (hQ : Continuous Q)
    (q : ElectronAllocation ι m.electrons) (h : ℝ)
    (hStrict : ∀ t, (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q t a) (q.val a)) < h) :
    ∃ L : ℝ, 0 < L ∧ ∀ c : ι → Spatial, (Pairwise fun a b => L ≤ dist (c a) (c b)) →
      ∃ F : X → Configuration m, Continuous F ∧
        (∀ t a, nuclearFragmentConfiguration m (F t) ν a =
          translate (nuclearFragment m ν a) (c a) (Q t a)) ∧ ∀ t, groundEnergy m (F t) < h := by
  let A (t : X) := ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q t a) (q.val a)
  have hA : Continuous A := continuous_finset_sum _ fun a _ =>
    (fragmentGroundEnergy_continuous (nuclearFragment m ν a) (q.val a)).comp
      ((continuous_apply a).comp hQ)
  obtain ⟨t₀, _, hMax⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_isMaxOn
    univ_nonempty hA.continuousOn
  let ε := (h - A t₀) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr (hStrict t₀))
  have hK : IsCompact (range Q) := isCompact_range hQ
  obtain ⟨B, hB, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  obtain ⟨L₀, hL₀, hUpper⟩ := fragmentGroundEnergy_le_clusterThreshold_on_compact m ν m.electrons hK hε
  let L := max L₀ (2 * B + 1)
  refine ⟨L, hL₀.trans_le (le_max_left _ _), fun c hc => ?_⟩
  let e := subcriticalNuclearIndex m ν
  let pos (t : X) (j : Fin m.nuclei) := (Q t (e.symm j).1).val (e.symm j).2 + c (e.symm j).1
  have hPos (t : X) (a : ι) (j : Fin (nuclearFragment m ν a).nuclei) :
      pos t (e ⟨a, j⟩) = (Q t a).val j + c a := by dsimp only [pos]; rw [e.symm_apply_apply]
  have hInjective (t : X) : Function.Injective (pos t) := by
    intro i j hij
    obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective j
    rw [hPos, hPos] at hij
    by_cases hab : a = b
    · subst b
      exact congrArg (fun k => e ⟨a, k⟩) ((Q t a).property (add_right_cancel hij))
    · have hBall (k : ι) (l : Fin (nuclearFragment m ν k).nuclei) :
          (Q t k).val l + c k ∈ closedBall (c k) B := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
        exact hRadius (Q t) (mem_range_self t) k l
      have hx := distance_between_closedBalls ((le_max_right L₀ (2 * B + 1)).trans (hc hab))
        (hBall a i) (hBall b j)
      rw [hij, dist_self] at hx
      exact (not_le.mpr zero_lt_one hx).elim
  let F (t : X) : Configuration m := ⟨pos t, hInjective t⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    exact (((continuous_apply (e.symm j).2).comp continuous_subtype_val).comp
      ((continuous_apply (e.symm j).1).comp hQ)).add continuous_const
  have hLayout (t : X) (a : ι) : nuclearFragmentConfiguration m (F t) ν a =
      translate (nuclearFragment m ν a) (c a) (Q t a) := by
    apply Subtype.ext
    funext j
    exact hPos t a j
  refine ⟨F, hF, hLayout, fun t => ?_⟩
  have hVariational := hUpper (Q t) (mem_range_self t) (F t) c (hLayout t)
    (fun _ _ hab => (le_max_left _ _).trans (hc hab))
  rw [fragmentGroundEnergy_neutral] at hVariational
  have hOpt : fragmentThreshold (nuclearFragment m ν) (Q t) m.electrons ≤ A t :=
    dissociationThreshold_le_allocation _ _ q
  have hLt := hStrict t₀
  change A t₀ < h at hLt
  have hLe : A t ≤ A t₀ := hMax (mem_univ t)
  dsimp only [ε] at hVariational
  linarith only [hVariational, hOpt, hLt, hLe]

end Isomerization
