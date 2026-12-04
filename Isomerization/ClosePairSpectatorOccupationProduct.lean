import Isomerization.ClosePairSpectatorProductLift
import Isomerization.ClosePairCompactShapes

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open private sumAssignment_card from Isomerization.MultiClusterTrial in
set_option maxHeartbeats 6000000 in
/-- The physical separated pair-spectator product retains the original
fine occupation counts of both constituents of the correlated pair. -/
theorem exists_closePairSpectator_product_trial_in_fine_occupation
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (q : ElectronAllocation ι m.electrons) {np : ℕ} (p : ElectronAllocation Bool np)
    (hOcc : ∀ a, p.val a = q.val (closePairFragmentLabel i j a))
    (hCount : np + q.val k = m.electrons)
    (c : ι → Spatial) {r D : ℝ} (hD : 0 < D)
    (hSepI : 2 * r + D ≤ dist (c i) (c k))
    (hSepJ : 2 * r + D ≤ dist (c j) (c k))
    (hNuc : ∀ l, dist (Y.val l) (c (ν l)) ≤ r)
    {ψ : Spinor np} {χ : Spinor (q.val k)} (hψ : testState ψ) (hχ : testState χ)
    (hψSupp : ∀ s x, ψ s x ≠ 0 → x ∈ clusterOccupationSector r (c ∘ closePairFragmentLabel i j) p)
    (hχSupp : ∀ s x, χ s x ≠ 0 → ∀ e, dist (x e) (c k) < r) :
    ∃ u ∈ closedDirichletFormDomain (clusterOccupationSector r c q), closedMass u = 1 ∧
      closedFragmentEnergyForm m Y m.electrons u ≤
        fragmentEnergyForm (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) np ψ +
        fragmentEnergyForm (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) (q.val k) χ +
        ((np : ℝ) * (q.val k : ℝ) + ((nuclearSubset m ν {i, j}).electrons : ℝ) *
          (nuclearFragment m ν k).electrons) / D := by
  let A := closedBall (c i) r ∪ closedBall (c j) r
  let B := closedBall (c k) r
  have hSep (x : Spatial) (hx : x ∈ A) (y : Spatial) (hy : y ∈ B) : D ≤ dist x y :=
    hx.elim (fun hx' => distance_between_closedBalls hSepI hx' hy)
      (fun hx' => distance_between_closedBalls hSepJ hx' hy)
  have hNucPair (l : Fin m.nuclei) (hl : ν l = i ∨ ν l = j) : Y.val l ∈ A := by
    rcases hl with hi | hj
    · exact Or.inl (mem_closedBall.mpr (hi ▸ hNuc l))
    · exact Or.inr (mem_closedBall.mpr (hj ▸ hNuc l))
  have hNucSpec (l : Fin m.nuclei) (hl : ν l = k) : Y.val l ∈ B :=
    mem_closedBall.mpr (hl ▸ hNuc l)
  have hPairSupport (s : Spins np) (x : Positions np) (hx : ψ s x ≠ 0) (e : Fin np) : x e ∈ A := by
    obtain ⟨σ, _, hσ⟩ := (mem_clusterOccupationSector r (c ∘ closePairFragmentLabel i j) p x).mp (hψSupp s x hx)
    have he := hσ e
    cases h : σ e with
    | false => exact Or.inl (mem_closedBall.mpr (by simpa [h, closePairFragmentLabel] using he.le))
    | true => exact Or.inr (mem_closedBall.mpr (by simpa [h, closePairFragmentLabel] using he.le))
  obtain ⟨v, hv, hEnergy, hFactors⟩ := exists_closePairSpectator_product_trial m Y ν hik hjk hCover hCount hψ hχ
    (isClosed_closedBall.union isClosed_closedBall) isClosed_closedBall hD hNucPair hNucSpec hSep
    hPairSupport (fun s x hx e => mem_closedBall.mpr (hχSupp s x hx e).le)
  let w : FermionFormCore m.electrons := ⟨v, hv.1, hv.2.1⟩
  refine ⟨formCoreToClosure _ w, ?_, (closedMass_core w).trans hv.2.2, ?_⟩
  · change formCoreToClosure _ w ∈ (closedDirichletFormDomain (clusterOccupationSector r c q) : Set _)
    rw [closedDirichletFormDomain_carrier]
    apply subset_closure
    refine ⟨w, fun s x hx => ?_, rfl⟩
    obtain ⟨e, hLeft, hRight⟩ := hFactors s x hx
    obtain ⟨τ, hτ, hxτ⟩ := (mem_clusterOccupationSector r (c ∘ closePairFragmentLabel i j) p _).mp
      (hψSupp _ _ hRight)
    let fine : Fin np → ι := closePairFragmentLabel i j ∘ τ
    let global : Fin m.electrons → ι := fun l => Sum.elim (fun _ => k) fine (e.symm l)
    apply (mem_clusterOccupationSector r c q x).mpr
    refine ⟨global, ?_, ?_⟩
    · apply Subtype.ext
      funext a
      rw [clusterAssignmentAllocation_apply]
      change (Finset.univ.filter fun l => Sum.elim (fun _ => k) fine (e.symm l) = a).card = q.val a
      rw [sumAssignment_card]
      have hFineCount (b : Bool) :
          (Finset.univ.filter fun l => fine l = closePairFragmentLabel i j b).card =
            q.val (closePairFragmentLabel i j b) := by
        have hInj : Function.Injective (closePairFragmentLabel i j) := by
          intro b₁ b₂ hb
          cases b₁ <;> cases b₂ <;> simp_all [closePairFragmentLabel]
        have hFilter :
            (Finset.univ.filter fun l => fine l = closePairFragmentLabel i j b) =
              Finset.univ.filter fun l => τ l = b := by
          ext l
          simp only [Finset.mem_filter, fine, Function.comp_apply]
          exact and_congr_right fun _ => hInj.eq_iff
        rw [hFilter, ← clusterAssignmentAllocation_apply, hτ, hOcc]
      rcases hCover a with hi | hj | hk
      · subst a
        rw [if_neg hik.symm, zero_add]
        exact hFineCount false
      · subst a
        rw [if_neg hjk.symm, zero_add]
        exact hFineCount true
      · subst a
        have hZero : (Finset.univ.filter fun l => fine l = k).card = 0 := by
          apply Finset.card_filter_eq_zero_iff.mpr
          intro l _ h
          change closePairFragmentLabel i j (τ l) = k at h
          cases hτl : τ l with
          | false => exact hik (by simpa only [hτl, closePairFragmentLabel] using h)
          | true => exact hjk (by simpa only [hτl, closePairFragmentLabel] using h)
        rw [if_pos rfl, hZero, add_zero]
    · intro l
      obtain ⟨a, rfl⟩ := e.surjective l
      cases a with
      | inl j =>
        change dist (x (e (.inl j))) (c (Sum.elim (fun _ => k) fine (e.symm (e (.inl j))))) < r
        rw [e.symm_apply_apply]
        exact hχSupp _ _ hLeft j
      | inr j =>
        change dist (x (e (.inr j))) (c (Sum.elim (fun _ => k) fine (e.symm (e (.inr j))))) < r
        rw [e.symm_apply_apply]
        exact hxτ j
  · rw [closedFragmentEnergyForm_core, unnormalizedFragmentEnergyForm_of_testState m Y hv]
    exact hEnergy

end Isomerization
