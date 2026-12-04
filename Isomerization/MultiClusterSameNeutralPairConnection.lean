import Isomerization.ClosePairStrictFixedShapeConnection
import Isomerization.MultiClusterParkedNeutralContact
import Isomerization.NuclearPairSpectatorSum

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One buffered fixed-shape contact with the specified neutral close pair. -/
structure IsBufferedNeutralPairContact
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) (a b : ι)
    (γ s : ℝ) (Y : Configuration m) (c : ι → Spatial) : Prop where
  shape : (Y, c) ∈ fixedShapeCentreLayouts m ν Q
  pairUpper : dist (c a) (c b) ≤ 2 * s
  separated : Pairwise fun i j => s / 2 ≤ dist (c i) (c j)
  otherFar : ∀ i j, i ≠ j → ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
    s ^ (24 : ℕ) / 4 ≤ dist (c i) (c j)
  nuclearRadius : ∀ j, dist (Y.val j) (c (ν j)) ≤ 4 * Real.sqrt s
  trial : ∃ q : ElectronAllocation ι m.electrons,
    (∀ j, ((nuclearFragment m ν j).electrons : ℝ) - q.val j = 0) ∧
    ∃ u : closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) c q),
      closedMass u.val = 1 ∧ closedFragmentEnergyForm m Y m.electrons u.val <
        fragmentThreshold (nuclearFragment m ν) Q m.electrons - γ / s ^ (6 : ℕ)

theorem neutral_pair_threshold_eq_fixedShape
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (Y : Configuration m) (c : ι → Spatial) (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q) :
    let M := nuclearSubset m ν {a, b}
    let σ := nuclearSubsetInsertLabel m ν a {b}
    fragmentThreshold (nuclearFragment M σ)
      (nuclearFragmentConfiguration M (nuclearSubsetConfiguration m Y ν {a, b}) σ) M.electrons =
      fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons := by
  have hE (j : ι) (k : ℕ) :
      fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j) k =
        fragmentGroundEnergy (nuclearFragment m ν j) (Q j) k := by
    rw [hY j, fragmentGroundEnergy_translate]
  have hOptY (q : ElectronAllocation ι m.electrons) :
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j)
        (nuclearFragment m ν j).electrons) ≤
      ∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j) (q.val j) := by
    simp only [hE]
    exact hOpt.trans_le (dissociationThreshold_le_allocation _ _ q)
  simpa only [hE] using fragmentThreshold_closePair_eq_neutral_of_full_neutral_optimal m Y ν hab hOptY

set_option maxRecDepth 10000 in
set_option maxHeartbeats 11000000 in
/-- Two buffered neutral contacts with the same designated pair belong to
the same full molecular strict sublevel component. The spectator sites
are chosen after the compact isolated pair path. -/
theorem exists_joinedIn_bufferedNeutral_samePair
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ S : ℝ, 4 ≤ S ∧ ∀ s₀ s₁ : ℝ, S ≤ s₀ → S ≤ s₁ →
      ∀ (Y₀ Y₁ : Configuration m) (c₀ c₁ : ι → Spatial),
        IsBufferedNeutralPairContact m ν Q a b γ₀ s₀ Y₀ c₀ →
        IsBufferedNeutralPairContact m ν Q a b γ₁ s₁ Y₁ c₁ →
        JoinedIn {Y | groundEnergy m Y < E} Y₀ Y₁ := by
  intro E
  let A : Finset ι := {a, b}
  let M := nuclearSubset m ν A
  let D := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
    fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
  obtain ⟨L₀, hConnect⟩ :=
    exists_closePair_strict_connection_for_full_layouts_of_neutral_optimal m ν hν Q hab hOpt
  obtain ⟨B₀, hB₀, hPair₀⟩ := uniform_neutral_powerContact_isolatedPair_below_threshold m ν Q hγ₀
  obtain ⟨B₁, _, hPair₁⟩ := uniform_neutral_powerContact_isolatedPair_below_threshold m ν Q hγ₁
  obtain ⟨P₀, _, hPark₀⟩ := uniform_parkedNeutralContact_below_threshold m ν Q hγ₀
  obtain ⟨P₁, _, hPark₁⟩ := uniform_parkedNeutralContact_below_threshold m ν Q hγ₁
  let S := max (2 * L₀) (max (max B₀ B₁) (max P₀ P₁))
  have hPairBound : max B₀ B₁ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hParkBound : max P₀ P₁ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hS : 4 ≤ S := hB₀.trans ((le_max_left _ _).trans hPairBound)
  refine ⟨S, hS, fun s₀ s₁ hs₀ hs₁ Y₀ Y₁ c₀ c₁ h₀ h₁ => ?_⟩
  have hsPos₀ : 0 < s₀ := (by norm_num : (0 : ℝ) < 4).trans_le (hS.trans hs₀)
  have hsPos₁ : 0 < s₁ := (by norm_num : (0 : ℝ) < 4).trans_le (hS.trans hs₁)
  obtain ⟨q₀, hNeutral₀, u₀, hm₀, he₀⟩ := h₀.trial
  obtain ⟨q₁, hNeutral₁, u₁, hm₁, he₁⟩ := h₁.trial
  have hq (q : ElectronAllocation ι m.electrons)
      (hq : ∀ j, ((nuclearFragment m ν j).electrons : ℝ) - q.val j = 0) :
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) = E := by
    have hCount (j : ι) : q.val j = (nuclearFragment m ν j).electrons := by
      have h := (sub_eq_zero.mp (hq j)).symm
      exact_mod_cast h
    simpa only [hCount] using hOpt
  have hi₀ := hPair₀ s₀ ((le_max_left _ _).trans (hPairBound.trans hs₀)) Y₀ c₀ h₀.shape
    a b hab h₀.pairUpper h₀.otherFar h₀.nuclearRadius q₀ hNeutral₀ (hq q₀ hNeutral₀)
    u₀.val u₀.property hm₀ he₀
  have hi₁ := hPair₁ s₁ ((le_max_right _ _).trans (hPairBound.trans hs₁)) Y₁ c₁ h₁.shape
    a b hab h₁.pairUpper h₁.otherFar h₁.nuclearRadius q₁ hNeutral₁ (hq q₁ hNeutral₁)
    u₁.val u₁.property hm₁ he₁
  have hIso₀ : groundEnergy M (nuclearSubsetConfiguration m Y₀ ν A) < D :=
    hi₀.trans_le ((sub_le_self _ (by positivity)).trans_eq
      (neutral_pair_threshold_eq_fixedShape m ν Q hab hOpt Y₀ c₀ h₀.shape))
  have hIso₁ : groundEnergy M (nuclearSubsetConfiguration m Y₁ ν A) < D :=
    hi₁.trans_le ((sub_le_self _ (by positivity)).trans_eq
      (neutral_pair_threshold_eq_fixedShape m ν Q hab hOpt Y₁ c₁ h₁.shape))
  have hStart₀ : L₀ ≤ dist (c₀ a) (c₀ b) := by
    have hs := (le_max_left (2 * L₀) _).trans hs₀
    exact (by linarith only [hs] : L₀ ≤ s₀ / 2).trans (h₀.separated hab)
  have hStart₁ : L₀ ≤ dist (c₁ a) (c₁ b) := by
    have hs := (le_max_left (2 * L₀) _).trans hs₁
    exact (by linarith only [hs] : L₀ ≤ s₁ / 2).trans (h₁.separated hab)
  obtain ⟨p, hp⟩ := hConnect Y₀ Y₁ c₀ c₁ hStart₀ hStart₁ h₀.shape h₁.shape hIso₀ hIso₁
  let J := NuclearSubsetSpectator A
  let Z (j : J) := Q j.val
  let ns (j : J) := (nuclearFragment m ν j.val).electrons
  have hTotal : M.electrons + ∑ j, ns j = m.electrons := by
    change (nuclearSubset m ν {a, b}).electrons + (∑ j : J, (nuclearFragment m ν j.val).electrons) = _
    rw [nuclearSubsetPair_electrons_eq m ν hab]
    exact (sum_pair_and_spectators (fun j => (nuclearFragment m ν j).electrons) hab).trans
      (sum_nuclearFragment_electrons m ν)
  have hD : D + (∑ j : J, fragmentGroundEnergy (nuclearFragment m ν j.val) (Z j) (ns j)) = E :=
    (sum_pair_and_spectators
      (fun j => fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons)
      hab).trans hOpt
  have hBelow (t : unitInterval) : fragmentGroundEnergy M (p t) M.electrons < D := by
    rw [fragmentGroundEnergy_neutral]
    exact hp t
  obtain ⟨L, _, hLift⟩ := exists_nuclearSubsetSpectators_strict_pathLift
    m ν A p Z M.electrons ns hTotal D hBelow
  let H₀ := s₀ ^ (24 : ℕ) / 16
  let H₁ := s₁ ^ (24 : ℕ) / 16
  let B := max L (max (3 * H₀) (3 * H₁))
  let R := B + ‖c₀ a‖
  have hBR : B ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hL : L ≤ B := le_max_left _ _
  have hH₀ : 3 * H₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hH₁ : 3 * H₁ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hHpos₀ : 0 ≤ H₀ := by dsimp [H₀]; positivity
  have hHpos₁ : 0 ≤ H₁ := by dsimp [H₁]; positivity
  obtain ⟨sites, hSites, hSep⟩ := exists_far_spectator_target_sites
    (κ := SpectatorOutsidePairIndex a b) (c₀ a) (c₁ a) R
  obtain ⟨X₀, hX₀, _, _, hM₀, _, hPath₀, _, _⟩ :=
    hPark₀ s₀ ((le_max_left _ _).trans (hParkBound.trans hs₀)) Y₀ c₀ h₀.shape a b hab
      h₀.pairUpper h₀.separated h₀.otherFar h₀.nuclearRadius q₀ hNeutral₀ (hq q₀ hNeutral₀)
      u₀ hm₀ he₀ sites (fun k => hH₀.trans (hBR.trans (hSites k).1))
      (fun _ _ hij => (by linarith only [hHpos₀] : 2 * H₀ ≤ 3 * H₀).trans
        (hH₀.trans (hBR.trans (hSep hij))))
  obtain ⟨X₁, hX₁, _, _, hM₁, _, hPath₁, _, _⟩ :=
    hPark₁ s₁ ((le_max_right _ _).trans (hParkBound.trans hs₁)) Y₁ c₁ h₁.shape a b hab
      h₁.pairUpper h₁.separated h₁.otherFar h₁.nuclearRadius q₁ hNeutral₁ (hq q₁ hNeutral₁)
      u₁ hm₁ he₁ sites (fun k => hH₁.trans (hBR.trans (hSites k).2))
      (fun _ _ hij => (by linarith only [hHpos₁] : 2 * H₁ ≤ 3 * H₁).trans
        (hH₁.trans (hBR.trans (hSep hij))))
  let idx (j : J) : SpectatorOutsidePairIndex a b :=
    ⟨j.val, fun h => j.property (by simp [A, h]), fun h => j.property (by simp [A, h])⟩
  let c (j : J) := sites (idx j)
  have hNorm (j : J) : L ≤ ‖c j‖ := by
    have hSite : R ≤ dist (c j) (c₀ a) := (hSites (idx j)).1
    have hTri := dist_triangle (c j) 0 (c₀ a)
    rw [dist_zero_right, dist_zero_left] at hTri
    dsimp [R] at hSite
    linarith only [hSite, hTri, hL]
  have hc : Pairwise fun i j : J => L ≤ dist (c i) (c j) := by
    intro i j hij
    have hne : idx i ≠ idx j := fun h =>
      hij (Subtype.ext (congrArg (fun k : SpectatorOutsidePairIndex a b => k.val) h))
    exact hL.trans (hBR.trans (hSep hne))
  have hSpec (X : Configuration m) (d : ι → Spatial)
      (hX : (X, spectatorCentreLayout d a b sites) ∈ fixedShapeCentreLayouts m ν Q)
      (j : J) : nuclearFragmentConfiguration m X ν j.val =
        translate (nuclearFragment m ν j.val) (c j) (Z j) := by
    have h := hX j.val
    change nuclearFragmentConfiguration m X ν j.val =
      translate (nuclearFragment m ν j.val) (spectatorCentreLayout d a b sites j.val) (Q j.val) at h
    rw [show spectatorCentreLayout d a b sites j.val = c j from
      spectatorCentreLayout_spectator d a b sites (idx j)] at h
    exact h
  obtain ⟨path, hPath⟩ := hLift c hNorm hc X₀ X₁ hM₀ hM₁ (hSpec X₀ c₀ hX₀) (hSpec X₁ c₁ hX₁)
  have hJoined : JoinedIn {Y | groundEnergy m Y < E} X₀ X₁ :=
    ⟨path, fun t => (hPath t).2.2.trans_eq hD⟩
  exact hPath₀.trans (hJoined.trans hPath₁.symm)

end Isomerization
