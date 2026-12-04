import Isomerization.ClosePairSpectatorOccupationProduct
import Isomerization.MultiClusterContactPlacement
import Isomerization.MultiClusterDecoupledTrialUpper

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι]

set_option maxHeartbeats 6500000 in
/-- A separated supported correlated pair and a supported neutral
spectator give a true strict path to first spectator contact. The
occupied constituents of the pair and the exact nuclear configuration
of the old pair are retained throughout the rigid spectator motion. -/
theorem neutralClosePairSpectator_reaches_first_contact_of_supported_factors
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (c : ι → Spatial)
    (hShape : (Y, c) ∈ fixedShapeCentreLayouts m ν Q)
    (q : ElectronAllocation ι m.electrons) {np : ℕ} (p : ElectronAllocation Bool np)
    (hOcc : ∀ a, p.val a = q.val (closePairFragmentLabel i j a))
    (hCount : np + q.val k = m.electrons)
    (hNeutral : ((nuclearFragment m ν k).electrons : ℝ) - q.val k = 0)
    {r s D : ℝ} (hr : 0 < r) (hs : 4 * r < s) (hD : 0 < D)
    (hFour : Pairwise fun a b => 4 * r ≤ dist (c a) (c b))
    (hFar : ∀ a ≠ k, s ≤ dist (c k) (c a))
    (hSepI : 2 * r + D ≤ dist (c i) (c k))
    (hSepJ : 2 * r + D ≤ dist (c j) (c k))
    (hNuc : ∀ l, dist (Y.val l) (c (ν l)) ≤ r)
    {ψ : Spinor np} {χ : Spinor (q.val k)} (hψ : testState ψ) (hχ : testState χ)
    (hψSupp : ∀ s x, ψ s x ≠ 0 → x ∈ clusterOccupationSector r (c ∘ closePairFragmentLabel i j) p)
    (hχSupp : ∀ s x, χ s x ≠ 0 → ∀ e, dist (x e) (c k) < r)
    {h : ℝ} (hBudget :
      fragmentEnergyForm (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j}) np ψ +
        fragmentEnergyForm (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) (q.val k) χ +
        ((np : ℝ) * (q.val k : ℝ) + ((nuclearSubset m ν {i, j}).electrons : ℝ) *
          (nuclearFragment m ν k).electrons) / D < h) :
    ∃ (b : ι) (z : Spatial) (W : Configuration m),
      let d := ionicMovedCentres c k z
      (b = i ∨ b = j) ∧ (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
      (∀ l, W.val l = Y.val l + if ν l = k then z else 0) ∧
      nuclearSubsetConfiguration m W ν {i, j} = nuclearSubsetConfiguration m Y ν {i, j} ∧
      dist (d k) (d b) = s ∧ (∀ a ≠ k, s ≤ dist (d k) (d a)) ∧
      (∀ l, dist (W.val l) (d (ν l)) ≤ r) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector r d q), closedMass v = 1 ∧
        closedFragmentEnergyForm m W m.electrons v < h := by
  obtain ⟨u, hu, hm, hEnergy⟩ := exists_closePairSpectator_product_trial_in_fine_occupation
    m Y ν hij hik hjk hCover q p hOcc hCount c hD hSepI hSepJ hNuc hψ hχ hψSupp hχSupp
  obtain ⟨σ, hσ⟩ := exists_clusterAssignmentAllocation_eq q
  obtain ⟨b, z, W, hbk, hAll, hTouch, hPlacement, hPath, v, hv, hvM, hvE⟩ :=
    neutralOccupationPhysical_reaches_contactShell_with_trial m Y ν σ k q hσ hNeutral hr c hFour
      hNuc ⟨u, hu⟩ hm hs hFar (hEnergy.trans_lt hBudget)
  let d := ionicMovedCentres c k z
  have hb : b = i ∨ b = j := (hCover b).elim Or.inl (fun h' => Or.inr (h'.resolve_right hbk))
  have hCore : nuclearSubsetConfiguration m W ν {i, j} = nuclearSubsetConfiguration m Y ν {i, j} := by
    apply Subtype.ext
    funext e
    let l := nuclearSubsetEmbedding m ν ({i, j} : Finset ι) e
    have hl : ν l ∈ ({i, j} : Finset ι) := nuclearSubsetEmbedding_mem m ν _ e
    have hNot : ν l ≠ k := by
      rcases Finset.mem_insert.mp hl with hli | hlj
      · rw [hli]
        exact hik
      · rw [Finset.mem_singleton.mp hlj]
        exact hjk
    change W.val l = Y.val l
    rw [hPlacement l, if_neg hNot, add_zero]
  have hWNuc (l : Fin m.nuclei) : dist (W.val l) (d (ν l)) ≤ r := by
    rw [hPlacement l]
    exact (dist_add_right _ _ _).trans_le (hNuc l)
  exact ⟨b, z, W, hb, fixedShapeCentreLayouts_ionicMoved m ν Q Y W c k z hShape hPlacement,
    hPlacement, hCore, hTouch, hAll, hWNuc, hPath, v, hv, hvM, hvE⟩

end Isomerization
