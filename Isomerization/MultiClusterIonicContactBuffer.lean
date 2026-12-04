import Isomerization.MultiClusterDirichletContactBuffer
import Isomerization.MultiClusterIonicPhysicalEscape

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

set_option maxHeartbeats 5000000 in
/-- At contact, a strict transported occupation trial admits an
inverse-sixth improvement in the same molecular strict sublevel.
The chosen pair remains close and all other labels retain their inherited
separation from the pair, up to the explicit displacement error. -/
theorem uniform_ionicOccupation_contact_buffer_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    {K : Set (∀ j, Configuration (nuclearFragment m ν j))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ δ S u₀ ρ γ : ℝ, 0 < δ ∧ 1 ≤ S ∧ 0 < u₀ ∧ 0 < ρ ∧ ρ ≤ 1 / 16 ∧ 0 < γ ∧
      ∀ s ≥ S, ∀ Q ∈ K, ∀ (Y W : Configuration m) (c : ι → Spatial) (a b : ι) (z : Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      b ≠ a → ∀ L ≥ s, Pairwise (fun i j => L ≤ dist (c i) (c j)) →
      (∀ k ≠ a, s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z k)) →
      dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s →
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) →
      ∀ q : ElectronAllocation ι m.electrons,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q m.electrons + δ →
      ∀ (t h : ℝ), t ≤ s / 16 → ∀ v : sobolevGraphClosure m.electrons,
      v ∈ closedDirichletFormDomain (clusterOccupationSector t (ionicMovedCentres c a z) q) →
      closedMass v = 1 → closedFragmentEnergyForm m W m.electrons v < h →
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W →
      ∃ (W' : Configuration m) (d : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m W' ν j = translate (nuclearFragment m ν j) (d j) (Q j)) ∧
        |dist (d a) (d b) - s| ≤ 2 * ρ * s ∧
        (∀ k, k ≠ a → k ≠ b →
          L - s - 2 * ρ * s ≤ dist (d a) (d k) ∧ L - 2 * ρ * s ≤ dist (d b) (d k)) ∧
        (∀ i j, i ≠ j → s / 2 ≤ dist (d i) (d j)) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W' ∧
        ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector (max t u₀) d q),
          closedMass w = 1 ∧ closedFragmentEnergyForm m W' m.electrons w < h - γ / s ^ (6 : ℕ) := by
  obtain ⟨δ, S, u₀, ρ, γ, hδ, hS, hu₀, hρ, hρSmall, hγ, hBuffer⟩ :=
    uniform_dirichletOccupation_contact_buffer_on_compact m ν hν hn hK hne
  refine ⟨δ, S, u₀, ρ, γ, hδ, hS, hu₀, hρ, hρSmall, hγ, ?_⟩
  intro s hs Q hQ Y W c a b z hShape hba L hLs hL hSep hTouch hPlace q hNear t h ht v hv hvM hvE hPath
  let c' := ionicMovedCentres c a z
  have hStationary (k : ι) (hka : k ≠ a) : c' k = c k := by
    simp only [c', ionicMovedCentres, if_neg hka, add_zero]
  have hW (j : ι) : nuclearFragmentConfiguration m W ν j =
      translate (nuclearFragment m ν j) (c' j) (Q j) := by
    apply Subtype.ext
    funext i
    have hi := congrArg (fun X : Configuration (nuclearFragment m ν j) => X.val i) (hShape j)
    change Y.val (nuclearFragmentEmbedding m ν j i) = (Q j).val i + c j at hi
    change W.val (nuclearFragmentEmbedding m ν j i) = (Q j).val i + c' j
    rw [hPlace, nuclearFragmentEmbedding_label m ν j i, hi, add_assoc]
    rfl
  have hAll (i j : ι) (hij : i ≠ j) : s ≤ dist (c' i) (c' j) := by
    by_cases hia : i = a
    · subst i
      exact hSep j hij.symm
    by_cases hja : j = a
    · subst j
      rw [dist_comm]
      exact hSep i hia
    rw [hStationary i hia, hStationary j hja]
    exact hLs.trans (hL hij)
  obtain ⟨W', d, hD, hDist, hFar, _, hConnected, hTrial⟩ :=
    hBuffer s hs Q hQ W c' hW hAll ⟨a, b, hba.symm, hTouch⟩ q hNear t h ht v hv hvM hvE
  have hPair : |dist (d a) (d b) - s| ≤ 2 * ρ * s := hTouch ▸ hDist a b
  have hSpectator (k : ι) (hka : k ≠ a) (hkb : k ≠ b) :
      L - s - 2 * ρ * s ≤ dist (d a) (d k) ∧ L - 2 * ρ * s ≤ dist (d b) (d k) := by
    have hBk : L ≤ dist (c' b) (c' k) := by
      rw [hStationary b hba, hStationary k hka]
      exact hL hkb.symm
    have hTri := dist_triangle (c' b) (c' a) (c' k)
    rw [dist_comm (c' b) (c' a), hTouch] at hTri
    exact ⟨by linarith only [hBk, hTri, (abs_le.mp (hDist a k)).1],
      by linarith only [hBk, (abs_le.mp (hDist b k)).1]⟩
  exact ⟨W', d, hD, hPair, hSpectator, hFar, hPath.trans hConnected, hTrial⟩

end Isomerization
