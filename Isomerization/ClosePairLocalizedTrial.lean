import Isomerization.ClosePairCompactShapes
import Isomerization.ClosePairSpectatorGeometry
import Isomerization.ClosePairSpectatorMargin
import Isomerization.FragmentCoreSupportMargin

open Function Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fine-sector gain at a power-separated triple gives an actual
smooth trial of the isolated neutral pair. Every electron of this
trial lies in one of the two small near balls at any nonzero value. -/
theorem uniform_exists_supported_neutral_closePair_trial_of_dirichlet_margin
    (m : Molecule) (ν : Fin m.nuclei → ι)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (hPairPos : 0 < (nuclearSubset m ν {i, j}).electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    {η α : ℝ} (hη : 0 < η) (hα : 0 < α) :
    ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
      dist (c i) (c j) = d → ∀ D : ℝ, dist (c i) (c k) = D → η * d ^ 24 ≤ D →
      ∀ s B : ℝ, (∀ a, dist (Y.val a) (c (ν a)) ≤ B) → d + max s B ≤ D / 8 →
      ∀ q : ElectronAllocation ι m.electrons,
      q.val i + q.val j = (nuclearSubset m ν {i, j}).electrons →
      (dirichletTrialEnergies m Y (clusterOccupationSector s c q)).Nonempty →
      closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) <
        clusterOccupationThreshold m Y ν q - α / d ^ 6 →
      ∃ ψ : Spinor (q.val i + q.val j), testState ψ ∧
        (∀ s x, ψ s x ≠ 0 → ∀ a, dist (x a) (c i) < d / 8 ∨ dist (x a) (c j) < d / 8) ∧
        fragmentEnergyForm (nuclearSubset m ν {i, j}) (nuclearSubsetConfiguration m Y ν {i, j})
            (q.val i + q.val j) ψ <
          fragmentGroundEnergy (nuclearFragment m ν i) (nuclearFragmentConfiguration m Y ν i) (q.val i) +
            fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j) (q.val j) -
            (α / 4) / d ^ 6 := by
  let M := nuclearSubset m ν {i, j}
  let σ := nuclearSubsetInsertLabel m ν i {j}
  obtain ⟨restrict, _, hCompact, hNonempty, hRestrict⟩ :=
    exists_closePair_compact_shapes m ν hij hK hne
  obtain ⟨L, hL, hTrial⟩ := uniform_exists_supported_fragmentTrial_lt_of_cluster_energy_margin
    M σ hPairPos le_rfl hCompact hNonempty (half_pos hα)
  let C : ℝ := (8 * (m.electrons : ℝ) * (m.electrons : ℝ) / η) / (α / 2)
  let d₀ := max L (C + 1)
  refine ⟨d₀, hL.trans (le_max_left _ _), ?_⟩
  intro d hd Q hQ Y c hShape hNear D hFar hScale s B hCore hExtent q hCount hActive hEnergy
  have hdL : L ≤ d := (le_max_left _ _ : L ≤ d₀).trans hd
  have hC : C < d := (lt_add_of_pos_right C zero_lt_one).trans_le
    ((le_max_right _ _ : C + 1 ≤ d₀).trans hd)
  have hGroupI : closePairGroup i j i = true := by simp [closePairGroup]
  have hGroupJ : closePairGroup i j j = true := by simp [closePairGroup]
  have hGroupK : closePairGroup i j k = false := by simp [closePairGroup, hik.symm, hjk.symm]
  have hLayout := closePairSpectator_extent_of_three c i j k (closePairGroup i j)
    hGroupI hGroupJ hGroupK hCover s B (hNear.symm ▸ hExtent)
  have hIso := fragmentGroundEnergy_closePair_lt_of_powerSeparated_dirichlet_margin
    m Y ν hij hik hjk hCover c (closePairSpectatorCentres c i k) hη hα (hL.trans hdL) hScale hC
    (fun a b hab => (closePairSpectatorCentres_dist c i k hFar a b hab).ge)
    hCore hLayout q hActive hEnergy
  let H := fragmentGroundEnergy (nuclearFragment m ν i) (nuclearFragmentConfiguration m Y ν i) (q.val i) +
    fragmentGroundEnergy (nuclearFragment m ν j) (nuclearFragmentConfiguration m Y ν j) (q.val j)
  have hPairSep : Pairwise fun a b : Bool => d ≤ dist
      (c (closePairFragmentLabel i j a)) (c (closePairFragmentLabel i j b)) := by
    intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact hNear.ge
    · change d ≤ dist (c j) (c i)
      rw [dist_comm, hNear]
    · exact (hab rfl).elim
  rw [hCount] at hIso ⊢
  obtain ⟨ψ, hTest, hSupport, hE⟩ := hTrial d hdL (restrict Q) ⟨Q, hQ, rfl⟩
    (nuclearSubsetConfiguration m Y ν {i, j}) (c ∘ closePairFragmentLabel i j)
    (hRestrict Q Y c hShape) hPairSep H hIso
  refine ⟨ψ, hTest, fun z x hx a => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hSupport z x hx a
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · simpa only [H, show (α / 2) / 2 = α / 4 by ring] using hE

end Isomerization
