import Isomerization.ClusterOccupationUpper
import Isomerization.DirichletOccupationSixthOrderExit
import Isomerization.DirichletSectorVariational

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

omit [Nontrivial ι] [LinearOrder ι] in
private theorem clusterOccupationSector_subset_of_radius_le
    {n : ℕ} {small large : ℝ} (h : small ≤ large) (c : ι → Spatial) (q : ElectronAllocation ι n) :
    clusterOccupationSector small c q ⊆ clusterOccupationSector large c q := by
  intro x hx
  obtain ⟨σ, hσ, hxσ⟩ := (mem_clusterOccupationSector small c q x).mp hx
  exact (mem_clusterOccupationSector large c q x).mpr ⟨σ, hσ, fun i => (hxσ i).trans_le h⟩

set_option maxHeartbeats 5000000 in
/-- A normalized closed trial at a well-separated contact can enter a
strict physical path that gains a uniform inverse-sixth energy margin.
Every label and shape is retained, and each spectator distance changes
by at most twice the displacement scale. -/
theorem uniform_dirichletOccupation_contact_buffer_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ δ S u₀ ρ γ : ℝ, 0 < δ ∧ 1 ≤ S ∧ 0 < u₀ ∧ 0 < ρ ∧ ρ ≤ 1 / 16 ∧ 0 < γ ∧
      ∀ s ≥ S, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
      (∀ a b, a ≠ b → s ≤ dist (c a) (c b)) →
      (∃ a b, a ≠ b ∧ dist (c a) (c b) = s) →
      ∀ q : ElectronAllocation ι m.electrons,
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) ≤
        fragmentThreshold (nuclearFragment m ν) Q m.electrons + δ →
      ∀ (t h : ℝ), t ≤ s / 16 → ∀ u : sobolevGraphClosure m.electrons,
        u ∈ closedDirichletFormDomain (clusterOccupationSector t c q) →
        closedMass u = 1 → closedFragmentEnergyForm m Y m.electrons u < h →
      ∃ (W : Configuration m) (c' : ι → Spatial),
        (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (c' a) (Q a)) ∧
        (∀ a b, |dist (c' a) (c' b) - dist (c a) (c b)| ≤ 2 * ρ * s) ∧
        (∀ a b, a ≠ b → s / 2 ≤ dist (c' a) (c' b)) ∧
        closedDirichletGroundEnergy m W (clusterOccupationSector (max t u₀) c' q) < h - γ / s ^ (6 : ℕ) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
        ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (max t u₀) c' q),
          closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < h - γ / s ^ (6 : ℕ) := by
  obtain ⟨δ, S₀, R₀, ρ₀, κ, hδ, hS₀, hR₀, hρ₀, hκ, hExit⟩ :=
    uniform_nearOptimal_dirichletOccupation_sixthOrder_exit_on_compact m ν hν hn hK hne
  obtain ⟨B, d, _, _, hUpper⟩ :=
    closedDirichletGroundEnergy_le_clusterOccupation_on_compact m ν m.electrons hK zero_lt_one
  let u₀ := max R₀ (B + 1)
  let S := max S₀ (max (16 * u₀) (2 * (2 * B + d)))
  let ρ := min ρ₀ (1 / 16)
  let γ := κ * ρ ^ (2 : ℕ)
  have hρ : 0 < ρ := lt_min hρ₀ (by norm_num)
  have hρSmall : ρ ≤ 1 / 16 := min_le_right _ _
  have hu₀ : 0 < u₀ := hR₀.trans_le (le_max_left _ _)
  have hS : 1 ≤ S := hS₀.trans (le_max_left _ _)
  refine ⟨δ, S, u₀, ρ, γ, hδ, hS, hu₀, hρ, hρSmall, mul_pos hκ (pow_pos hρ _), ?_⟩
  intro s hs Q hQ Y c hShape hCentre hClosest q hNear t h ht u hu huM huE
  let R := max t u₀
  have hsPos : 0 < s := zero_lt_one.trans_le (hS.trans hs)
  have hs₀ : S₀ ≤ s := (le_max_left _ _).trans hs
  have hu₀s : u₀ ≤ s / 16 := by
    have h := (le_max_left (16 * u₀) (2 * (2 * B + d))).trans ((le_max_right S₀ _).trans hs)
    linarith only [h]
  have hR₀R : R₀ ≤ R := (le_max_left R₀ (B + 1)).trans (le_max_right t u₀)
  have hRsize : R ≤ s / 16 := max_le ht hu₀s
  have huR : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q) :=
    closedDirichletFormDomain_mono (clusterOccupationSector_subset_of_radius_le (le_max_left t u₀) c q) hu
  have hEntrance := (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Y huR
    (huM.symm ▸ zero_lt_one)).2
  rw [huM, div_one] at hEntrance
  have hE₀ : closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) < h :=
    hEntrance.trans_lt huE
  obtain ⟨hSep, y, hy, hMargin, displacement, path, hDisplacement, hAlong, _, hStrict⟩ :=
    hExit s hs₀ ρ hρ (min_le_left _ _) R hR₀R hRsize Q hQ Y c hShape hCentre hClosest q hNear
  let W := fragmentTranslatedConfiguration Y ν hSep y
  let c' := c + fragmentBlockDisplacement y
  have hyBall : y ∈ ball (0 : FragmentDisplacements ι) (2 * ρ * s) := by
    rw [mem_ball, dist_zero_right, hy]
    linarith only [mul_pos hρ hsPos]
  have hShape' (j : ι) : nuclearFragmentConfiguration m W ν j =
      translate (nuclearFragment m ν j) (c' j) (Q j) :=
    nuclearFragmentConfiguration_fragmentTranslatedConfiguration Y ν c Q hShape hSep hyBall j
  have hDistance (v : FragmentDisplacements ι) (hv : ‖v‖ ≤ ρ * s) (a b : ι) :
      |dist ((c + fragmentBlockDisplacement v) a) ((c + fragmentBlockDisplacement v) b) -
        dist (c a) (c b)| ≤ 2 * ρ * s := by
    have hDist := dist_dist_shiftedFragmentCentres_le c v a b
    rw [Real.dist_eq] at hDist
    exact hDist.trans (by linarith only [hv])
  have hShift (v : FragmentDisplacements ι) (hv : ‖v‖ ≤ ρ * s) (a b : ι) (hab : a ≠ b) :
      s / 2 ≤ dist ((c + fragmentBlockDisplacement v) a) ((c + fragmentBlockDisplacement v) b) := by
    have h := (abs_le.mp (hDistance v hv a b)).1
    have hSmall := mul_le_mul_of_nonneg_right hρSmall hsPos.le
    linarith only [h, hCentre a b hab, hSmall, hsPos]
  have hRemain : 2 * B + d ≤ s / 2 := by
    have h := (le_max_right (16 * u₀) (2 * (2 * B + d))).trans ((le_max_right S₀ _).trans hs)
    linarith only [h]
  have hRadius : B < R :=
    (lt_add_of_pos_right B zero_lt_one).trans_le ((le_max_right R₀ (B + 1)).trans (le_max_right t u₀))
  have hPath (τ : unitInterval) : groundEnergy m (path τ) < h := by
    rcases eq_or_lt_of_le τ.property.1 with hτ | hτ
    · have hτ0 : τ = 0 := Subtype.ext hτ.symm
      rw [hτ0, path.source, ← fragmentGroundEnergy_neutral]
      exact (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Y huR
        (huM.symm ▸ zero_lt_one)).1.trans_lt hE₀
    let v := displacement τ
    let d' := c + fragmentBlockDisplacement v
    have hvBall : v ∈ ball (0 : FragmentDisplacements ι) (2 * ρ * s) := by
      rw [mem_ball, dist_zero_right]
      exact (hDisplacement τ).trans_lt (by linarith only [mul_pos hρ hsPos])
    have hV (a : ι) : nuclearFragmentConfiguration m (path τ) ν a =
        translate (nuclearFragment m ν a) (d' a) (Q a) := by
      rw [hAlong τ]
      exact nuclearFragmentConfiguration_fragmentTranslatedConfiguration Y ν c Q hShape hSep hvBall a
    have hActive := (hUpper Q hQ (path τ) d' hV
      (fun _ _ hab => hRemain.trans (hShift v (hDisplacement τ) _ _ hab)) R hRadius q).1
    rw [← fragmentGroundEnergy_neutral]
    exact (fragmentGroundEnergy_le_closedDirichletGroundEnergy m (path τ) hActive).trans_lt
      ((hStrict τ hτ).trans hE₀)
  have hWmargin : closedDirichletGroundEnergy m W (clusterOccupationSector R c' q) <
      h - γ / s ^ (6 : ℕ) :=
    hMargin.trans (sub_lt_sub_right hE₀ _)
  have hActive := (hUpper Q hQ W c' hShape'
    (fun _ _ hab => hRemain.trans (hShift y hy.le _ _ hab)) R hRadius q).1
  obtain ⟨E, ⟨v, ⟨hv, hvM⟩, rfl⟩, hvE⟩ := exists_lt_of_csInf_lt hActive hWmargin
  exact ⟨W, c', hShape', hDistance y hy.le, hShift y hy.le,
    hWmargin, ⟨path, hPath⟩, v, hv, hvM, hvE⟩

end Isomerization
