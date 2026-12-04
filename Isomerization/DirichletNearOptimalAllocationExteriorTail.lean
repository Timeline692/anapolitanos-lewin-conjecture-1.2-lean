import Isomerization.ClusterOccupationSelection
import Isomerization.DirichletAgmonExteriorTail

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

/-- On compact internal shapes, every fixed occupation with a sufficiently
small isolated energy excess has a uniform exponential exterior jet tail
for each of its normalized Dirichlet minimizers. -/
theorem uniform_nearOptimalAllocation_dirichlet_exterior_jet_tail_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ j, Configuration (nuclearFragment m ν j))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L R₀ R₁ M δ : ℝ, 0 < a ∧ 0 < L ∧ 0 < R₀ ∧ 0 < R₁ ∧ 0 ≤ M ∧ 0 < δ ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => L ≤ dist (c j) (c k)) →
      ∀ R ≥ R₀, (Pairwise fun j k => 4 * R ≤ dist (c j) (c k)) →
      ∀ q : ElectronAllocation ι n,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q n + δ →
      let Ω := clusterOccupationSector R c q
      (dirichletTrialEnergies m Y Ω).Nonempty ∧
      ∀ u : sobolevGraphClosure n, u ∈ closedDirichletFormDomain Ω → closedMass u = 1 →
        closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y Ω →
        ∀ ρ ≥ R₁, (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion ρ c,
          ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal (Real.exp (-4 * a * ρ) * M) := by
  obtain ⟨g, A, L₀, hg, hA, _, hGap⟩ :=
    multiClusterExterior_uniform_closed_form_gap_on_compact m ν hn hnZ hK hne
  let ε : ℝ := min 1 (g / 8)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεg : ε ≤ g / 8 := min_le_right _ _
  have hε₁ : ε ≤ 1 := min_le_left _ _
  obtain ⟨L₁, hL₁, hFull⟩ := dist_fragmentGroundEnergy_fragmentThreshold_le_on_compact m ν n hK hε
  obtain ⟨R₀, hR₀, hSector⟩ := clusterOccupation_dirichlet_energy_near_isolated_on_compact m ν n hK hε
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn
    (fragmentThreshold_continuous (nuclearFragment m ν) n).continuousOn
  obtain ⟨a, R₁, M, ha, hR₁, hM, hTail⟩ :=
    exists_uniform_dirichletGround_exterior_jet_tail_of_gap (ι := ι) m hn (U := U + 1) hA hg
  refine ⟨a, max L₀ L₁, R₀, R₁, M, g / 4, ha, hL₁.trans_le (le_max_right _ _), hR₀, hR₁, hM,
    by positivity, ?_⟩
  intro Q hQ Y c hShape hSep R hR hSepR q hNear
  obtain ⟨hTrials, hSectorError⟩ := hSector Q hQ Y c hShape R hR hSepR q
  have hFullError := hFull Q hQ Y c hShape (fun _ _ hjk => (le_max_right _ _).trans (hSep hjk))
  rw [Real.dist_eq] at hFullError
  have hE : fragmentGroundEnergy m Y n ≤ U + 1 := by
    have hBound := (le_abs_self _).trans (hU Q hQ)
    linarith only [(abs_le.mp hFullError).2, hBound, hε₁]
  have hClose : closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) ≤
      fragmentGroundEnergy m Y n + g / 2 := by
    linarith only [(abs_le.mp hFullError).1, (abs_le.mp hSectorError).2, hNear, hεg]
  refine ⟨hTrials, fun u hu hm he ρ hρ => ?_⟩
  exact hTail Y c (clusterOccupationSector R c q) u hu hm he hE hClose
    (hGap Q hQ Y c hShape (fun _ _ hjk => (le_max_left _ _).trans (hSep hjk))) ρ hρ

end Isomerization
