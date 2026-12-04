import Isomerization.DirichletOccupiedUnitSupport
import Isomerization.DirichletBothEmptyUnitSupport
import Isomerization.DirichletGroundState

open Filter Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- A normalized Dirichlet minimizer at any sufficiently separated
near-optimal occupation yields a unit physical translation support with
common inverse-eighth curvature, including when its closest pair is
doubly empty. -/
theorem uniform_nearOptimal_dirichlet_occupation_unit_supports_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ δ S R₀ γ : ℝ, 0 < δ ∧ 1 ≤ S ∧ 0 < R₀ ∧ 0 < γ ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      ∀ r ≥ S, (∀ i j, i ≠ j → r ≤ dist (c i) (c j)) → ∀ s ≥ R₀, s < r / 8 →
      ∀ q : ElectronAllocation ι m.electrons,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q m.electrons + δ →
      ∀ {a b : ι}, a ≠ b → dist (c a) (c b) = r → (∃ i, ν i = a) → (∃ j, ν j = b) →
      (dirichletTrialEnergies m Y (clusterOccupationSector s c q)).Nonempty ∧
      ∃ (v : FragmentDisplacements ι) (g : ℝ → ℝ), ‖v‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧
        g 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ∧
        iteratedDeriv 2 g 0 ≤ -(γ / r ^ 8) ∧
        ∀ᶠ t : ℝ in 𝓝 0, ∃ Z : Configuration m,
          (∀ j, Z.val j = Y.val j + fragmentBlockDisplacement (t • v) (ν j)) ∧
          closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + fragmentBlockDisplacement (t • v)) q)
            ≤ g t := by
  obtain ⟨δ, S₁, R₁, γ₁, hδ, hS₁, hR₁, hγ₁, hOccupied⟩ :=
    uniform_nearOptimal_dirichlet_occupied_unit_support_on_compact m ν hn hK hne
  obtain ⟨R₂, _hR₂, hSector⟩ := clusterOccupation_dirichlet_energy_near_isolated_on_compact
    m ν m.electrons hK (by norm_num : (0 : ℝ) < 1)
  obtain ⟨H, _hH, hNuc⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let S := max S₁ (8 * H)
  let R₀ := max R₁ R₂
  let N := (Fintype.card (ι × Fin 3) : ℝ)
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast Fintype.card_pos (α := ι × Fin 3)
  let γ₂ := 1 / (256 * N)
  have hγ₂ : 0 < γ₂ := by dsimp [γ₂]; positivity
  let γ := min γ₁ γ₂
  have hγ : 0 < γ := lt_min hγ₁ hγ₂
  refine ⟨δ, S, R₀, γ, hδ, hS₁.trans (le_max_left _ _), hR₁.trans_le (le_max_left _ _), hγ, ?_⟩
  intro Q hQ Y c hShape r hr hSep s hs hsCore q hNear a b hab hClosest ha hb
  have hr₁ : S₁ ≤ r := (le_max_left _ _).trans hr
  have hrone : 1 ≤ r := hS₁.trans hr₁
  have hr₀ : 0 < r := zero_lt_one.trans_le hrone
  have hs₁ : R₁ ≤ s := (le_max_left _ _).trans hs
  have hs₂ : R₂ ≤ s := (le_max_right _ _).trans hs
  have hSep₄ : Pairwise fun i j => 4 * s ≤ dist (c i) (c j) := fun i j hij =>
    (by linarith only [hsCore, hr₀] : 4 * s ≤ r).trans (hSep i j hij)
  have hTrial := (hSector Q hQ Y c hShape s hs₂ hSep₄ q).1
  have hBounded : Bornology.IsBounded (clusterOccupationSector s c q) := by
    apply (multiClusterInteriorRegion_isBounded (n := m.electrons) s c).subset
    intro x hx
    obtain ⟨η, _, hη⟩ := (mem_clusterOccupationSector s c q x).mp hx
    exact (mem_multiClusterInteriorRegion s c x).mpr fun i => ⟨η i, hη i⟩
  obtain ⟨u, hu, hm, hMin⟩ := exists_closedDirichlet_groundMinimizer m Y hBounded hTrial
  refine ⟨hTrial, ?_⟩
  by_cases hOcc : 0 < q.val a ∨ 0 < q.val b
  · obtain ⟨v, g, hv, hDiff, hContact, hNeg, hUpper⟩ :=
      hOccupied Q hQ Y c hShape r hr₁ hSep s hs₁ hsCore q hNear hab hClosest ha hb hOcc u hu hm hMin
    have hMargin : γ / r ^ (8 : ℕ) ≤ γ₁ / r ^ (8 : ℕ) :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    exact ⟨v, g, hv, hDiff, hContact, hNeg.trans (neg_le_neg hMargin), hUpper⟩
  · have hqa : q.val a = 0 := Nat.eq_zero_of_not_pos (fun h => hOcc (Or.inl h))
    have hqb : q.val b = 0 := Nat.eq_zero_of_not_pos (fun h => hOcc (Or.inr h))
    have hCore (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ r / 8 := by
      have hJ := mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hNuc Q hQ) hShape j)
      have hHr := (le_max_right S₁ (8 * H)).trans hr
      linarith only [hJ, hHr]
    obtain ⟨v, g, hv, hDiff, hContact, hNeg, hUpper⟩ :=
      exists_dirichlet_both_empty_negative_unit_support m Y ν hr₀ hsCore c hSep hCore hab hClosest ha hb q hqa hqb u hu hm hMin
    have hMargin : γ / r ^ (8 : ℕ) ≤ γ₂ / r ^ (3 : ℕ) :=
      (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (div_le_div_of_nonneg_left hγ₂.le (by positivity) (pow_le_pow_right₀ hrone (by decide)))
    refine ⟨v, g, hv, hDiff, hContact, ?_, hUpper⟩
    have hNeg' : iteratedDeriv 2 g 0 ≤ -(γ₂ / r ^ 3) := by
      convert hNeg using 1
      dsimp only [γ₂, N]
      ring
    exact hNeg'.trans (neg_le_neg hMargin)

end Isomerization
