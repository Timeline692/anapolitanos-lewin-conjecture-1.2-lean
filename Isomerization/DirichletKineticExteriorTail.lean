import Isomerization.DirichletAgmonExteriorTail
import Isomerization.FragmentTranslationKineticExteriorTail

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

/-- The exterior kinetic graph weight of a near-ground Dirichlet
minimizer is exponentially small, with one estimate for all its
admissible occupation domains. -/
theorem uniform_nearGroundDirichlet_fragmentTranslationKineticExteriorWeight_le_exp_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L r₀ C g : ℝ, 0 < a ∧ 0 < L ∧ 0 < r₀ ∧ 0 ≤ C ∧ 0 < g ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) →
        ∀ (Ω : Set (Positions n)) (u : sobolevGraphClosure n),
          u ∈ closedDirichletFormDomain Ω → closedMass u = 1 →
          closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y Ω →
          closedDirichletGroundEnergy m Y Ω ≤ fragmentGroundEnergy m Y n + g →
          ∀ r ≥ r₀, closedFragmentTranslationKineticExteriorWeight r c u ≤ C * Real.exp (-a * r) := by
  obtain ⟨g, R, L, hg, hR, _, hGap⟩ :=
    multiClusterExterior_uniform_closed_form_gap_on_compact m ν hn hnZ hK hne
  obtain ⟨L₁, hL₁, hUpper⟩ := fragmentGroundEnergy_le_clusterThreshold_on_compact m ν n hK
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn
    (fragmentThreshold_continuous (nuclearFragment m ν) n).continuousOn
  obtain ⟨a, R₁, M, ha, hR₁, hM, hTail⟩ :=
    exists_uniform_dirichletGround_exterior_jet_tail_of_gap (ι := ι) m hn (U := U + 1) hR hg
  refine ⟨a / 4, max L L₁, 16 * R₁, 4 * (Fintype.card (Spins n) : ℝ) * (n : ℝ) * M,
    g / 2, by positivity, hL₁.trans_le (le_max_right _ _), by positivity, by positivity, by positivity, ?_⟩
  intro Q hQ Y c hY hSep Ω u hu hm he hClose r hr
  have hE : fragmentGroundEnergy m Y n ≤ U + 1 :=
    (hUpper Q hQ Y c hY (fun i j hij => (le_max_right _ _).trans (hSep hij))).trans
      (add_le_add_right ((le_abs_self _).trans (hU Q hQ)) _)
  have h := hTail Y c Ω u hu hm he hE hClose
    (hGap Q hQ Y c hY (fun i j hij => (le_max_left _ _).trans (hSep hij))) (r / 16) (by linarith)
  rw [show -4 * a * (r / 16) = -(a / 4) * r by ring] at h
  exact (closedFragmentTranslationKineticExteriorWeight_le_of_lintegral_bound r c u
    (mul_nonneg (Real.exp_nonneg _) hM) h).trans_eq (by ring)

/-- Large cluster interiors and their ground-energy-minimizing occupation
domains obey the exterior kinetic tail bound. The occupation can change
with the internal shapes, centres and Dirichlet radius. -/
theorem uniform_minimizingDirichlet_fragmentTranslationKineticExteriorWeight_le_exp_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L R₀ r₀ C : ℝ, 0 < a ∧ 0 < L ∧ 0 < R₀ ∧ 0 < r₀ ∧ 0 ≤ C ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ R ≥ R₀,
        ∀ (Ω : Set (Positions n)) (u : sobolevGraphClosure n),
          closedDirichletGroundEnergy m Y Ω ≤
            closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) (4 * R) c) →
          u ∈ closedDirichletFormDomain Ω → closedMass u = 1 →
          closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y Ω →
          ∀ r ≥ r₀, closedFragmentTranslationKineticExteriorWeight r c u ≤ C * Real.exp (-a * r) := by
  obtain ⟨a, L, r₀, C, g, ha, hL, hr₀, hC, hg, hTail⟩ :=
    uniform_nearGroundDirichlet_fragmentTranslationKineticExteriorWeight_le_exp_on_compact
      m ν hn hnZ hK hne
  obtain ⟨a₁, L₁, R₁, C₁, ha₁, _, hR₁, hC₁, hApprox⟩ :=
    uniform_closedDirichletGroundEnergy_approximation_on_compact m ν hn hnZ hK hne
  let R₀ := max R₁ (max 1 (C₁ / g))
  refine ⟨a, max L L₁, R₀, r₀, C, ha, hL.trans_le (le_max_left _ _),
    hR₁.trans_le (le_max_left _ _), hr₀, hC, ?_⟩
  intro Q hQ Y c hY hSep R hR Ω u hΩ hu hm he
  have hR₁R : R₁ ≤ R := (le_max_left _ _).trans hR
  have hRpos := hR₁.trans_le hR₁R
  have hOne : 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hC₁R : C₁ / g ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have hSq : R ≤ R ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hOne hRpos.le]
  have hSmall : C₁ * Real.exp (-2 * a₁ * R) / R ^ 2 ≤ g := by
    apply (div_le_iff₀ (sq_pos_of_pos hRpos)).2
    have hExp : Real.exp (-2 * a₁ * R) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg ha₁.le hRpos.le])
    exact (mul_le_of_le_one_right hC₁ hExp).trans
      (((div_le_iff₀ hg).1 (hC₁R.trans hSq)).trans_eq (mul_comm _ _))
  have hInt := (hApprox Q hQ Y c hY (fun i j hij => (le_max_right _ _).trans (hSep hij))
    R hR₁R).2.2
  exact hTail Q hQ Y c hY (fun i j hij => (le_max_left _ _).trans (hSep hij)) Ω u hu hm he
    (hΩ.trans (hInt.trans (add_le_add_left hSmall _)))

end Isomerization
