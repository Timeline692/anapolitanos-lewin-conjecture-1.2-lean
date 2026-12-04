import Isomerization.GroundFragmentTranslationBothEmptySupport
import Isomerization.GroundFragmentTranslationOccupiedSupport
import Isomerization.CoulombGroundState

open Filter Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- For every sufficiently separated actual configuration with shapes in
the compact family, a closest pair yields a contacting negative
translation line with a common inverse-eighth curvature bound. -/
theorem uniform_ground_fragmentTranslation_unit_supports_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ R γ : ℝ, 1 ≤ R ∧ 0 < γ ∧
      ∀ r ≥ R, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ {a b : ι}, a ≠ b → dist (c a) (c b) = r → (∃ i, ν i = a) → (∃ j, ν j = b) →
      ∃ (v : FragmentDisplacements ι) (g : ℝ → ℝ), ‖v‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧
        g 0 = groundEnergy m Y ∧ iteratedDeriv 2 g 0 ≤ -(γ / r ^ 8) ∧
        ∀ᶠ t : ℝ in 𝓝 0, ∃ Z : Configuration m, groundEnergy m Z ≤ g t ∧
          ∀ i, Z.val i = Y.val i + fragmentBlockDisplacement (t • v) (ν i) := by
  obtain ⟨Lmin, R₁, δ, γ₁, _hLmin, hR₁, hδ, hγ₁, hSmall⟩ :=
    uniform_ground_fragmentTranslation_negative_unit_support_of_small_occupation m ν hn hK hne
  obtain ⟨L, R₂, γ₂, _hL, hLminL, hLR₂, _hR₂, hγ₂, hLarge⟩ :=
    uniform_ground_fragmentTranslation_negative_unit_support_of_large_occupation m ν hn hK hne Lmin hδ
  let γ := min γ₁ γ₂
  have hγ : 0 < γ := lt_min hγ₁ hγ₂
  refine ⟨max R₁ R₂, γ, hR₁.trans (le_max_left _ _), hγ, ?_⟩
  intro r hr Q hQ Y c hShape hSep a b hab hClosest ha hb
  have hr₁ : R₁ ≤ r := (le_max_left _ _).trans hr
  have hr₂ : R₂ ≤ r := (le_max_right _ _).trans hr
  have hrone : 1 ≤ r := hR₁.trans hr₁
  have hr₀ : 0 < r := zero_lt_one.trans_le hrone
  obtain ⟨u, hu⟩ := exists_closedFragment_groundMinimizer_of_coreCompact m Y m.electrons
    (coreMinimizingSeqPhysicalCompact_of_le_charge m Y le_rfl)
  by_cases hOcc : closedMassOn (labelledOccupiedRegion L c a b) u ≤ δ
  · obtain ⟨v, hv, hC, hContact, hCurvature, hUpper⟩ :=
      hSmall L hLminL r hr₁ (hLR₂.trans_le hr₂) Q hQ Y c hShape hSep hab hClosest ha hb u hu hOcc
    have hBound : γ / r ^ (8 : ℕ) ≤ γ₁ / r ^ (3 : ℕ) :=
      (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (div_le_div_of_nonneg_left hγ₁.le (by positivity) (pow_le_pow_right₀ hrone (by decide)))
    exact ⟨v, _, hv, hC, hContact, hCurvature.trans (neg_le_neg hBound), hUpper⟩
  · obtain ⟨v, g, hv, hC, hContact, hCurvature, hUpper⟩ :=
      hLarge r hr₂ Q hQ Y c hShape hSep hab hClosest ha hb u hu (le_of_lt (lt_of_not_ge hOcc))
    have hBound : γ / r ^ (8 : ℕ) ≤ γ₂ / r ^ (8 : ℕ) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    exact ⟨v, g, hv, hC, hContact, hCurvature.trans (neg_le_neg hBound), hUpper⟩

end Isomerization
