import Isomerization.FragmentTranslationBothEmptyCoulomb
import Isomerization.PhysicalNearestFragmentOccupation

open Filter Metric Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- The inverse-cube mixed curvature estimate holds uniformly for actual
ground states with small inner occupation at the closest two fragments.
Any inner radius past the uniform tail threshold may be used. -/
theorem uniform_ground_fragmentTranslation_coulomb_polarization_le_of_small_occupation
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ L₀ R δ : ℝ, 1 ≤ L₀ ∧ 1 ≤ R ∧ 0 < δ ∧
      ∀ L ≥ L₀, ∀ r ≥ R, 2 * L < r → ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ {a b : ι}, a ≠ b → dist (c a) (c b) = r → (∃ i, ν i = a) → (∃ j, ν j = b) →
      ∀ (u : sobolevGraphClosure m.electrons), IsClosedFragmentGroundMinimizer m Y m.electrons u →
      closedMassOn (labelledOccupiedRegion L c a b) u ≤ δ →
      let e := r⁻¹ • (c a - c b)
      let p := Pi.single a e
      let q := Pi.single b e
      let E (h : ι → Spatial) (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (t • h) u
      iteratedDeriv 2 (E (p + q)) 0 - iteratedDeriv 2 (E (p - q)) 0 ≤ -(1 / (16 * r ^ 3)) := by
  obtain ⟨κ, R₀, M, hκ, _hR₀, hM, hTail⟩ :=
    uniform_ground_exponential_exterior_tail_on_compact m ν hn le_rfl hK hne
  obtain ⟨D, _hD, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let B := fragmentTranslationMixedRadialElectronicBound m
  have hB : 0 ≤ B := by dsimp [B, fragmentTranslationMixedRadialElectronicBound]; positivity
  let δ := 1 / (128 * (B + 1))
  have hδ : 0 < δ := by positivity
  have hLimit : Tendsto (fun L : ℝ => Real.exp ((-2 * κ) * L) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (Real.tendsto_exp_atBot.comp
      ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (by linarith only [hκ] : -2 * κ < 0))).mul_const M
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (hLimit.eventually (eventually_lt_nhds hδ))
  let R := max 1 (max R₀ (8 * D))
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨max L₁ 1, R, δ, le_max_right _ _, hR, hδ, ?_⟩
  intro L hL r hr hLr Q hQ Y c hShape hSep a b hab hClosest ha hb u hu hOcc
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  have hCore (i : Fin m.nuclei) : dist (Y.val i) (c (ν i)) ≤ r / 8 := by
    have hnuc := mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hRadius Q hQ) hShape i)
    have hDr := ((le_max_right R₀ (8 * D)).trans (le_max_right 1 _)).trans hr
    linarith only [hnuc, hDr]
  let ε := Real.exp ((-2 * κ) * L) * M
  have hε : 0 ≤ ε := mul_nonneg (Real.exp_nonneg _) hM
  have hεδ : ε ≤ δ := (hL₁ L ((le_max_left L₁ 1).trans hL)).le
  have hTailL := hTail Q hQ Y c hShape (fun j k hjk =>
    (((le_max_left R₀ (8 * D)).trans (le_max_right 1 _)).trans hr).trans (hSep j k hjk)) u hu (L / 2)
  rw [show -4 * κ * (L / 2) = (-2 * κ) * L by ring] at hTailL
  have huMass : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hEmpty := one_sub_le_closedMassOn_nearestPhysicalFragment_both_empty_of_jetTail
    c hLr (fun j k hjk => hSep j k hjk) a b u huMass hε hOcc hTailL
  have hSmall : B * (δ + ε) ≤ 1 / 64 := by
    calc
      _ ≤ B * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add_left hεδ δ) hB
      _ ≤ (B + 1) * (δ + δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by dsimp [δ]; field_simp [show B + 1 ≠ 0 by positivity]; ring
  exact closedFragmentTranslationCoulombExpectation_radial_polarization_le_of_both_empty
    m Y ν hr₀ c hSep hCore hab hClosest ha hb u huMass hSmall hEmpty

end Isomerization
