import Isomerization.GroundFragmentTranslationBothEmptyDirection
import Isomerization.FragmentTranslationUnitLine

open Filter Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

/-- For small occupation at the closest pair, the real nuclear energy
has a contacting upper support along a unit displacement direction, with
strictly negative curvature of order `r⁻³`. -/
theorem uniform_ground_fragmentTranslation_negative_unit_support_of_small_occupation
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ L₀ R δ γ : ℝ, 1 ≤ L₀ ∧ 1 ≤ R ∧ 0 < δ ∧ 0 < γ ∧
      ∀ L ≥ L₀, ∀ r ≥ R, 2 * L < r → ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ {a b : ι}, a ≠ b → dist (c a) (c b) = r → (∃ i, ν i = a) → (∃ j, ν j = b) →
      ∀ (u : sobolevGraphClosure m.electrons), IsClosedFragmentGroundMinimizer m Y m.electrons u →
      closedMassOn (labelledOccupiedRegion L c a b) u ≤ δ →
      ∃ v : FragmentDisplacements ι, ‖v‖ = 1 ∧
        let g (t : ℝ) := closedFragmentTranslationEnergyExpectation m Y r c (fragmentBlockDisplacement (t • v)) u
        ContDiffAt ℝ 2 g 0 ∧ g 0 = groundEnergy m Y ∧ iteratedDeriv 2 g 0 ≤ -(γ / r ^ 3) ∧
        ∀ᶠ t : ℝ in 𝓝 0, ∃ Z : Configuration m, groundEnergy m Z ≤ g t ∧
          ∀ i, Z.val i = Y.val i + fragmentBlockDisplacement (t • v) (ν i) := by
  obtain ⟨L₀, R₀, δ, γ₀, hL₀, hR₀, hδ, hγ₀, hNeg⟩ :=
    uniform_ground_fragmentTranslation_negative_line_of_small_occupation m ν hn hK hne
  obtain ⟨C, hC, hSupport⟩ := exists_closedFragmentTranslationEnergyExpectation_groundSupport (ι := ι)
  obtain ⟨D, _hD, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let R := max R₀ (8 * D)
  have hR : 1 ≤ R := hR₀.trans (le_max_left _ _)
  refine ⟨L₀, R, δ, γ₀ / 4, hL₀, hR, hδ, by positivity, ?_⟩
  intro L hL r hr hLr Q hQ Y c hShape hSep a b hab hClosest ha hb u hu hOcc
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  have hCore (i : Fin m.nuclei) : dist (Y.val i) (c (ν i)) ≤ r / 8 := by
    have hNuc := mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hRadius Q hQ) hShape i)
    have hDr := (le_max_right R₀ (8 * D)).trans hr
    linarith only [hNuc, hDr]
  obtain ⟨h, hh, hSmooth, hCurvature⟩ :=
    hNeg L hL r ((le_max_left _ _).trans hr) hLr Q hQ Y c hShape hSep hab hClosest ha hb u hu hOcc
  let E := fun z : ι → Spatial => closedFragmentTranslationEnergyExpectation m Y r c z u
  obtain ⟨v, hv, hvSmooth, hvCurvature⟩ :=
    exists_unit_fragmentDisplacement_of_line_secondDerivative_le E h hh (div_pos hγ₀ (by positivity))
      hSmooth hCurvature
  let g := fun t : ℝ => E (fragmentBlockDisplacement (t • v))
  have huMass : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have huGround : u ∈ closedFragmentGroundSpace m Y m.electrons := by
    apply (mem_closedFragmentGroundSpace_iff_form_eq m Y u).mpr
    rw [huMass, mul_one, closedFragmentEnergyForm_eq_trialEnergy_of_mass_one
      m Y m.electrons (coulombFormShift m m.electrons) u huMass]
    exact hu.2
  have hBudget : 0 < r / (2 * C) := by positivity
  have hZero : (∑ j, ‖(0 : ι → Spatial) j‖) ≤ r / (2 * C) := by
    simpa only [Pi.zero_apply, norm_zero, Finset.sum_const_zero] using hBudget.le
  obtain ⟨_, _, hContact⟩ := hSupport r hr₀ c 0 hZero m Y u hu.1
  have hvZero : fragmentBlockDisplacement (0 : FragmentDisplacements ι) = 0 := by
    funext j
    ext k
    rfl
  have hg₀ : g 0 = groundEnergy m Y := by
    simpa only [g, E, zero_smul, hvZero] using hContact rfl huGround
  have hCv : iteratedDeriv 2 g 0 ≤ -((γ₀ / 4) / r ^ 3) := by
    simpa only [show -(γ₀ / r ^ 3) / 4 = -((γ₀ / 4) / r ^ 3) by ring] using hvCurvature
  refine ⟨v, hv, hvSmooth, hg₀, hCv, ?_⟩
  let S (t : ℝ) := ∑ j, ‖fragmentBlockDisplacement (t • v) j‖
  have hS : Continuous S := continuous_finset_sum _ fun j _ =>
    ((continuous_fragmentBlockDisplacement j).comp (continuous_id.smul continuous_const)).norm
  have hS₀ : S 0 < r / (2 * C) := by
    simpa only [S, zero_smul, hvZero, Pi.zero_apply, norm_zero, Finset.sum_const_zero] using hBudget
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, S t < r / (2 * C) :=
    hS.continuousAt (isOpen_Iio.mem_nhds hS₀)
  filter_upwards [hNear] with t ht
  let z := fragmentBlockDisplacement (t • v)
  obtain ⟨hF, hUpper, _⟩ := hSupport r hr₀ c z ht.le m Y u hu.1
  refine ⟨fragmentTranslationImageConfiguration r c z Y hF.injective, hUpper, ?_⟩
  intro i
  exact fragmentTranslationImageConfiguration_eq_add_fragment m Y ν r hr₀ c z hSep hCore hF.injective i

end Isomerization
