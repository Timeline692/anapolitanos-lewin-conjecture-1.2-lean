import Isomerization.FragmentTranslationEnergyHessianTail
import Isomerization.CoulombGroundState
import Isomerization.DissociationUpper

open Set Metric
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Uniformly for compact fragment shapes, the actual ground state gives a
contacting upper support for all small rigid translations. Its restrictions
to displacement lines are C² and its Cartesian second-derivative trace is
exponentially small at the reference geometry. -/
theorem exists_uniform_groundEnergy_fragmentTranslation_upperSupport_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ C a R B : ℝ, 0 < C ∧ 0 < a ∧ 1 ≤ R ∧ 0 ≤ B ∧ ∀ r ≥ R, ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j =
        translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∃ u : sobolevGraphClosure m.electrons, IsClosedFragmentGroundMinimizer m Y m.electrons u ∧
        let J := fun y : ι → Spatial => closedFragmentTranslationEnergyExpectation m Y r c y u
        J 0 = groundEnergy m Y ∧
        (∀ y : ι → Spatial, (∑ j, ‖y j‖) < r / (2 * C) → ∀ Z : Configuration m,
          (∀ j, Z.val j = Y.val j + y (ν j)) → groundEnergy m Z ≤ J y) ∧
        (∀ y h : ι → Spatial, ContDiffOn ℝ 2 (fun t : ℝ => J (y + t • h))
          (fragmentTranslationAffineLineDomain r C y h)) ∧
        |∑ k : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ =>
          J (fragmentBlockDisplacement (t • EuclideanSpace.basisFun (ι × Fin 3) ℝ k))) 0| ≤
          B * Real.exp (-a * r) := by
  obtain ⟨C₁, hC₁, hSupport⟩ := exists_closedFragmentTranslationEnergyExpectation_groundSupport (ι := ι)
  obtain ⟨C₂, hC₂, hSmooth⟩ :=
    exists_contDiffOn_closedFragmentTranslationEnergyExpectation_affineLine (ι := ι) m
  obtain ⟨a, R₁, B, ha, hR₁, hB, hTrace⟩ :=
    uniform_ground_closedFragmentTranslationEnergyExpectation_trace_le_exp_on_compact m ν hn hK hne
  obtain ⟨D, _hD, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let C := max C₁ C₂
  let R := max R₁ (8 * D)
  have hR : 1 ≤ R := hR₁.trans (le_max_left _ _)
  refine ⟨C, a, R, B, hC₁.trans_le (le_max_left _ _), ha, hR, hB, ?_⟩
  intro r hr Q hQ Y c hY hSep
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  have hNuclei (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ r / 8 := by
    have h := mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hRadius Q hQ) hY j)
    exact h.trans ((le_div_iff₀ (by norm_num)).mpr (by
      have hDr := (le_max_right R₁ (8 * D)).trans hr
      linarith only [hDr]))
  obtain ⟨u, hu⟩ := exists_closedFragment_groundMinimizer_of_coreCompact m Y m.electrons
    (coreMinimizingSeqPhysicalCompact_of_le_charge m Y le_rfl)
  have hGround : u ∈ closedFragmentGroundSpace m Y m.electrons := by
    have hMass : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
    apply (mem_closedFragmentGroundSpace_iff_form_eq m Y u).mpr
    rw [hMass, mul_one, closedFragmentEnergyForm_eq_trialEnergy_of_mass_one
      m Y m.electrons (coulombFormShift m m.electrons) u hMass]
    exact hu.2
  refine ⟨u, hu, ?_⟩
  intro J
  have hZ : (∑ j, ‖(0 : ι → Spatial) j‖) ≤ r / (2 * C₁) := by
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨_, _, hContact⟩ := hSupport r hr₀ c 0 hZ m Y u hu.1
  refine ⟨hContact rfl hGround, ?_, ?_, ?_⟩
  · intro y hy Z hRigid
    have hy₁ : (∑ j, ‖y j‖) ≤ r / (2 * C₁) :=
      hy.le.trans (div_le_div_of_nonneg_left hr₀.le (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (by norm_num)))
    obtain ⟨hF, hTrial, _⟩ := hSupport r hr₀ c y hy₁ m Y u hu.1
    have hConfig : fragmentTranslationImageConfiguration r c y Y hF.injective = Z := by
      apply Subtype.ext
      funext j
      exact (fragmentTranslationImageConfiguration_eq_add_fragment m Y ν r hr₀ c y hSep hNuclei
        hF.injective j).trans (hRigid j).symm
    rwa [hConfig] at hTrial
  · intro y h
    apply (hSmooth r hr₀ c y h Y u).mono
    intro t ht
    exact ht.trans_le (div_le_div_of_nonneg_left hr₀.le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (by norm_num)))
  · exact hTrace r ((le_max_left R₁ (8 * D)).trans hr) Q hQ Y c hY hSep u hu

end Isomerization
