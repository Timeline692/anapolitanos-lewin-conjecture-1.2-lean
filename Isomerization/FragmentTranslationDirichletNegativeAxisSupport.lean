import Isomerization.FragmentTranslationAxisRayleighAbsoluteSupport
import Isomerization.FragmentTranslationDirichletSectorSupport
import Isomerization.FragmentTranslationRayleighDefect

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- The normalization of an orthogonal two-state trial preserves any common
closed Dirichlet form domain, with physical mass exactly one. -/
theorem fragmentTranslationAxisRayleighTrial_mem_and_mass_one {n : ℕ} {Ω : Set (Positions n)}
    {u v : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain Ω) (hv : v ∈ closedDirichletFormDomain Ω)
    (hMass : closedMass u = 1) (hOrth : (closedMassPair n u v).re = 0) (mix t : ℝ) :
    fragmentTranslationAxisRayleighTrial u v mix t ∈ closedDirichletFormDomain Ω ∧
      closedMass (fragmentTranslationAxisRayleighTrial u v mix t) = 1 := by
  let N := 1 + (mix * t) ^ 2 * closedMass v
  let w := u + ((mix * t : ℝ) : ℂ) • v
  have hDomain : w ∈ closedDirichletFormDomain Ω :=
    (closedDirichletFormDomain Ω).add_mem hu ((closedDirichletFormDomain Ω).smul_mem _ hv)
  have hMassV : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hMassW : closedMass w = N := by
    dsimp only [w, N]
    rw [closedMass_add_smul_real_of_massOrthogonal u v hOrth, hMass]
  have hN : 0 < N := by dsimp only [N]; positivity
  change (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • w ∈ closedDirichletFormDomain Ω ∧
    closedMass ((((Real.sqrt N)⁻¹ : ℝ) : ℂ) • w) = 1
  refine ⟨(closedDirichletFormDomain Ω).smul_mem _ hDomain, ?_⟩
  rw [closedMass_smul_real, hMassW, inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']

set_option maxHeartbeats 2600000 in
/-- A normalized two-state reference curve in one Cartesian direction is
a contacting, twice continuously differentiable upper support for the
rigidly moved Dirichlet occupation sector. -/
theorem exists_closedDirichletOccupation_axisRayleigh_support (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ s ≤ r / 8, ∀ (c : ι → Spatial) (Y : Configuration m) (ν : Fin m.nuclei → ι),
      (∀ i j, i ≠ j → r ≤ dist (c i) (c j)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8) → ∀ q : ElectronAllocation ι m.electrons,
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector s c q),
      ∀ v ∈ closedDirichletFormDomain (clusterOccupationSector s c q),
      closedMass u = 1 → (closedMassPair m.electrons u v).re = 0 →
      closedFragmentEnergyForm m Y m.electrons u = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) →
      ∀ (i : ι × Fin 3) (mix : ℝ),
      let F := closedFragmentTranslationAxisRayleigh m Y r c u v i mix
      let h := fragmentTranslationCartesianAxis i
      let U := fragmentTranslationAffineLineDomain r C 0 h
      F 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ∧
        ContDiffOn ℝ 2 F U ∧ ∀ t ∈ U, ∃ Z : Configuration m,
          (∀ j, Z.val j = Y.val j + (t • h) (ν j)) ∧
          closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + t • h) q) ≤ F t := by
  obtain ⟨C₁, hC₁, hTransport⟩ := exists_fragmentTranslation_closedDirichletOccupation_trialEnergies (ι := ι)
  obtain ⟨C₂, hC₂, hSmooth⟩ :=
    exists_contDiffOn_closedFragmentTranslationEnergyExpectation_normalized_rayleigh (ι := ι) m
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _),
    fun r hr s hs c Y ν hSep hCore q u hu v hv hm hOrth hMin i mix => ?_⟩
  let F := closedFragmentTranslationAxisRayleigh m Y r c u v i mix
  let h := fragmentTranslationCartesianAxis i
  let U := fragmentTranslationAffineLineDomain r C 0 h
  have hSub (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : U ⊆ fragmentTranslationAffineLineDomain r D 0 h :=
    fun _ ht => ht.trans_le (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hContact : F 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) := by
    have hTrialZero : fragmentTranslationAxisRayleighTrial u v mix 0 = u := by
      simp [fragmentTranslationAxisRayleighTrial]
    dsimp only [F, closedFragmentTranslationAxisRayleigh]
    rw [zero_smul, hTrialZero, closedFragmentTranslationEnergyExpectation_zero, hMin]
  have hAmp : ContDiffOn ℝ 2 (fun t : ℝ => mix * t) (fragmentTranslationAffineLineDomain r C₂ 0 h) :=
    contDiffOn_const.mul contDiffOn_id
  have hF : ContDiffOn ℝ 2 F U := by
    have hSmooth' := hSmooth r hr c 0 h Y u v hm hOrth (fun t : ℝ => mix * t) hAmp
    simpa only [F, h, closedFragmentTranslationAxisRayleigh, fragmentTranslationAxisRayleighTrial, zero_add] using
      hSmooth'.mono (hSub C₂ hC₂ (le_max_right _ _))
  refine ⟨hContact, hF, fun t ht => ?_⟩
  have ht₁ := hSub C₁ hC₁ (le_max_left _ _) ht
  change (∑ a, ‖((0 : ι → Spatial) + t • h) a‖) < r / (2 * C₁) at ht₁
  have hSmall : (∑ a, ‖(t • h) a‖) ≤ r / (2 * C₁) := by simpa only [zero_add] using ht₁.le
  obtain ⟨Z, hZ, _, hUpper⟩ := hTransport r hr s hs c (t • h) hSmall hSep m Y ν hCore q
  obtain ⟨hTrial, hMass⟩ := fragmentTranslationAxisRayleighTrial_mem_and_mass_one hu hv hm hOrth mix t
  exact ⟨Z, hZ, hUpper _ hTrial hMass⟩

set_option maxHeartbeats 2500000 in
/-- When the frozen trace vanishes, a nonzero mixed slope on a single
Cartesian axis gives uniformly negative summed curvature for actual
fixed-occupation upper supports. The auxiliary correction stays in the
same reference Dirichlet domain. -/
theorem exists_closedDirichletOccupation_negativeAxisRayleigh_supports (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 1, ∀ s ≤ r / 8, ∀ (c : ι → Spatial) (Y : Configuration m) (ν : Fin m.nuclei → ι),
      (∀ i j, i ≠ j → r ≤ dist (c i) (c j)) →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8) → ∀ q : ElectronAllocation ι m.electrons,
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector s c q),
      ∀ v ∈ closedDirichletFormDomain (clusterOccupationSector s c q),
      closedMass u = 1 → (closedMassPair m.electrons u v).re = 0 →
      closedFragmentEnergyForm m Y m.electrons u = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) →
      ∀ (selected : ι × Fin 3), ∀ β > 0, ∀ D ≥ 0,
      β / r ^ 4 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentTranslationCartesianAxis selected) u v) 0| →
      closedFragmentTranslationEnergyExpectation m Y r c 0 v -
        closedMass v * closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ≤ D →
      (∑ i : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c
        (t • fragmentTranslationCartesianAxis i) u) 0) = 0 →
      ∃ w : sobolevGraphClosure m.electrons, (w = v ∨ w = -v) ∧
        w ∈ closedDirichletFormDomain (clusterOccupationSector s c q) ∧
      let F (i : ι × Fin 3) := closedFragmentTranslationAxisRayleigh m Y r c u w i
        (fragmentTranslationAxisRayleighMix selected i β D r 4)
      (∀ i : ι × Fin 3,
        (∀ t : ℝ,
          fragmentTranslationAxisRayleighTrial u w (fragmentTranslationAxisRayleighMix selected i β D r 4) t ∈
            closedDirichletFormDomain (clusterOccupationSector s c q) ∧
          closedMass (fragmentTranslationAxisRayleighTrial u w (fragmentTranslationAxisRayleighMix selected i β D r 4) t) = 1) ∧
        F i 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ∧
        ContDiffOn ℝ 2 (F i) (fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)) ∧
        ∀ t ∈ fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i),
          ∃ Z : Configuration m,
            (∀ j, Z.val j = Y.val j + (t • fragmentTranslationCartesianAxis i) (ν j)) ∧
            closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + t • fragmentTranslationCartesianAxis i) q) ≤ F i t) ∧
      (∑ i, iteratedDeriv 2 (F i) 0) ≤ -((β / (D + 1)) * β / r ^ 8) := by
  obtain ⟨C, hC, hSupport⟩ := exists_closedDirichletOccupation_axisRayleigh_support (ι := ι) m
  refine ⟨C, hC, fun r hr s hs c Y ν hSep hCore q u hu v hv hm hOrth hMin selected β hβ D hD hSlope hDefect hTrace => ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨w, hSign, hOrth', hMass, hJ, hSlope'⟩ :=
    exists_oriented_closedFragmentTranslationAxisRayleigh_auxiliary m Y r hr₀ c u v hOrth selected
  have hw : w ∈ closedDirichletFormDomain (clusterOccupationSector s c q) := by
    rcases hSign with hw | hw
    · rwa [hw]
    · rw [hw]
      exact (closedDirichletFormDomain _).neg_mem hv
  have hDefect' : closedFragmentTranslationEnergyExpectation m Y r c 0 w -
      closedMass w * closedFragmentTranslationEnergyExpectation m Y r c 0 u ≤ D := by
    rw [hJ, hMass, closedFragmentTranslationEnergyExpectation_zero m Y r c u, hMin]
    exact hDefect
  have hTrace' : (∑ i : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ =>
      closedFragmentTranslationEnergyExpectation m Y r c (t • fragmentTranslationCartesianAxis i) u) 0) ≤
      (β / (D + 1)) * β / r ^ (2 * (4 : ℕ)) := by
    rw [hTrace]
    positivity
  refine ⟨w, hSign, hw, ?_, ?_⟩
  · intro i
    exact ⟨fun t => fragmentTranslationAxisRayleighTrial_mem_and_mass_one hu hw hm hOrth' _ t,
      hSupport r hr₀ s hs c Y ν hSep hCore q u hu w hw hm hOrth' hMin i _⟩
  · exact sum_iteratedDeriv_two_closedFragmentTranslationAxisRayleigh_le_neg m Y hr c u w hm hOrth'
      selected (le_refl 4) hβ hD (hSlope.trans_eq hSlope'.symm) hDefect' hTrace'

end Isomerization
