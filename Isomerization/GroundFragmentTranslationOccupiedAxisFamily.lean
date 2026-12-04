import Isomerization.FragmentTranslationUniformAxisForceFamily
import Isomerization.GroundFragmentTranslationNegativeAxisSupport

open Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

/-- A uniform signed radial lower bound on the actual labelled overlaps
yields negative basis-line supports uniformly over the compact shape family. -/
theorem exists_ground_negative_axis_supports_of_labelled_radial_overlap_family
    {I : Type*} (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    {L G γ₀ : ℝ} (hL : 0 < L) (hG₀ : 0 ≤ G) (hγ₀ : 0 < γ₀)
    (Ω : I → Set (Positions m.electrons)) (T : I → Finset (Positions m.electrons))
    (hT : ∀ j, (T j).Nonempty) (N : ℕ) (hN : ∀ j, (T j).card ≤ N)
    (σ : I → Positions m.electrons → ℝ) (hσ : ∀ j x, |σ j x| ≤ 1)
    (ce : I → Positions m.electrons)
    (hSupp : ∀ j (q : Equiv.Perm (Fin m.electrons)) x,
      labelledPhysicalOverlapCutoff L (ce j) (x ∘ q) ≠ 0 → x ∈ Ω j)
    (u : I → sobolevGraphClosure m.electrons) (hG : ∀ j, ‖u j‖ ≤ G) :
    ∃ C R γ : ℝ, 0 < C ∧ 1 ≤ R ∧ 0 < γ ∧
      ∀ r ≥ R, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ (j : I) (a : ι) (e : Spatial), ‖e‖ = 1 →
      IsClosed (Ω j) → IsClosedFragmentGroundMinimizer m Y m.electrons (u j) →
      (∀ x ∈ Ω j, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8) →
      (∑ s ∈ T j, σ j s = 0) →
      let b := spinMassAmplitude (fun s x => (u j).val (s, none) x)
      let d := finiteTranslateOverlap (T j) (hT j) (fun x => labelledPhysicalOverlapCutoff L (ce j) x * b x)
      γ₀ / r ^ 4 ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) (T j) (σ j) d →
      ∃ F : (ι × Fin 3) → ℝ → ℝ,
        (∀ i, F i 0 = groundEnergy m Y ∧
          ContDiffOn ℝ 2 (F i) (fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)) ∧
          ∀ t ∈ fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i),
          ∃ Z : Configuration m,
            (∀ k, Z.val k = Y.val k + (t • fragmentTranslationCartesianAxis i) (ν k)) ∧
              groundEnergy m Z ≤ F i t) ∧
        (∑ i, iteratedDeriv 2 (F i) 0) ≤ -(γ / r ^ 8) := by
  obtain ⟨B, D, hB, hD, hAxis⟩ :=
    exists_uniform_cartesian_centered_polarized_force_of_labelled_radial_overlaps
      (ι := ι) m hL hG₀ Ω T hT N hN σ hσ ce hSupp u hG
  let β := γ₀ / 6
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨C, R, hC, hR, hSupports⟩ :=
    uniform_ground_fragmentTranslation_negative_axis_supports_of_mixed_bound m ν hn hK hne β D hβ hD
  let γ := (β / (D + 1)) * β
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  refine ⟨C, R, γ, hC, hR, hγ, ?_⟩
  intro r hr Q hQ Y c hY hSep j a e he hΩ hu hRigid hCancel b d hRadial
  have hr₀ : 0 < r := zero_lt_one.trans_le (hR.trans hr)
  have hMass : closedMass (u j) = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  obtain ⟨k, w, _, hOrth, hDefect, hSlope⟩ := hAxis j Y r hr₀ c a e he hΩ hMass hSep hRigid hCancel
    (γ₀ / r ^ 4) (by positivity) hRadial
  have hMixed : β / r ^ (4 : ℕ) ≤ |deriv (fun t : ℝ =>
      closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentTranslationCartesianAxis (a, k)) (u j) w) 0| := by
    change (γ₀ / 6) / r ^ (4 : ℕ) ≤ _
    calc
      _ = (γ₀ / r ^ (4 : ℕ)) / 6 := by ring
      _ ≤ _ := hSlope
  have hContact : closedFragmentTranslationEnergyExpectation m Y r c 0 (u j) = groundEnergy m Y := by
    rw [closedFragmentTranslationEnergyExpectation_zero,
      closedFragmentEnergyForm_eq_trialEnergy_of_mass_one
        m Y m.electrons (coulombFormShift m m.electrons) (u j) hMass]
    simpa only [fragmentGroundEnergy_neutral] using hu.2
  have hDefect' : closedFragmentTranslationEnergyExpectation m Y r c 0 w -
      closedMass w * closedFragmentTranslationEnergyExpectation m Y r c 0 (u j) ≤ D := by
    rw [hContact]
    exact hDefect
  exact hSupports r hr Q hQ Y c hY hSep (u j) w hu hOrth (a, k) 4 le_rfl hMixed hDefect'

end Isomerization
