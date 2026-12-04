import Isomerization.FragmentTranslationKineticPolarizationLocality
import Isomerization.FragmentTranslationPhysicalCoulombForce
import Isomerization.FragmentTranslationEnergyPolarization

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

omit [Fintype ι] in
private theorem spinMassDensity_real_multiplier_polar {u v : sobolevGraphClosure n}
    (g : Positions n → ℝ)
    (hMass : ∀ s : Spins n, (v.val (s, none) : Positions n → ℂ) =ᵐ[volume]
      fun x => g x • u.val (s, none) x) :
    (fun x => spinMassDensity (fun s z => (u + v).val (s, none) z) x -
       spinMassDensity (fun s z => (u - v).val (s, none) z) x) =ᵐ[volume]
      fun x => 4 * g x * spinMassDensity (fun s z => u.val (s, none) z) x := by
  have ha (s : Spins n) : ∀ᵐ x : Positions n ∂volume,
      (u + v).val (s, none) x = u.val (s, none) x + v.val (s, none) x :=
    Lp.coeFn_add (u.val (s, none)) (v.val (s, none))
  have hs (s : Spins n) : ∀ᵐ x : Positions n ∂volume,
      (u - v).val (s, none) x = u.val (s, none) x - v.val (s, none) x :=
    Lp.coeFn_sub (u.val (s, none)) (v.val (s, none))
  filter_upwards [ae_all_iff.mpr hMass, ae_all_iff.mpr ha, ae_all_iff.mpr hs] with x hm hA hS
  simp only [spinMassDensity, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [hA s, hS s, hm s]
  let z := u.val (s, none) x
  have hp : z + g x • z = (1 + g x) • z := by rw [add_smul, one_smul]
  have hq : z - g x • z = (1 - g x) • z := by rw [sub_smul, one_smul]
  change ‖z + g x • z‖ ^ 2 - ‖z - g x • z‖ ^ 2 = _
  rw [hp, hq]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- For a real multiplier with rigid support, the actual closed mixed
energy derivative is just the signed Coulomb force paired with its weighted
spin density. This formula includes all nuclear terms. -/
theorem exists_hasDerivAt_closedFragmentTranslationEnergyPolarization_of_rigid_multiplier
    (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial)
      (Y : Configuration m) (Ω : Set (Positions m.electrons))
      (u v : sobolevGraphClosure m.electrons) (g : Positions m.electrons → ℝ),
      IsClosed Ω → v ∈ closedDirichletFormDomain Ω →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      (∀ x ∈ Ω, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8) →
      (∀ s : Spins m.electrons, (v.val (s, none) : Positions m.electrons → ℂ) =ᵐ[volume]
        fun x => g x • u.val (s, none) x) →
      ∀ t ∈ fragmentTranslationAffineLineDomain r C y h,
        let K := fragmentTranslationPhysicalCoulombForce m Y r c (y + t • h) h
        let ρ := spinMassDensity (fun s x => u.val (s, none) x)
        Integrable (fun x => g x * K x * ρ x) ∧
          HasDerivAt (fun q : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (y + q • h) u v)
            (∫ x, g x * K x * ρ x) t := by
  obtain ⟨C₁, hC₁, hV⟩ := exists_closedFragmentTranslationCoulomb_affineLine_integral_derivatives (A := ι)
  obtain ⟨C₂, hC₂, hInt⟩ := exists_closedFragmentTranslationCoulombSlope_as_force_integral (ι := ι)
  obtain ⟨C₃, hC₃, hK⟩ :=
    exists_hasDerivAt_closedFragmentTranslationKinetic_polar_difference_of_rigid_support
      (ι := ι) (n := m.electrons)
  let C := max C₁ (max C₂ C₃)
  refine ⟨C, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro r hr c y h Y Ω u v g hΩ hv hSep hRigid hMass t ht K ρ
  have hSmall {C' : ℝ} (hC' : 0 < C') (hLe : C' ≤ C) :
      t ∈ fragmentTranslationAffineLineDomain r C' y h :=
    ht.trans_le (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith))
  have ht₁ := hSmall hC₁ (le_max_left _ _)
  have ht₂ := hSmall hC₂ ((le_max_left _ _).trans (le_max_right _ _))
  have ht₃ := hSmall hC₃ ((le_max_right _ _).trans (le_max_right _ _))
  let ρP := spinMassDensity (fun s x => (u + v).val (s, none) x)
  let ρM := spinMassDensity (fun s x => (u - v).val (s, none) x)
  obtain ⟨hPint, hP⟩ := hInt r hr c (y + t • h) h ht₂.le m Y (u + v)
  obtain ⟨hMint, hM⟩ := hInt r hr c (y + t • h) h ht₂.le m Y (u - v)
  have hDiff : (fun x => (K x * ρP x - K x * ρM x) / 4) =ᵐ[volume]
      fun x => g x * K x * ρ x := by
    filter_upwards [spinMassDensity_real_multiplier_polar g hMass] with x hx
    change ρP x - ρM x = 4 * g x * ρ x at hx
    calc
      _ = K x * (ρP x - ρM x) / 4 := by ring
      _ = _ := by rw [hx]; ring
  have hI : Integrable (fun x => g x * K x * ρ x) := ((hPint.sub hMint).div_const 4).congr hDiff
  have hExact :
      (closedFragmentTranslationCoulombSlope m Y r c (y + t • h) h (u + v) -
       closedFragmentTranslationCoulombSlope m Y r c (y + t • h) h (u - v)) / 4 =
        ∫ x, g x * K x * ρ x := by
    rw [hP, hM, ← integral_sub hPint hMint, ← integral_div]
    exact integral_congr_ae hDiff
  have hD := ((hK r hr c y h Ω u v hΩ hv hSep hRigid t ht₃).add
    (((hV r hr c y h m Y (u + v)) t ht₁).1.sub ((hV r hr c y h m Y (u - v)) t ht₁).1)).div_const 4
  rw [zero_add, hExact] at hD
  refine ⟨hI, hD.congr_of_eventuallyEq ?_⟩
  apply Eventually.of_forall
  intro q
  simp only [closedFragmentTranslationEnergyPolarization, closedFragmentTranslationEnergyExpectation,
    Pi.add_apply, Pi.sub_apply]
  ring

end Isomerization
