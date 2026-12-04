import Isomerization.ClosedFragmentTranslationCoulombAffineLine
import Isomerization.PhysicalMultiplierAveraging

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- The signed physical force kernel, with every nuclear and electronic
pair included once in the reference coordinates. -/
def fragmentTranslationPhysicalCoulombForce (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y h : ι → Spatial) (x : Positions m.electrons) : ℝ :=
  ∑ i : Fin m.nuclei ⊕ Fin m.electrons, ∑ j : Fin m.nuclei ⊕ Fin m.electrons,
    moleculeCoulombPairCharge m m.electrons i j *
      fragmentTranslationCoulombPairSlope r c y h (moleculeCoulombPosition m Y i x)
        (moleculeCoulombPosition m Y j x)

private theorem measurable_fragmentTranslationMolecularPairSlope (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y h : ι → Spatial) (i j : Fin m.nuclei ⊕ Fin m.electrons) :
    Measurable (fun x : Positions m.electrons => fragmentTranslationCoulombPairSlope r c y h
      (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x)) := by
  have hP (k : Fin m.nuclei ⊕ Fin m.electrons) :
      Measurable (moleculeCoulombPosition m Y k) := by
    cases k
    · exact measurable_const
    · exact measurable_pi_apply _
  have hOff : Continuous (fragmentTranslationOffset r c h) :=
    continuous_finset_sum _ fun a _ => ((ballPartition_smooth _ (c a) false).continuous).smul continuous_const
  have hMap := (contDiff_fragmentTranslationMap r c y).continuous.measurable
  have hVel := (hOff.measurable.comp (hP i)).sub (hOff.measurable.comp (hP j))
  have hSep := (hMap.comp (hP i)).sub (hMap.comp (hP j))
  have hInn : Measurable (fun x => ⟪fragmentTranslationPairVelocity r c h
      (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x),
      fragmentTranslationPairSeparation r c y (moleculeCoulombPosition m Y i x)
        (moleculeCoulombPosition m Y j x)⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ) (E := Spatial)).measurable.comp (hVel.prodMk hSep)
  have hPow := (hSep.norm.pow_const 3).inv
  simp only [fragmentTranslationCoulombPairSlope, radialCoulombForce, zpow_neg]
  exact hInn.neg.mul hPow

theorem measurable_fragmentTranslationPhysicalCoulombForce (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y h : ι → Spatial) :
    Measurable (fragmentTranslationPhysicalCoulombForce m Y r c y h) :=
  Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_fragmentTranslationMolecularPairSlope m Y r c y h i j)

/-- The physical Coulomb force pairs integrably with the exact spin density
of any closed form-domain state and gives its signed Coulomb slope. -/
theorem exists_closedFragmentTranslationCoulombSlope_as_force_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
      let K := fragmentTranslationPhysicalCoulombForce m Y r c y h
      let ρ := spinMassDensity (fun s x => u.val (s, none) x)
      Integrable (fun x => K x * ρ x) ∧
        closedFragmentTranslationCoulombSlope m Y r c y h u = ∫ x, K x * ρ x := by
  obtain ⟨C, hC, hBounds⟩ := exists_fragmentTranslationInvDistance_affineLine_kernel_bounds (A := ι)
  refine ⟨C, hC, fun r hr c y h hy m Y u => ?_⟩
  intro K ρ
  let J := Fin m.nuclei ⊕ Fin m.electrons
  let P (i : J) := moleculeCoulombPosition m Y i
  let Q := moleculeCoulombPairCharge m m.electrons
  let B := 4 * (C / r * ∑ a, ‖h a‖)
  let S (i j : J) (x : Positions m.electrons) :=
    fragmentTranslationCoulombPairSlope r c y h (P i x) (P j x)
  let W (s : Spins m.electrons) (x : Positions m.electrons) := ‖u.val (s, none) x‖ ^ 2
  have hPair (s : Spins m.electrons) (i j : J) : Integrable (fun x => S i j x * W s x) := by
    refine ((closedCoulomb_pair_integrable m Y u s i j).const_mul B).mono'
      ((measurable_fragmentTranslationMolecularPairSlope m Y r c y h i j).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (u.val (s, none))).norm.pow 2)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ W s x from sq_nonneg _), ← mul_assoc]
    have hBound : ‖S i j x‖ ≤ B * invDistance (P i x) (P j x) :=
      (hBounds r hr c y h hy (P i x) (P j x)).2.2.1
    exact mul_le_mul_of_nonneg_right hBound (sq_nonneg _)
  have hTerm (s : Spins m.electrons) (i j : J) :
      Integrable (fun x => Q i j * (S i j x * W s x)) := (hPair s i j).const_mul _
  have hSum (s : Spins m.electrons) :
      (fun x => ∑ i : J, ∑ j : J, Q i j * (S i j x * W s x)) = fun x => K x * W s x := by
    funext x
    simp only [K, fragmentTranslationPhysicalCoulombForce, Finset.sum_mul, mul_assoc, P, Q, S]
    rfl
  have hSpin (s : Spins m.electrons) : Integrable (fun x => K x * W s x) := by
    rw [← hSum s]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hTerm s i j
  have hI (s : Spins m.electrons) :
      (∑ i : J, ∑ j : J, Q i j * ∫ x, S i j x * W s x) = ∫ x, K x * W s x := by
    rw [← hSum s, integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hTerm s i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hTerm s i j)]
    exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
  refine ⟨?_, ?_⟩
  · simp only [ρ, spinMassDensity, Finset.mul_sum]
    exact integrable_finset_sum _ fun s _ => hSpin s
  · simp only [ρ, spinMassDensity, Finset.mul_sum]
    change closedFragmentTranslationCoulombSlope m Y r c y h u = ∫ x, ∑ s : Spins m.electrons, K x * W s x
    rw [integral_finset_sum _ (fun s _ => hSpin s)]
    exact Finset.sum_congr rfl fun s _ => hI s

end Isomerization
