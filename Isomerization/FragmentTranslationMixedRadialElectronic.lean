import Isomerization.FragmentTranslationMixedRadialKernel

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

/-- The signed mixed Coulomb kernel of the physical molecular pair list. -/
def fragmentTranslationMixedRadialPhysicalKernel (m : Molecule) (Y : Configuration m)
    (r : ℝ) (a b e : Spatial) (x : Positions m.electrons) : ℝ :=
  ∑ i : Fin m.nuclei ⊕ Fin m.electrons, ∑ j : Fin m.nuclei ⊕ Fin m.electrons,
    moleculeCoulombPairCharge m m.electrons i j *
      fragmentTranslationMixedRadialPair r a b e
        (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x)

/-- The pure nuclear part is independent of the electron positions. -/
def fragmentTranslationMixedRadialNuclearKernel (m : Molecule) (Y : Configuration m)
    (r : ℝ) (a b e : Spatial) : ℝ :=
  ∑ i : Fin m.nuclei, ∑ j : Fin m.nuclei,
    moleculeCoulombPairCharge m m.electrons (.inl i) (.inl j) *
      fragmentTranslationMixedRadialPair r a b e (Y.val i) (Y.val j)

/-- The remaining pairs consist of the electron–nucleus interactions and
the distinct electron–electron interactions. -/
def fragmentTranslationMixedRadialElectronicKernel (m : Molecule) (Y : Configuration m)
    (r : ℝ) (a b e : Spatial) (x : Positions m.electrons) : ℝ :=
  (∑ i : Fin m.electrons, ∑ j : Fin m.nuclei,
    moleculeCoulombPairCharge m m.electrons (.inr i) (.inl j) *
      fragmentTranslationMixedRadialPair r a b e (x i) (Y.val j)) +
  ∑ i : Fin m.electrons, ∑ j : Fin m.electrons,
    moleculeCoulombPairCharge m m.electrons (.inr i) (.inr j) *
      fragmentTranslationMixedRadialPair r a b e (x i) (x j)

theorem fragmentTranslationMixedRadialPhysicalKernel_eq_nuclear_add_electronic
    (m : Molecule) (Y : Configuration m) (r : ℝ) (a b e : Spatial) (x : Positions m.electrons) :
    fragmentTranslationMixedRadialPhysicalKernel m Y r a b e x =
      fragmentTranslationMixedRadialNuclearKernel m Y r a b e +
        fragmentTranslationMixedRadialElectronicKernel m Y r a b e x := by
  simp only [fragmentTranslationMixedRadialPhysicalKernel, fragmentTranslationMixedRadialNuclearKernel,
    fragmentTranslationMixedRadialElectronicKernel, Fintype.sum_sum_type, moleculeCoulombPosition,
    Sum.elim_inl, Sum.elim_inr]
  simp only [← Finset.sum_add_distrib, moleculeCoulombPairCharge, zero_mul, Finset.sum_const_zero,
    add_zero]

theorem measurable_fragmentTranslationMixedRadialElectronicKernel (m : Molecule)
    (Y : Configuration m) (r : ℝ) (a b e : Spatial) :
    Measurable (fragmentTranslationMixedRadialElectronicKernel m Y r a b e) := by
  unfold fragmentTranslationMixedRadialElectronicKernel
  refine (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_).add
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  · exact measurable_const.mul
      (measurable_fragmentTranslationMixedRadialPair_comp r a b e (measurable_pi_apply i) measurable_const)
  · exact measurable_const.mul
      (measurable_fragmentTranslationMixedRadialPair_comp r a b e (measurable_pi_apply i) (measurable_pi_apply j))

/-- The two electronic blocks each have total absolute charge weight at
most the square of the neutral molecule's electron count. -/
def fragmentTranslationMixedRadialElectronicBound (m : Molecule) : ℝ :=
  64 * (m.electrons : ℝ) ^ 2

theorem abs_fragmentTranslationMixedRadialElectronicKernel_le (m : Molecule)
    (Y : Configuration m) {r : ℝ} (hr : 0 < r) {a b : Spatial} (hSep : r ≤ dist a b)
    (e : Spatial) (he : ‖e‖ = 1) (x : Positions m.electrons) :
    |fragmentTranslationMixedRadialElectronicKernel m Y r a b e x| ≤
      fragmentTranslationMixedRadialElectronicBound m / r ^ 3 := by
  let M : ℝ := 32 / r ^ 3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let p (i : Fin m.electrons) (j : Fin m.nuclei) :=
    moleculeCoulombPairCharge m m.electrons (.inr i) (.inl j) *
      fragmentTranslationMixedRadialPair r a b e (x i) (Y.val j)
  let q (i j : Fin m.electrons) :=
    moleculeCoulombPairCharge m m.electrons (.inr i) (.inr j) *
      fragmentTranslationMixedRadialPair r a b e (x i) (x j)
  have hp (i : Fin m.electrons) (j : Fin m.nuclei) : |p i j| ≤ (m.charge j : ℝ) * M := by
    have hk := abs_fragmentTranslationMixedRadialPair_le hr hSep e (x i) (Y.val j) he
    have hZ : (0 : ℝ) ≤ (m.charge j : ℝ) := Nat.cast_nonneg _
    simpa only [p, moleculeCoulombPairCharge, abs_mul, abs_neg, abs_of_nonneg hZ]
      using mul_le_mul_of_nonneg_left hk hZ
  have hq (i j : Fin m.electrons) : |q i j| ≤ M := by
    have hk := abs_fragmentTranslationMixedRadialPair_le hr hSep e (x i) (x j) he
    dsimp [q, moleculeCoulombPairCharge]
    split_ifs with hij
    · simpa only [one_mul] using hk
    · simpa only [zero_mul, abs_zero] using hM
  have hPN : |∑ i, ∑ j, p i j| ≤ (m.electrons : ℝ) ^ 2 * M := by
    calc
      _ ≤ ∑ i : Fin m.electrons, ∑ j : Fin m.nuclei, (m.charge j : ℝ) * M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hp i j)
      _ = _ := by
        simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (∑ j : Fin m.nuclei, (m.charge j : ℝ)) = m.electrons by
          simp [Molecule.electrons]]
        ring
  have hEE : |∑ i, ∑ j, q i j| ≤ (m.electrons : ℝ) ^ 2 * M := by
    calc
      _ ≤ ∑ _ : Fin m.electrons, ∑ _ : Fin m.electrons, M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hq i j)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  change |(∑ i, ∑ j, p i j) + ∑ i, ∑ j, q i j| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add hPN hEE).trans_eq ?_)
  dsimp [fragmentTranslationMixedRadialElectronicBound, M]
  ring

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι]

private theorem fragmentTranslationMixedRadialPair_eq_zero_of_electron_unassigned {r : ℝ}
    (hr : 0 < r) (c : ι → Spatial) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    {a b : ι} (hab : a ≠ b) (e z w : Spatial)
    (hza : nearestPhysicalFragmentLabel c z ≠ a) (hzb : nearestPhysicalFragmentLabel c z ≠ b) :
    fragmentTranslationMixedRadialPair r (c a) (c b) e z w = 0 := by
  have hA := fragmentTranslationCutoff_eq_zero_of_ne_nearest hr c hSep a z hza
  have hB := fragmentTranslationCutoff_eq_zero_of_ne_nearest hr c hSep b z hzb
  by_cases hwa : nearestPhysicalFragmentLabel c w = a
  · have hwb : nearestPhysicalFragmentLabel c w ≠ b := hwa.trans_ne hab
    have hBw := fragmentTranslationCutoff_eq_zero_of_ne_nearest hr c hSep b w hwb
    simp only [fragmentTranslationMixedRadialPair, fragmentTranslationRelativeCutoff, hB, hBw,
      sub_self, mul_zero, zero_mul]
  · have hAw := fragmentTranslationCutoff_eq_zero_of_ne_nearest hr c hSep a w hwa
    simp only [fragmentTranslationMixedRadialPair, fragmentTranslationRelativeCutoff, hA, hAw,
      sub_self, zero_mul]

/-- When both selected nearest-centre fragments have no electrons, the
electronic contribution to their mixed radial curvature vanishes pointwise. -/
theorem fragmentTranslationMixedRadialElectronicKernel_eq_zero_of_both_empty
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) {a b : ι} (hab : a ≠ b) (e : Spatial)
    (x : Positions m.electrons)
    (hx : x ∈ spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
      spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b) :
    fragmentTranslationMixedRadialElectronicKernel m Y r (c a) (c b) e x = 0 := by
  have hA := hx.1
  have hB := hx.2
  simp only [spatialLabelEmptyRegion, mem_iInter, mem_setOf_eq] at hA hB
  have hZero (i : Fin m.electrons) (w : Spatial) :
      fragmentTranslationMixedRadialPair r (c a) (c b) e (x i) w = 0 :=
    fragmentTranslationMixedRadialPair_eq_zero_of_electron_unassigned hr c hSep hab e
      (x i) w (hA i) (hB i)
  simp only [fragmentTranslationMixedRadialElectronicKernel, hZero, mul_zero, Finset.sum_const_zero,
    add_zero]

/-- The normalized physical mixed curvature is at most its nuclear entry
plus the uniform electronic bound times the probability of its exceptional event. -/
theorem fragmentTranslationMixedRadialPhysicalKernel_integral_le_of_both_empty
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) {a b : ι} (hab : a ≠ b)
    (e : Spatial) (he : ‖e‖ = 1) (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1)
    {δ : ℝ}
    (hEmpty : 1 - δ ≤ closedMassOn
      (spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
        spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b) u) :
    let K := fragmentTranslationMixedRadialPhysicalKernel m Y r (c a) (c b) e
    let ρ := spinMassDensity (fun s x => u.val (s, none) x)
    Integrable (fun x => K x * ρ x) ∧
      (∫ x, K x * ρ x) ≤ fragmentTranslationMixedRadialNuclearKernel m Y r (c a) (c b) e +
        (fragmentTranslationMixedRadialElectronicBound m / r ^ 3) * δ := by
  intro K ρ
  let A := spatialLabelEmptyRegion (n := m.electrons) (nearestPhysicalFragmentLabel c) a ∩
    spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b
  let E := fragmentTranslationMixedRadialElectronicKernel m Y r (c a) (c b) e
  let N := fragmentTranslationMixedRadialNuclearKernel m Y r (c a) (c b) e
  let B := fragmentTranslationMixedRadialElectronicBound m / r ^ 3
  have hA : MeasurableSet A :=
    (spatialLabelEmptyRegion_measurableSet _ a (measurableSet_nearestPhysicalFragmentLabel_fiber c a)).inter
      (spatialLabelEmptyRegion_measurableSet _ b (measurableSet_nearestPhysicalFragmentLabel_fiber c b))
  have hB : 0 ≤ B := by dsimp [B, fragmentTranslationMixedRadialElectronicBound]; positivity
  have hρ : Integrable ρ :=
    integrable_finset_sum Finset.univ fun s _ => spinorL2_integrable_norm_sq (u.val (s, none))
  have hρ₀ (x : Positions m.electrons) : 0 ≤ ρ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρMass : (∫ x, ρ x) = 1 := by
    change (∫ x, ∑ s : Spins m.electrons, ‖u.val (s, none) x‖ ^ 2) = 1
    rw [integral_finset_sum _ (fun s _ => spinorL2_integrable_norm_sq (u.val (s, none))),
      ← closedMass_eq_integral, hu]
  have hρA : (∫ x in A, ρ x) = closedMassOn A u := by
    rw [closedMassOn_eq_integral_spinMassAmplitude_sq]
    exact integral_congr_ae (Eventually.of_forall fun x => (Real.sq_sqrt (hρ₀ x)).symm)
  have hρAc : (∫ x in Aᶜ, ρ x) ≤ δ := by
    have hSplit := (integral_add_compl hA hρ).trans hρMass
    rw [hρA] at hSplit
    linarith only [hSplit, hEmpty]
  have hMeas : Measurable E :=
    measurable_fragmentTranslationMixedRadialElectronicKernel m Y r (c a) (c b) e
  have hAbs (x : Positions m.electrons) : |E x| ≤ B :=
    abs_fragmentTranslationMixedRadialElectronicKernel_le m Y hr (hSep a b hab) e he x
  have hE : Integrable (fun x => E x * ρ x) := by
    refine (hρ.const_mul B).mono' (hMeas.aestronglyMeasurable.mul hρ.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hρ₀ x)]
      exact mul_le_mul_of_nonneg_right (hAbs x) (hρ₀ x)
  have hEA : (∫ x in A, E x * ρ x) = 0 := by
    calc
      _ = ∫ _ in A, (0 : ℝ) := integral_congr_ae ((ae_restrict_mem hA).mono fun x hx => by
        have hZero := fragmentTranslationMixedRadialElectronicKernel_eq_zero_of_both_empty
          m Y hr c hSep hab e x hx
        change E x = 0 at hZero
        rw [hZero, zero_mul])
      _ = _ := by simp
  have hEAc : (∫ x in Aᶜ, E x * ρ x) ≤ B * ∫ x in Aᶜ, ρ x := by
    rw [← integral_const_mul]
    exact integral_mono_ae hE.integrableOn (hρ.const_mul B).integrableOn
      (Eventually.of_forall fun x => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hAbs x)) (hρ₀ x))
  have hEInt : (∫ x, E x * ρ x) ≤ B * δ := by
    rw [← integral_add_compl hA hE, hEA, zero_add]
    exact hEAc.trans (mul_le_mul_of_nonneg_left hρAc hB)
  have hFull : (fun x => K x * ρ x) = fun x => N * ρ x + E x * ρ x := by
    funext x
    rw [← add_mul]
    exact congrArg (fun t : ℝ => t * ρ x)
      (fragmentTranslationMixedRadialPhysicalKernel_eq_nuclear_add_electronic m Y r (c a) (c b) e x)
  rw [hFull]
  refine ⟨(hρ.const_mul N).add hE, ?_⟩
  rw [integral_add (hρ.const_mul N) hE, integral_const_mul, hρMass, mul_one]
  exact add_le_add_left hEInt N

end Isomerization
