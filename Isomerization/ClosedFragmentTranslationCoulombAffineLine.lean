import Isomerization.FragmentTranslationCoulombAffineLine

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

/-- The small-displacement times on an actual fragment translation line. -/
def fragmentTranslationAffineLineDomain (r C : ℝ) (y h : A → Spatial) : Set ℝ :=
  {t | (∑ a, ‖(y + t • h) a‖) < r / (2 * C)}

theorem isOpen_fragmentTranslationAffineLineDomain (r C : ℝ) (y h : A → Spatial) :
    IsOpen (fragmentTranslationAffineLineDomain r C y h) := by
  have hSum : Continuous (fun t : ℝ => ∑ a, ‖(y + t • h) a‖) := by
    apply continuous_finset_sum
    intro a _
    exact (continuous_const.add (continuous_id.smul continuous_const)).norm
  exact isOpen_lt hSum continuous_const

/-- First derivative of the pair kernel at a given displacement, in one
fragment translation direction. -/
def fragmentTranslationCoulombPairSlope (r : ℝ) (c q h : A → Spatial) (z w : Spatial) : ℝ :=
  radialCoulombForce (fragmentTranslationPairVelocity r c h z w)
    (fragmentTranslationPairSeparation r c q z w)

/-- Second derivative of the pair kernel at a given displacement, in one
fragment translation direction. -/
def fragmentTranslationCoulombPairCurvature (r : ℝ) (c q h : A → Spatial) (z w : Spatial) : ℝ :=
  radialCoulombForceFirst (fragmentTranslationPairVelocity r c h z w)
    (fragmentTranslationPairSeparation r c q z w)

private theorem measurable_moleculeCoulombPosition_affine (m : Molecule) (Y : Configuration m)
    {n : ℕ} (i : Fin m.nuclei ⊕ Fin n) : Measurable (moleculeCoulombPosition m Y i) := by
  cases i
  · exact measurable_const
  · exact measurable_pi_apply _

set_option maxHeartbeats 2500000 in
/-- Both derivatives of each physical Coulomb pair commute with the
electronic integral along every locally small affine displacement line. -/
theorem exists_closedCoulomb_pair_affineLine_integral_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : A → Spatial),
      ∀ (m : Molecule) (Y : Configuration m) {n : ℕ} (u : sobolevGraphClosure n)
        (s : Spins n) (i j : Fin m.nuclei ⊕ Fin n),
      let p := moleculeCoulombPosition m Y i
      let q := moleculeCoulombPosition m Y j
      let W (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
      let F (t : ℝ) (x : Positions n) :=
        fragmentTranslationInvDistance r c (y + t • h) (p x) (q x) * W x
      let F₁ (t : ℝ) (x : Positions n) :=
        fragmentTranslationCoulombPairSlope r c (y + t • h) h (p x) (q x) * W x
      let F₂ (t : ℝ) (x : Positions n) :=
        fragmentTranslationCoulombPairCurvature r c (y + t • h) h (p x) (q x) * W x
      ∀ t ∈ fragmentTranslationAffineLineDomain r C y h,
        Integrable (F t) ∧ Integrable (F₂ t) ∧
          HasDerivAt (fun t => ∫ x, F t x) (∫ x, F₁ t x) t ∧
          HasDerivAt (fun t => ∫ x, F₁ t x) (∫ x, F₂ t x) t := by
  obtain ⟨C, hC, hBounds⟩ := exists_fragmentTranslationInvDistance_affineLine_kernel_bounds (A := A)
  refine ⟨C, hC, fun r hr c y h m Y n u s i j => ?_⟩
  dsimp only
  let U := fragmentTranslationAffineLineDomain r C y h
  have hU : IsOpen U := isOpen_fragmentTranslationAffineLineDomain r C y h
  let p := moleculeCoulombPosition m Y i
  let q := moleculeCoulombPosition m Y j
  let W (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  let F (t : ℝ) (x : Positions n) := fragmentTranslationInvDistance r c (y + t • h) (p x) (q x)
  let v (x : Positions n) := fragmentTranslationPairVelocity r c h (p x) (q x)
  let X (t : ℝ) (x : Positions n) := fragmentTranslationPairSeparation r c (y + t • h) (p x) (q x)
  let F₁ (t : ℝ) (x : Positions n) := radialCoulombForce (v x) (X t x)
  let F₂ (t : ℝ) (x : Positions n) := radialCoulombForceFirst (v x) (X t x)
  let G (x : Positions n) := invDistance (p x) (q x) * W x
  let L := C / r * ∑ a, ‖h a‖
  have hp : Measurable p := measurable_moleculeCoulombPosition_affine m Y i
  have hq : Measurable q := measurable_moleculeCoulombPosition_affine m Y j
  have hW : AEStronglyMeasurable W := ((Lp.aestronglyMeasurable (u.val (s, none))).norm.pow 2)
  have hG : Integrable G := closedCoulomb_pair_integrable m Y u s i j
  have hVel : Measurable v := by
    have hOff : Continuous (fragmentTranslationOffset r c h) :=
      continuous_finset_sum _ fun a _ => ((ballPartition_smooth _ (c a) false).continuous).smul continuous_const
    exact (hOff.measurable.comp hp).sub (hOff.measurable.comp hq)
  have hMeas (t : ℝ) : Measurable (F t) ∧ Measurable (F₁ t) ∧ Measurable (F₂ t) := by
    have hMap := (contDiff_fragmentTranslationMap r c (y + t • h)).continuous.measurable
    have hX : Measurable (X t) := (hMap.comp hp).sub (hMap.comp hq)
    have hI : Measurable (fun x => ⟪v x, X t x⟫_ℝ) := continuous_inner.measurable.comp (hVel.prodMk hX)
    have hPow (k : ℕ) : Measurable (fun x => ‖X t x‖ ^ (-(k : ℤ))) := by
      simp only [zpow_neg, zpow_natCast]
      exact (hX.norm.pow_const k).inv
    exact ⟨((hMap.comp hp).dist (hMap.comp hq)).inv, hI.neg.mul (hPow 3),
      ((measurable_const.mul (hI.pow_const 2)).mul (hPow 5)).sub ((hVel.norm.pow_const 2).mul (hPow 3))⟩
  have hB (t : ℝ) (ht : t ∈ U) (x : Positions n) :
      (p x = q x ∨ X t x ≠ 0) ∧
      ‖F t x‖ ≤ 2 * invDistance (p x) (q x) ∧
      ‖F₁ t x‖ ≤ (4 * L) * invDistance (p x) (q x) ∧
      ‖F₂ t x‖ ≤ (32 * L ^ 2) * invDistance (p x) (q x) :=
    hBounds r hr c (y + t • h) h (show (∑ a, ‖(y + t • h) a‖) < r / (2 * C) from ht).le (p x) (q x)
  have hMul {K : Positions n → ℝ} {D : ℝ}
      (hK : ∀ x, ‖K x‖ ≤ D * invDistance (p x) (q x)) (x : Positions n) :
      ‖K x * W x‖ ≤ D * G x := by
    change ‖K x * W x‖ ≤ D * (invDistance (p x) (q x) * W x)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖u.val (s, none) x‖), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg _)
  have hInt {K : Positions n → ℝ} {D : ℝ} (hK : Measurable K)
      (hK' : ∀ x, ‖K x‖ ≤ D * invDistance (p x) (q x)) : Integrable (fun x => K x * W x) :=
    (hG.const_mul D).mono' (hK.aestronglyMeasurable.mul hW) (Eventually.of_forall (hMul hK'))
  have hDiff (t : ℝ) (ht : t ∈ U) (x : Positions n) :=
    hasDerivAt_fragmentTranslationInvDistance_affineLine r c y h (p x) (q x) t (hB t ht x).1
  intro t ht
  have h₀ := hInt (hMeas t).1 (fun x => (hB t ht x).2.1)
  have h₁ := hInt (hMeas t).2.1 (fun x => (hB t ht x).2.2.1)
  have h₂ := hInt (hMeas t).2.2 (fun x => (hB t ht x).2.2.2)
  refine ⟨h₀, h₂, ?_, ?_⟩
  · exact hasDerivAt_integral_on_open hU ht
      (fun t _ => (hMeas t).1.aestronglyMeasurable.mul hW) h₀
      ((hMeas t).2.1.aestronglyMeasurable.mul hW) (hG.const_mul (4 * L))
      (fun x v hv => hMul (fun x => (hB v hv x).2.2.1) x)
      (fun x v hv => (hDiff v hv x).1.mul_const (W x))
  · exact hasDerivAt_integral_on_open hU ht
      (fun t _ => (hMeas t).2.1.aestronglyMeasurable.mul hW) h₁
      ((hMeas t).2.2.aestronglyMeasurable.mul hW) (hG.const_mul (32 * L ^ 2))
      (fun x v hv => hMul (fun x => (hB v hv x).2.2.2) x)
      (fun x v hv => (hDiff v hv x).2.mul_const (W x))

/-- Signed and spin-summed physical Coulomb slope of a fixed closed state. -/
def closedFragmentTranslationCoulombSlope (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c q h : A → Spatial) (u : sobolevGraphClosure m.electrons) : ℝ :=
  ∑ s : Spins m.electrons, ∑ i : Fin m.nuclei ⊕ Fin m.electrons, ∑ j : Fin m.nuclei ⊕ Fin m.electrons,
    moleculeCoulombPairCharge m m.electrons i j * (∫ x,
      fragmentTranslationCoulombPairSlope r c q h (moleculeCoulombPosition m Y i x)
        (moleculeCoulombPosition m Y j x) * ‖u.val (s, none) x‖ ^ 2)

/-- Signed and spin-summed physical Coulomb curvature of a fixed closed state. -/
def closedFragmentTranslationCoulombCurvature (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c q h : A → Spatial) (u : sobolevGraphClosure m.electrons) : ℝ :=
  ∑ s : Spins m.electrons, ∑ i : Fin m.nuclei ⊕ Fin m.electrons, ∑ j : Fin m.nuclei ⊕ Fin m.electrons,
    moleculeCoulombPairCharge m m.electrons i j * (∫ x,
      fragmentTranslationCoulombPairCurvature r c q h (moleculeCoulombPosition m Y i x)
        (moleculeCoulombPosition m Y j x) * ‖u.val (s, none) x‖ ^ 2)

set_option maxHeartbeats 2500000 in
/-- The actual closed-state Coulomb expectation is twice differentiable on
every small affine displacement line. The derivatives include the exact
signed nuclear, electronic and mixed contributions. -/
theorem exists_closedFragmentTranslationCoulomb_affineLine_integral_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : A → Spatial),
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
      let E (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (y + t • h) u
      let E₁ (t : ℝ) := closedFragmentTranslationCoulombSlope m Y r c (y + t • h) h u
      let E₂ (t : ℝ) := closedFragmentTranslationCoulombCurvature m Y r c (y + t • h) h u
      ∀ t ∈ fragmentTranslationAffineLineDomain r C y h,
        HasDerivAt E (E₁ t) t ∧ HasDerivAt E₁ (E₂ t) t ∧ iteratedDeriv 2 E t = E₂ t := by
  obtain ⟨C, hC, hPair⟩ := exists_closedCoulomb_pair_affineLine_integral_derivatives (A := A)
  refine ⟨C, hC, fun r hr c y h m Y u => ?_⟩
  dsimp only
  let P := moleculeCoulombPosition m Y (n := m.electrons)
  let Q := moleculeCoulombPairCharge m m.electrons
  let U := fragmentTranslationAffineLineDomain r C y h
  have hU : IsOpen U := isOpen_fragmentTranslationAffineLineDomain r C y h
  let E (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (y + t • h) u
  let E₁ (t : ℝ) := closedFragmentTranslationCoulombSlope m Y r c (y + t • h) h u
  let E₂ (t : ℝ) := closedFragmentTranslationCoulombCurvature m Y r c (y + t • h) h u
  let F (t : ℝ) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) (x : Positions m.electrons) :=
    fragmentTranslationInvDistance r c (y + t • h) (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2
  let S (t : ℝ) := ∑ s, ∑ i, ∑ j, Q i j * ∫ x, F t s i j x
  have hEq (t : ℝ) (ht : t ∈ U) : E t = S t := by
    unfold E S closedFragmentTranslationCoulombExpectation
    refine Finset.sum_congr rfl fun s _ => ?_
    have hInt (i j : Fin m.nuclei ⊕ Fin m.electrons) : Integrable (fun x => Q i j * F t s i j x) :=
      (hPair r hr c y h m Y u s i j t ht).1.const_mul (Q i j)
    simp only [fragmentTranslationCoulombPotential_eq_labelled_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hInt i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => hInt i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hFirst (t : ℝ) (ht : t ∈ U) : HasDerivAt E (E₁ t) t := by
    have hS : HasDerivAt S (E₁ t) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun s _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
            ((hPair r hr c y h m Y u s i j t ht).2.2.1).const_mul (Q i j)
    have hNear : ∀ᶠ v in 𝓝 t, v ∈ U := hU.mem_nhds ht
    exact hS.congr_of_eventuallyEq (hNear.mono hEq)
  intro t ht
  have hSecond : HasDerivAt E₁ (E₂ t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun s _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((hPair r hr c y h m Y u s i j t ht).2.2.2).const_mul (Q i j)
  refine ⟨hFirst t ht, hSecond, ?_⟩
  have hNear : ∀ᶠ v in 𝓝 t, v ∈ U := hU.mem_nhds ht
  have hDeriv : deriv E =ᶠ[𝓝 t] E₁ := hNear.mono fun v hv => (hFirst v hv).deriv
  change iteratedDeriv 2 E t = E₂ t
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hDeriv.deriv_eq, hSecond.deriv]

end Isomerization
