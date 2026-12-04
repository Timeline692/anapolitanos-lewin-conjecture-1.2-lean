import Isomerization.ClosedFragmentTranslationCoulombDifferentiation

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

/-- Each physical pair appears exactly once in the total signed potential. -/
def moleculeCoulombPairCharge (m : Molecule) (n : ℕ) :
    (Fin m.nuclei ⊕ Fin n) → (Fin m.nuclei ⊕ Fin n) → ℝ
  | .inl i, .inl j => if i < j then (m.charge i : ℝ) * (m.charge j : ℝ) else 0
  | .inr i, .inr j => if i < j then 1 else 0
  | .inr _, .inl j => -(m.charge j : ℝ)
  | .inl _, .inr _ => 0

theorem fragmentTranslationCoulombPotential_eq_labelled_sum (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y : A → Spatial) (x : Positions m.electrons) :
    fragmentTranslationCoulombPotential m Y r c y x =
      ∑ i : Fin m.nuclei ⊕ Fin m.electrons, ∑ j : Fin m.nuclei ⊕ Fin m.electrons,
        moleculeCoulombPairCharge m m.electrons i j *
          fragmentTranslationInvDistance r c y (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x) := by
  simp only [fragmentTranslationCoulombPotential, Fintype.sum_sum_type, moleculeCoulombPairCharge,
    moleculeCoulombPosition, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, one_mul, Finset.sum_const_zero,
    Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem measurable_moleculeCoulombPosition (m : Molecule) (Y : Configuration m) {n : ℕ}
    (i : Fin m.nuclei ⊕ Fin n) : Measurable (moleculeCoulombPosition m Y i) := by
  cases i
  · exact measurable_const
  · exact measurable_pi_apply _

private theorem integrable_closedCoulomb_translatedPair (m : Molecule) (Y : Configuration m) {n : ℕ}
    (u : sobolevGraphClosure n) (s : Spins n) (i j : Fin m.nuclei ⊕ Fin n)
    (r : ℝ) (c y : A → Spatial)
    (hAnti : ∀ z w, dist z w ≤ 2 * dist (fragmentTranslationMap r c y z) (fragmentTranslationMap r c y w)) :
    Integrable (fun x => fragmentTranslationInvDistance r c y (moleculeCoulombPosition m Y i x)
      (moleculeCoulombPosition m Y j x) * ‖u.val (s, none) x‖ ^ 2) := by
  have hT := (contDiff_fragmentTranslationMap r c y).continuous.measurable
  have hK : Measurable (fun x => fragmentTranslationInvDistance r c y (moleculeCoulombPosition m Y i x)
      (moleculeCoulombPosition m Y j x)) :=
    ((hT.comp (measurable_moleculeCoulombPosition m Y i)).dist
      (hT.comp (measurable_moleculeCoulombPosition m Y j))).inv
  apply ((closedCoulomb_pair_integrable m Y u s i j).const_mul 2).mono'
    (hK.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (u.val (s, none))).norm.pow 2))
  filter_upwards with x
  let z := moleculeCoulombPosition m Y i x
  let w := moleculeCoulombPosition m Y j x
  have h₀ : 0 ≤ fragmentTranslationInvDistance r c y z w := inv_nonneg.mpr dist_nonneg
  change ‖fragmentTranslationInvDistance r c y z w * ‖u.val (s, none) x‖ ^ 2‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg h₀, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fragmentTranslationInvDistance_le_reference r c y hAnti z w) (sq_nonneg _)

/-- The transported Coulomb expectation of a fixed closed state, including
the nuclear repulsion term. -/
def closedFragmentTranslationCoulombExpectation (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y : A → Spatial) (u : sobolevGraphClosure m.electrons) : ℝ :=
  ∑ s : Spins m.electrons, ∫ x,
    fragmentTranslationCoulombPotential m Y r c y x * ‖u.val (s, none) x‖ ^ 2

/-- The signed sum of the differentiated physical pairs gives the actual
first and second derivatives of the closed-state Coulomb expectation. -/
theorem exists_closedFragmentTranslationCoulomb_integral_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
      let P := moleculeCoulombPosition m Y (n := m.electrons)
      let q := moleculeCoulombPairCharge m m.electrons
      let E (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (fun a => t • y a) u
      let E₁ (t : ℝ) := ∑ s : Spins m.electrons, ∑ i, ∑ j, q i j *
        (∫ x, fragmentTranslationPairFirst r c y t (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2)
      let E₂ (t : ℝ) := ∑ s : Spins m.electrons, ∑ i, ∑ j, q i j *
        (∫ x, fragmentTranslationPairSecond r c y t (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2)
      ∀ t ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt E (E₁ t) t ∧ HasDerivAt E₁ (E₂ t) t ∧ iteratedDeriv 2 E t = E₂ t := by
  obtain ⟨C₁, hC₁, hPair⟩ := exists_closedCoulomb_pair_integral_derivatives (A := A)
  obtain ⟨C₂, hC₂, hInv⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := A)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y hy m Y u => ?_⟩
  dsimp only
  let P := moleculeCoulombPosition m Y (n := m.electrons)
  let q := moleculeCoulombPairCharge m m.electrons
  let U := Ioo (-1 : ℝ) 1
  let E (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (fun a => t • y a) u
  let T (t : ℝ) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :=
    ∫ x, fragmentTranslationInvDistance r c (fun a => t • y a) (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2
  let T₁ (t : ℝ) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :=
    ∫ x, fragmentTranslationPairFirst r c y t (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2
  let T₂ (t : ℝ) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :=
    ∫ x, fragmentTranslationPairSecond r c y t (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2
  let S (t : ℝ) := ∑ s, ∑ i, ∑ j, q i j * T t s i j
  let S₁ (t : ℝ) := ∑ s, ∑ i, ∑ j, q i j * T₁ t s i j
  let S₂ (t : ℝ) := ∑ s, ∑ i, ∑ j, q i j * T₂ t s i j
  have hSmall (D : ℝ) (hD : 0 < D) (hle : D ≤ C) : (∑ a, ‖y a‖) ≤ r / (2 * D) :=
    hy.trans (div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hAnti (t : ℝ) (ht : t ∈ U) (z w : Spatial) :
      dist z w ≤ 2 * dist (fragmentTranslationMap r c (fun a => t • y a) z)
        (fragmentTranslationMap r c (fun a => t • y a) w) := by
    have htNorm : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact ⟨ht.1.le, ht.2.le⟩
    have hTy : (∑ a, ‖t • y a‖) ≤ r / (2 * C₂) := by
      simp only [norm_smul, ← Finset.mul_sum]
      exact (mul_le_of_le_one_left (Finset.sum_nonneg fun a _ => norm_nonneg (y a)) htNorm).trans
        (hSmall C₂ hC₂ (le_max_right _ _))
    obtain ⟨H, hH, _, _, _, hL, _⟩ := hInv r hr c _ hTy
    rw [← hH]
    simpa only [H.symm_apply_apply, NNReal.coe_ofNat] using hL.dist_le_mul (H z) (H w)
  have hEq (t : ℝ) (ht : t ∈ U) : E t = S t := by
    unfold E S closedFragmentTranslationCoulombExpectation
    refine Finset.sum_congr rfl fun s _ => ?_
    have hInt (i j : Fin m.nuclei ⊕ Fin m.electrons) :
      Integrable (fun x => q i j * (fragmentTranslationInvDistance r c (fun a => t • y a)
        (P i x) (P j x) * ‖u.val (s, none) x‖ ^ 2)) :=
      (integrable_closedCoulomb_translatedPair m Y u s i j r c _ (hAnti t ht)).const_mul _
    simp only [fragmentTranslationCoulombPotential_eq_labelled_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hInt i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => hInt i j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hT₁ (t : ℝ) (ht : t ∈ U) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :
      HasDerivAt (fun a => T a s i j) (T₁ t s i j) t :=
    (hPair r hr c y (hSmall C₁ hC₁ (le_max_left _ _)) m Y u s i j t ht).1
  have hT₂ (t : ℝ) (ht : t ∈ U) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :
      HasDerivAt (fun a => T₁ a s i j) (T₂ t s i j) t :=
    (hPair r hr c y (hSmall C₁ hC₁ (le_max_left _ _)) m Y u s i j t ht).2.1
  have hFirst (t : ℝ) (ht : t ∈ U) : HasDerivAt E (S₁ t) t := by
    have hS : HasDerivAt S (S₁ t) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun s _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hT₁ t ht s i j).const_mul (q i j)
    have hNear : ∀ᶠ v in 𝓝 t, v ∈ U := isOpen_Ioo.mem_nhds ht
    exact hS.congr_of_eventuallyEq (hNear.mono hEq)
  intro t ht
  have hSecond : HasDerivAt S₁ (S₂ t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun s _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hT₂ t ht s i j).const_mul (q i j)
  refine ⟨hFirst t ht, hSecond, ?_⟩
  have hNear : ∀ᶠ v in 𝓝 t, v ∈ U := isOpen_Ioo.mem_nhds ht
  have hDeriv : deriv E =ᶠ[𝓝 t] S₁ := hNear.mono fun v hv => (hFirst v hv).deriv
  change iteratedDeriv 2 E t = S₂ t
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hDeriv.deriv_eq]
  exact hSecond.deriv

private theorem fragmentTranslationPairSecond_at_zero (r : ℝ) (c y : A → Spatial) (z w : Spatial) :
    fragmentTranslationPairSecond r c y 0 z w =
      radialCoulombForceFirst (fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w) (z - w) := by
  change radialCoulombForceFirst (fragmentTranslationOffset r c y z - fragmentTranslationOffset r c y w)
    (fragmentTranslationMap r c (fun a => (0 : ℝ) • y a) z -
      fragmentTranslationMap r c (fun a => (0 : ℝ) • y a) w) = _
  simp only [fragmentTranslationMap, zero_smul, smul_zero, Finset.sum_const_zero, add_zero]

private theorem iteratedDeriv_two_fragmentTranslationInvDistance_at_zero
    (r : ℝ) (c y : A → Spatial) (z w : Spatial) :
    iteratedDeriv 2 (fun t : ℝ => fragmentTranslationInvDistance r c (fun a => t • y a) z w) 0 =
      fragmentTranslationPairSecond r c y 0 z w := by
  by_cases he : z = w
  · simp [he, fragmentTranslationInvDistance, invDistance, fragmentTranslationPairSecond_at_zero,
      radialCoulombForceFirst, iteratedDeriv_succ, deriv_const]
  · have hSep : fragmentTranslationMap r c (fun a => (0 : ℝ) • y a) z ≠
        fragmentTranslationMap r c (fun a => (0 : ℝ) • y a) w := by
      simpa only [fragmentTranslationMap, zero_smul, smul_zero, Finset.sum_const_zero, add_zero] using he
    exact iteratedDeriv_two_fragmentTranslationInvDistance_parameter r c y z w hSep

private theorem integrable_pairSecond_origin_of_bound {n : ℕ}
    (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure n) (s : Spins n)
    (i j : Fin m.nuclei ⊕ Fin n) (r : ℝ) (c y : A → Spatial) {B : ℝ}
    (hBound : ∀ z w, z ≠ w → |fragmentTranslationPairSecond r c y 0 z w| ≤ B * invDistance z w) :
    Integrable (fun x => fragmentTranslationPairSecond r c y 0 (moleculeCoulombPosition m Y i x)
      (moleculeCoulombPosition m Y j x) * ‖u.val (s, none) x‖ ^ 2) := by
  let p := moleculeCoulombPosition m Y i
  let q := moleculeCoulombPosition m Y j
  let v (x : Positions n) := fragmentTranslationOffset r c y (p x) - fragmentTranslationOffset r c y (q x)
  let z (x : Positions n) := p x - q x
  have hOff : Continuous (fragmentTranslationOffset r c y) :=
    continuous_finset_sum _ fun a _ => ((ballPartition_smooth _ (c a) false).continuous).smul continuous_const
  have hv : Measurable v := (hOff.measurable.comp (measurable_moleculeCoulombPosition m Y i)).sub
    (hOff.measurable.comp (measurable_moleculeCoulombPosition m Y j))
  have hz : Measurable z := (measurable_moleculeCoulombPosition m Y i).sub
    (measurable_moleculeCoulombPosition m Y j)
  have hi : Measurable (fun x => ⟪v x, z x⟫_ℝ) := continuous_inner.measurable.comp (hv.prodMk hz)
  have hpow (k : ℕ) : Measurable (fun x => ‖z x‖ ^ (-(k : ℤ))) := by
    simp only [zpow_neg, zpow_natCast]
    exact (hz.norm.pow_const k).inv
  have hM : Measurable (fun x => fragmentTranslationPairSecond r c y 0 (p x) (q x)) := by
    simp_rw [fragmentTranslationPairSecond_at_zero]
    exact ((measurable_const.mul (hi.pow_const 2)).mul (hpow 5)).sub ((hv.norm.pow_const 2).mul (hpow 3))
  apply ((closedCoulomb_pair_integrable m Y u s i j).const_mul B).mono'
    (hM.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (u.val (s, none))).norm.pow 2))
  filter_upwards with x
  change ‖fragmentTranslationPairSecond r c y 0 (p x) (q x) * ‖u.val (s, none) x‖ ^ 2‖ ≤
    B * (invDistance (p x) (q x) * ‖u.val (s, none) x‖ ^ 2)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
  by_cases he : p x = q x
  · simp [he, fragmentTranslationPairSecond_at_zero, radialCoulombForceFirst, invDistance]
  · exact mul_le_mul_of_nonneg_right (hBound _ _ he) (sq_nonneg _)

omit [Fintype A] in
private theorem fragmentBlockDisplacement_smul_value (u : FragmentDisplacements A) (t : ℝ) (a : A) :
    fragmentBlockDisplacement (t • u) a = t • fragmentBlockDisplacement u a := by
  ext k
  rfl

private theorem sum_norm_fragmentBlockDisplacement_basis_smul
    (a : A) (k : Fin 3) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ b, ‖fragmentBlockDisplacement (δ • EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k)) b‖) = δ := by
  classical
  have hBlock (b : A) :
      fragmentBlockDisplacement (EuclideanSpace.basisFun (A × Fin 3) ℝ (a, k)) b =
        if b = a then EuclideanSpace.basisFun (Fin 3) ℝ k else 0 := by
    by_cases h : b = a
    · subst b
      ext j
      simp [fragmentBlockDisplacement, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
    · ext j
      simp [fragmentBlockDisplacement, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, h]
  simp_rw [fragmentBlockDisplacement_smul_value, hBlock]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one, mul_one]
  · intro b _ hb
    simp only [if_neg hb, smul_zero, norm_zero]
  · simp

/-- A Cartesian translation basis vector displaces exactly one fragment by
unit length. -/
theorem sum_norm_fragmentBlockDisplacement_basis (i : A × Fin 3) :
    (∑ a, ‖fragmentBlockDisplacement (EuclideanSpace.basisFun (A × Fin 3) ℝ i) a‖) = 1 := by
  simpa only [one_smul] using sum_norm_fragmentBlockDisplacement_basis_smul i.1 i.2 1 zero_le_one

private theorem sum_pairSecond_at_zero_scaled_block (r : ℝ) (c : A → Spatial) (δ : ℝ)
    (z w : Spatial) :
    ∑ i : A × Fin 3, fragmentTranslationPairSecond r c
      (fragmentBlockDisplacement (δ • EuclideanSpace.basisFun (A × Fin 3) ℝ i)) 0 z w = 0 := by
  by_cases hzw : z = w
  · simp [hzw, fragmentTranslationPairSecond_at_zero, radialCoulombForceFirst]
  have hOff (y : A → Spatial) (p : Spatial) :
      fragmentTranslationOffset r c (fun a => δ • y a) p = δ • fragmentTranslationOffset r c y p := by
    unfold fragmentTranslationOffset
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => smul_comm (fragmentTranslationCutoff r (c a) p) δ (y a)
  have hScale (u : FragmentDisplacements A) :
      fragmentTranslationPairSecond r c (fragmentBlockDisplacement (δ • u)) 0 z w =
        δ ^ 2 * fragmentTranslationPairSecond r c (fragmentBlockDisplacement u) 0 z w := by
    have hFun := funext (fragmentBlockDisplacement_smul_value u δ)
    simp only [fragmentTranslationPairSecond_at_zero, hFun,
      hOff, ← smul_sub, radialCoulombForceFirst, real_inner_smul_left, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hMap : fragmentTranslationMap r c (fragmentBlockDisplacement (0 : FragmentDisplacements A)) z ≠
      fragmentTranslationMap r c (fragmentBlockDisplacement (0 : FragmentDisplacements A)) w := by
    have hz (a : A) : fragmentBlockDisplacement (0 : FragmentDisplacements A) a = 0 := rfl
    simpa only [fragmentTranslationMap, hz, smul_zero, Finset.sum_const_zero, add_zero] using hzw
  have hTrace := sum_iteratedDeriv_two_fragmentTranslationInvDistance_blocks r c 0 z w hMap
  have hBlockFun (u : FragmentDisplacements A) (t : ℝ) :
      fragmentBlockDisplacement (t • u) = fun a => t • fragmentBlockDisplacement u a :=
    funext (fragmentBlockDisplacement_smul_value u t)
  simp only [zero_add, hBlockFun, iteratedDeriv_two_fragmentTranslationInvDistance_at_zero] at hTrace
  simp_rw [hScale, ← Finset.mul_sum, Fintype.sum_prod_type]
  rw [hTrace, mul_zero]

private theorem iteratedDeriv_two_comp_mul_at_zero
    {F F₁ : ℝ → ℝ} {d b : ℝ}
    (hFirst : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (F₁ t) t)
    (hSecond : HasDerivAt F₁ b 0) :
    iteratedDeriv 2 (fun t => F (d * t)) 0 = d ^ 2 * b := by
  have hScale (t : ℝ) : HasDerivAt (fun s : ℝ => d * s) d t := by
    simpa only [mul_one] using (hasDerivAt_id t).const_mul d
  have hT : Tendsto (fun t : ℝ => d * t) (𝓝 0) (𝓝 0) := by
    have h := (hScale 0).continuousAt
    change Tendsto (fun t : ℝ => d * t) (𝓝 0) (𝓝 (d * 0)) at h
    rwa [mul_zero] at h
  have hFirstScaled : deriv (fun t => F (d * t)) =ᶠ[𝓝 (0 : ℝ)] fun t => F₁ (d * t) * d :=
    (hT.eventually hFirst).mono fun t ht => (ht.comp t (hScale t)).deriv
  have hSecondScaled : HasDerivAt (fun t => F₁ (d * t) * d) ((b * d) * d) 0 := by
    have h := hSecond
    have hh : HasDerivAt F₁ b (d * (0 : ℝ)) := by simpa only [mul_zero] using h
    exact (hh.comp (0 : ℝ) (hScale 0)).mul_const d
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hFirstScaled.deriv_eq, hSecondScaled.deriv]
  ring

set_option maxHeartbeats 3300000 in
/-- The trace of the actual Coulomb expectation in all physical fragment
translation axes is zero at the original geometry, for every closed
fermionic form-domain state. The terms are the second derivatives of the
integrated expectation. -/
theorem sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_at_zero
    (m : Molecule) (Y : Configuration m) (u : sobolevGraphClosure m.electrons)
    (r : ℝ) (hr : 0 < r) (c : A → Spatial) :
    ∑ i : A × Fin 3, iteratedDeriv 2 (fun t : ℝ =>
      closedFragmentTranslationCoulombExpectation m Y r c
        (fragmentBlockDisplacement (t • EuclideanSpace.basisFun (A × Fin 3) ℝ i)) u) 0 = 0 := by
  obtain ⟨C₁, hC₁, hFull⟩ := exists_closedFragmentTranslationCoulomb_integral_derivatives (A := A)
  obtain ⟨C₂, hC₂, hBound⟩ := exists_fragmentTranslationInvDistance_parameter_second_derivative_bound (A := A)
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  let δ := r / (2 * C)
  have hδ : 0 < δ := div_pos hr (mul_pos zero_lt_two hC)
  let b := EuclideanSpace.basisFun (A × Fin 3) ℝ
  let y (i : A × Fin 3) := fragmentBlockDisplacement (δ • b i)
  let P := moleculeCoulombPosition m Y (n := m.electrons)
  let q := moleculeCoulombPairCharge m m.electrons
  let d (s : Spins m.electrons) (x : Positions m.electrons) := ‖u.val (s, none) x‖ ^ 2
  let K (a : A × Fin 3) (s : Spins m.electrons)
      (i j : Fin m.nuclei ⊕ Fin m.electrons) (x : Positions m.electrons) :=
    fragmentTranslationPairSecond r c (y a) 0 (P i x) (P j x) * d s x
  have hSmall (D : ℝ) (hD : 0 < D) (hle : D ≤ C) (a : A × Fin 3) :
      (∑ i, ‖y a i‖) ≤ r / (2 * D) := by
    obtain ⟨i, k⟩ := a
    change (∑ b, ‖fragmentBlockDisplacement (δ • EuclideanSpace.basisFun (A × Fin 3) ℝ (i, k)) b‖) ≤ _
    rw [sum_norm_fragmentBlockDisplacement_basis_smul i k δ hδ.le]
    exact div_le_div_of_nonneg_left hr.le (by positivity)
      (mul_le_mul_of_nonneg_left hle (by norm_num))
  have hInt (a : A × Fin 3) (s : Spins m.electrons) (i j : Fin m.nuclei ⊕ Fin m.electrons) :
      Integrable (K a s i j) := by
    apply integrable_pairSecond_origin_of_bound m Y u s i j r c (y a)
    intro z w hzw
    rw [← iteratedDeriv_two_fragmentTranslationInvDistance_at_zero]
    exact hBound r hr c (y a) (hSmall C₂ hC₂ (le_max_right _ _) a) 0 (by simp) z w hzw
  have hAxis (a : A × Fin 3) : iteratedDeriv 2 (fun t : ℝ =>
      closedFragmentTranslationCoulombExpectation m Y r c
        (fragmentBlockDisplacement (t • b a)) u) 0 =
        δ⁻¹ ^ 2 * (∑ s, ∑ i, ∑ j, q i j * ∫ x, K a s i j x) := by
    let E (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (fun i => t • y a i) u
    let E₁ (t : ℝ) := ∑ s : Spins m.electrons, ∑ i, ∑ j, q i j *
      (∫ x, fragmentTranslationPairFirst r c (y a) t (P i x) (P j x) * d s x)
    let E₂ := ∑ s, ∑ i, ∑ j, q i j * ∫ x, K a s i j x
    have hDeriv := hFull r hr c (y a) (hSmall C₁ hC₁ (le_max_left _ _) a) m Y u
    have hFirst : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt E (E₁ t) t := by
      have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-1 : ℝ) 1 :=
        isOpen_Ioo.mem_nhds (by norm_num)
      exact hNear.mono fun t ht => (hDeriv t ht).1
    have hSecond : HasDerivAt E₁ E₂ 0 := (hDeriv 0 (by norm_num)).2.1
    have hEq : (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c
        (fragmentBlockDisplacement (t • b a)) u) = fun t => E (δ⁻¹ * t) := by
      funext t
      unfold E
      have hY : fragmentBlockDisplacement (t • b a) = fun a' => (δ⁻¹ * t) • y a a' := by
        funext a'
        change fragmentBlockDisplacement (t • b a) a' =
          (δ⁻¹ * t) • fragmentBlockDisplacement (δ • b a) a'
        rw [fragmentBlockDisplacement_smul_value, fragmentBlockDisplacement_smul_value, smul_smul,
          mul_right_comm, inv_mul_cancel₀ hδ.ne', one_mul]
      rw [hY]
    rw [hEq]
    exact iteratedDeriv_two_comp_mul_at_zero hFirst hSecond
  have hAxisSum : (∑ a, iteratedDeriv 2 (fun t : ℝ =>
      closedFragmentTranslationCoulombExpectation m Y r c
        (fragmentBlockDisplacement (t • b a)) u) 0) =
      ∑ a, δ⁻¹ ^ 2 * (∑ s, ∑ i, ∑ j, q i j * ∫ x, K a s i j x) :=
    Finset.sum_congr rfl fun a _ => hAxis a
  change (∑ a, iteratedDeriv 2 (fun t : ℝ =>
      closedFragmentTranslationCoulombExpectation m Y r c
        (fragmentBlockDisplacement (t • b a)) u) 0) = 0
  rw [hAxisSum, ← Finset.mul_sum]
  have hComm :
      (∑ a, ∑ s, ∑ i, ∑ j, q i j * ∫ x, K a s i j x) =
        ∑ s, ∑ i, ∑ j, ∑ a, q i j * ∫ x, K a s i j x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hComm]
  suffices h : (∑ s, ∑ i, ∑ j, ∑ a, q i j * ∫ x, K a s i j x) = 0 by rw [h, mul_zero]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.mul_sum, ← integral_finset_sum _ fun a _ => hInt a s i j]
  have hZero (x : Positions m.electrons) : (∑ a, K a s i j x) = 0 := by
    dsimp only [K, y]
    rw [← Finset.sum_mul, sum_pairSecond_at_zero_scaled_block, zero_mul]
  simp only [hZero, integral_zero, mul_zero]

end Isomerization
