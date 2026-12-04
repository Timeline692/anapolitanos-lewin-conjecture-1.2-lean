import Isomerization.GroundMixedOctupoleQuadrupoleFactorization
import Isomerization.GroundMixedOctupoleQuadrupoleHessian

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

/-- A continuous positively homogeneous kernel on spatial coordinates
is bounded by a constant times the corresponding norm power. -/
theorem norm_le_pow_of_continuous_positivelyHomogeneous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Spatial → E) (d : ℕ)
    (hF : Continuous F) (hHom : ∀ (c : ℝ) (x : Spatial), 0 ≤ c → F (c • x) = c ^ d • F x) :
    ∃ C ≥ 0, ∀ x, ‖F x‖ ≤ C * ‖x‖ ^ d := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : Spatial) 1).bddAbove_image hF.norm.continuousOn
  let C := max B ‖F 0‖
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_right _ _)
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    cases d with
    | zero =>
      rw [pow_zero, mul_one]
      exact le_max_right B ‖F 0‖
    | succ d =>
      have h0 := hHom 0 0 (le_refl 0)
      simp only [zero_smul, pow_succ, mul_zero] at h0
      simp [h0]
  let y := ‖x‖⁻¹ • x
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnz : ‖x‖ ≠ 0 := hpos.ne'
  have hy : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hnz]
  have hxy : ‖x‖ • y = x := by simp [y, smul_smul, hnz]
  have hyB : ‖F y‖ ≤ C := (hB ⟨y, by simpa only [Metric.mem_sphere, dist_zero_right] using hy, rfl⟩).trans
    (le_max_left _ _)
  calc
    ‖F x‖ = ‖x‖ ^ d * ‖F y‖ := by
      rw [← hxy, hHom _ _ (norm_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity), hxy]
    _ ≤ C * ‖x‖ ^ d := by rw [mul_comm C]; gcongr

private theorem continuous_bodyFrameChargePosition (m : Molecule) (ν : Fin m.nuclei → Bool)
    (b : Bool) (Z : Configuration (nuclearFragment m ν b)) {k : ℕ}
    (i : FragmentChargeIndex m ν b k) :
    Continuous (fun x : Positions k => bodyFrameChargePosition m ν b Z x i) := by
  cases i
  · exact continuous_const
  · exact continuous_apply _

private theorem norm_bodyFrameChargePosition_le (m : Molecule) (ν : Fin m.nuclei → Bool)
    (b : Bool) (Z : Configuration (nuclearFragment m ν b)) {k : ℕ}
    (x : Positions k) (i : FragmentChargeIndex m ν b k) :
    ‖bodyFrameChargePosition m ν b Z x i‖ ≤ (1 + ∑ a, ‖Z.val a‖) * (1 + ‖x‖) := by
  have hs : 0 ≤ ∑ a, ‖Z.val a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  cases i with
  | inl a =>
    change ‖Z.val a‖ ≤ _
    have hle := Finset.single_le_sum (fun j _ => norm_nonneg (Z.val j)) (Finset.mem_univ a)
    nlinarith [norm_nonneg x, mul_nonneg hs (norm_nonneg x)]
  | inr j =>
    change ‖x j‖ ≤ _
    nlinarith [norm_le_pi_norm x j, norm_nonneg x, mul_nonneg hs (norm_nonneg x)]

/-- The isolated fragment ground-state moments integrate continuous
homogeneous observables of every point charge in the fragment. -/
theorem integrable_mixedBodyFrameChargeKernel_of_ground
    {k : ℕ} {i a E : Type*} [Fintype i] [Fintype a]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : i → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → i → ℂ) (α : a → ℝ) (F : Spatial → E) (d : ℕ)
    (hF : Continuous F) (hHom : ∀ (c : ℝ) (x : Spatial), 0 ≤ c → F (c • x) = c ^ d • F x) :
    Integrable (fun x : Positions k =>
      (∑ h, α h * fragmentCoefficientDensity u (z h) x) •
        ∑ j, fragmentPointCharge m ν b j • F (bodyFrameChargePosition m ν b Z x j)) := by
  obtain ⟨C, hC, hBound⟩ := norm_le_pow_of_continuous_positivelyHomogeneous F d hF hHom
  let B := 1 + ∑ i, ‖Z.val i‖
  let q : FragmentChargeIndex m ν b k → ℝ := fragmentPointCharge m ν b
  simp_rw [Finset.smul_sum]
  apply integrable_finset_sum
  intro j _
  refine integrable_mixedFragmentCoefficientDensity_smul_of_ground
    (nuclearFragment m ν b) Z hk hNe u hu z α
    (fun x => q j • F (bodyFrameChargePosition m ν b Z x j))
    (continuous_const.smul (hF.comp (continuous_bodyFrameChargePosition m ν b Z j)))
    (C := ‖q j‖ * C * B ^ d) (by dsimp [B]; positivity) d ?_
  intro x
  rw [norm_smul]
  calc
    _ ≤ ‖q j‖ * (C * (B * (1 + ‖x‖)) ^ d) := by
      gcongr
      exact (hBound _).trans (by
        gcongr
        exact norm_bodyFrameChargePosition_le m ν b Z x j)
    _ = _ := by rw [mul_pow]; ring

private theorem continuous_coulombQuinticDipoleMomentKernel (e : Spatial) :
    Continuous (coulombQuinticDipoleMomentKernel e) := by
  unfold coulombQuinticDipoleMomentKernel
  fun_prop

private theorem coulombQuinticDipoleMomentKernel_smul (e x : Spatial) (c : ℝ) (hc : 0 ≤ c) :
    coulombQuinticDipoleMomentKernel e (c • x) = c ^ (4 : ℕ) • coulombQuinticDipoleMomentKernel e x := by
  rw [coulombQuinticDipoleMomentKernel, coulombQuinticDipoleMomentKernel, smul_add]
  simp only [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem integrable_mixedQuinticDipoleMoment_of_ground
    {k : ℕ} {i a : Type*} [Fintype i] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : i → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → i → ℂ) (α : a → ℝ) (e : Spatial) :
    Integrable (fun x : Positions k =>
      (∑ h, α h * fragmentCoefficientDensity u (z h) x) •
        ∑ j, fragmentPointCharge m ν b j •
          coulombQuinticDipoleMomentKernel e (bodyFrameChargePosition m ν b Z x j)) :=
  integrable_mixedBodyFrameChargeKernel_of_ground m ν b Z hk hNe u hu z α
    (coulombQuinticDipoleMomentKernel e) 4 (continuous_coulombQuinticDipoleMomentKernel e)
    (fun c x hc => coulombQuinticDipoleMomentKernel_smul e x c hc)

private theorem continuous_coulombOctupoleSourceTensor (e : Spatial) :
    Continuous (coulombOctupoleSourceTensor e) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h (k : Fin 3) : Continuous (fun w : Spatial => w k) := (EuclideanSpace.proj k).continuous
  simp only [coulombOctupoleSourceTensor, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    spatialOuter, Matrix.vecMulVec_apply]
  change Continuous (fun w : Spatial =>
    ((630 * ⟪e, w⟫_ℝ ^ 3 - 210 * ⟪e, w⟫_ℝ * ‖w‖ ^ 2) / 8) * (e i * e j) +
    ((-70 * ⟪e, w⟫_ℝ ^ 3 + 30 * ⟪e, w⟫_ℝ * ‖w‖ ^ 2) / 8) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) +
    ((-210 * ⟪e, w⟫_ℝ ^ 2 + 30 * ‖w‖ ^ 2) / 8) * (w i * e j + e i * w j) +
    ((60 * ⟪e, w⟫_ℝ) / 8) * (w i * w j))
  fun_prop

private theorem coulombOctupoleSourceTensor_smul (e x : Spatial) (c : ℝ) (hc : 0 ≤ c) :
    coulombOctupoleSourceTensor e (c • x) = c ^ (3 : ℕ) • coulombOctupoleSourceTensor e x := by
  ext i j
  simp only [coulombOctupoleSourceTensor, Matrix.add_apply, Matrix.smul_apply, spatialOuter,
    Matrix.vecMulVec_apply, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc, smul_eq_mul]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem integrable_mixedOctupoleSourceTensor_of_ground
    {k : ℕ} {i a : Type*} [Fintype i] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : i → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → i → ℂ) (α : a → ℝ) (e : Spatial) :
    Integrable (fun x : Positions k =>
      (∑ h, α h * fragmentCoefficientDensity u (z h) x) •
        ∑ j, fragmentPointCharge m ν b j •
          coulombOctupoleSourceTensor e (bodyFrameChargePosition m ν b Z x j)) :=
  integrable_mixedBodyFrameChargeKernel_of_ground m ν b Z hk hNe u hu z α
    (coulombOctupoleSourceTensor e) 3 (continuous_coulombOctupoleSourceTensor e)
    (fun c x hc => coulombOctupoleSourceTensor_smul e x c hc)

theorem mixedBodyFrameChargeQuadrupole_transpose_trace
    {k : ℕ} {i a : Type*} [Fintype i] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : i → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → i → ℂ) (α : a → ℝ) :
    let Q (x : Positions k) := (∑ h, α h * fragmentCoefficientDensity u (z h) x) •
      bodyFrameChargeQuadrupole m ν b Z x
    (∫ x, Q x)ᵀ = (∫ x, Q x) ∧ (∫ x, Q x).trace = 0 := by
  intro Q
  obtain ⟨hCont, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν b Z k
  have hI : Integrable Q :=
    integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hk hNe u hu z α _ hCont hC 2 hGrowth
  let M := Matrix (Fin 3) (Fin 3) ℝ
  let T : M →L[ℝ] M := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let tr : M →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap
  have hT (x : Positions k) : T (Q x) = Q x := by
    change (Q x)ᵀ = Q x
    simp only [Q, Matrix.transpose_smul, bodyFrameChargeQuadrupole, SpatialSO3.transpose_chargeQuadrupoleTensor]
  have ht (x : Positions k) : tr (Q x) = 0 := by
    change (Q x).trace = 0
    simp only [Q, Matrix.trace_smul, bodyFrameChargeQuadrupole, SpatialSO3.trace_chargeQuadrupoleTensor, smul_zero]
  change T (∫ x, Q x) = _ ∧ tr (∫ x, Q x) = 0
  rw [← T.integral_comp_comm hI, ← tr.integral_comp_comm hI]
  simp only [hT, ht, integral_zero, and_self]

private theorem continuous_coulombMultipoleCoeff_five (e : Spatial) :
    Continuous (fun x => coulombMultipoleCoeff e x 5) := by
  simp only [coulombMultipoleCoeff_five]
  fun_prop

private theorem coulombMultipoleCoeff_five_smul (e x : Spatial) (c : ℝ) (hc : 0 ≤ c) :
    coulombMultipoleCoeff e (c • x) 5 = c ^ (5 : ℕ) * coulombMultipoleCoeff e x 5 := by
  simp only [coulombMultipoleCoeff_five, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hc]
  ring

private theorem integrable_fragmentCoefficientDensity_fifth {k : ℕ} {i : Type*} [Fintype i]
    (m : Molecule) (Z : Configuration m) (hk : 0 < k) (hNe : k ≤ m.electrons)
    (u : i → sobolevGraphClosure k) (hu : ∀ i, IsClosedFragmentGroundMinimizer m Z k (u i))
    (z : i → ℂ) : Integrable (fun x => fragmentCoefficientDensity u z x * (1 + ‖x‖) ^ 5) := by
  have hc : Continuous (fun x : Positions k => (1 + ‖x‖) ^ (5 : ℕ)) := by fun_prop
  simpa only [one_mul, Fintype.sum_unique, smul_eq_mul] using
    integrable_mixedFragmentCoefficientDensity_smul_of_ground m Z hk hNe u hu
      (fun _ : Unit => z) (fun _ => 1) _ hc (C := 1) zero_le_one 5
      (fun x => by rw [Real.norm_of_nonneg (by positivity), one_mul])

set_option maxHeartbeats 6000000 in
/-- Every spin component of a pure ground-product matrix expectation
integrates the actual quintic Coulomb coefficient. -/
theorem integrable_bodyFrameQuintic_product_of_ground
    {n : ℕ} {i j : Type*} [Fintype i] [Fintype j]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (S : Finset (Fin n))
    (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer _ Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer _ Z₂ _ (v j))
    (z : i → ℂ) (w : j → ℂ) (e : Spatial) (s : Spins n) :
    let U (ij : i × j) := u ij.1
    let V (ij : i × j) := v ij.2
    let zw (ij : i × j) := z ij.1 * w ij.2
    let K := bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun d => coulombMultipoleCoeff e d 5)
    Integrable (fun p => (K p : ℂ) *
      conj (bodyFrameProductSumValue S U V zw s p) * bodyFrameProductSumValue S U V zw s p) := by
  intro U V zw K
  let X := Positions S.card × Positions (n - S.card)
  let A (x : Positions S.card) := ∑ k, z k * (u k).val ((electronicClusterSpinSplit S s).1, none) x
  let B (x : Positions (n - S.card)) := ∑ k, w k * (v k).val ((electronicClusterSpinSplit S s).2, none) x
  let ψ := bodyFrameProductSumValue S U V zw s
  have hψ (p : X) : ψ p = A p.1 * B p.2 := by
    simp only [ψ, bodyFrameProductSumValue, Fintype.sum_prod_type, U, V, zw, A, B]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hA (p : Positions S.card) : ‖A p‖ ^ 2 ≤ fragmentCoefficientDensity u z p :=
    Finset.single_le_sum (f := fun t : Spins S.card => ‖∑ k, z k * (u k).val (t, none) p‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (electronicClusterSpinSplit S s).1)
  have hB (p : Positions (n - S.card)) : ‖B p‖ ^ 2 ≤ fragmentCoefficientDensity v w p :=
    Finset.single_le_sum (f := fun t : Spins (n - S.card) => ‖∑ k, w k * (v k).val (t, none) p‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (electronicClusterSpinSplit S s).2)
  have hMA : Measurable A := Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (Lp.stronglyMeasurable ((u k).val _)).measurable
  have hMB : Measurable B := Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (Lp.stronglyMeasurable ((v k).val _)).measurable
  have hMψ : Measurable ψ := by simp_rw [funext hψ]; exact (hMA.comp measurable_fst).mul (hMB.comp measurable_snd)
  obtain ⟨C, hC, hBound⟩ := norm_le_pow_of_continuous_positivelyHomogeneous
    _ 5 (continuous_coulombMultipoleCoeff_five e) (fun c x hc => coulombMultipoleCoeff_five_smul e x c hc)
  let f := fragmentCoefficientDensity u z
  let g := fragmentCoefficientDensity v w
  have hf := integrable_fragmentCoefficientDensity_fifth _ Z₁ h₁ hN₁ u hu z
  have hg := integrable_fragmentCoefficientDensity_fifth _ Z₂ h₂ hN₂ v hv w
  unfold K bodyFrameCrossKernelSum signedChargeCrossSum
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  apply integrable_finset_sum
  intro k₁ _
  apply integrable_finset_sum
  intro k₂ _
  let q : ℝ := fragmentPointCharge m ν false k₁ * fragmentPointCharge m ν true k₂
  let d (p : X) := bodyFrameChargePosition m ν true Z₂ p.2 k₂ - bodyFrameChargePosition m ν false Z₁ p.1 k₁
  let R₁ := 1 + ∑ i, ‖Z₁.val i‖
  let R₂ := 1 + ∑ i, ‖Z₂.val i‖
  have hR₁ : 0 ≤ R₁ := by dsimp [R₁]; positivity
  have hR₂ : 0 ≤ R₂ := by dsimp [R₂]; positivity
  let H := ‖q‖ * C * (R₁ + R₂) ^ 5
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hMd : Continuous d :=
    ((continuous_bodyFrameChargePosition m ν true Z₂ k₂).comp continuous_snd).sub
      ((continuous_bodyFrameChargePosition m ν false Z₁ k₁).comp continuous_fst)
  have hI : Integrable (fun p : X => H *
      ((f p.1 * (1 + ‖p.1‖) ^ 5) * (g p.2 * (1 + ‖p.2‖) ^ 5))) := by
    rw [Measure.volume_eq_prod]
    exact (hf.mul_prod hg).const_mul H
  change Integrable (fun p : X => (↑(q * coulombMultipoleCoeff e (d p) 5) : ℂ) * conj (ψ p) * ψ p)
  apply hI.mono' (((Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_coulombMultipoleCoeff_five e).comp hMd))).measurable.mul
    (continuous_star.measurable.comp hMψ)).mul hMψ).aestronglyMeasurable
  filter_upwards with p
  let L := 1 + ‖p.1‖
  let R := 1 + ‖p.2‖
  have hL : 1 ≤ L := le_add_of_nonneg_right (norm_nonneg _)
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hLe : L ≤ L * R := le_mul_of_one_le_right (zero_le_one.trans hL) hR
  have hRe : R ≤ L * R := le_mul_of_one_le_left (zero_le_one.trans hR) hL
  have hd : ‖d p‖ ≤ (R₁ + R₂) * (L * R) := calc
    _ ≤ R₂ * R + R₁ * L := (norm_sub_le _ _).trans (add_le_add
      (norm_bodyFrameChargePosition_le m ν true Z₂ _ _) (norm_bodyFrameChargePosition_le m ν false Z₁ _ _))
    _ ≤ R₂ * (L * R) + R₁ * (L * R) :=
      add_le_add (mul_le_mul_of_nonneg_left hRe hR₂) (mul_le_mul_of_nonneg_left hLe hR₁)
    _ = _ := by ring
  have hψ₂ : ‖ψ p‖ ^ 2 ≤ f p.1 * g p.2 := by
    rw [hψ, norm_mul, mul_pow]
    exact mul_le_mul (hA _) (hB _) (sq_nonneg _) ((sq_nonneg _).trans (hA _))
  change ‖(↑(q * coulombMultipoleCoeff e (d p) 5) : ℂ) * conj (ψ p) * ψ p‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, norm_mul, mul_assoc, ← pow_two]
  calc
    _ ≤ (‖q‖ * (C * ((R₁ + R₂) * (L * R)) ^ 5)) * (f p.1 * g p.2) := by
      have hi := (hBound (d p)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hd _) hC)
      gcongr
    _ = _ := by dsimp [H, L, R]; simp only [mul_pow]; ring

end Isomerization
