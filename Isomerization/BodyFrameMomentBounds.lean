import Isomerization.BodyFrameQuadrupoleExpectation
import Isomerization.GroundWeightedMultipole

open MeasureTheory
open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

private theorem continuous_bodyFrameChargePosition (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) {k : ℕ} (i : FragmentChargeIndex m ν d k) :
    Continuous (fun p : Positions k => bodyFrameChargePosition m ν d Z p i) := by
  cases i with
  | inl j => exact continuous_const
  | inr j => exact continuous_apply j

private theorem norm_bodyFrameChargePosition_le (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) {k : ℕ} (p : Positions k)
    (i : FragmentChargeIndex m ν d k) :
    ‖bodyFrameChargePosition m ν d Z p i‖ ≤ (1 + ∑ a, ‖Z.val a‖) * (1 + ‖p‖) := by
  have hsum : 0 ≤ ∑ a, ‖Z.val a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  cases i with
  | inl a =>
    change ‖Z.val a‖ ≤ _
    have hle := Finset.single_le_sum (fun j _ => norm_nonneg (Z.val j)) (Finset.mem_univ a)
    nlinarith [norm_nonneg p, mul_nonneg hsum (norm_nonneg p)]
  | inr j =>
    change ‖p j‖ ≤ _
    have hle := norm_le_pi_norm p j
    nlinarith [norm_nonneg p, mul_nonneg hsum (norm_nonneg p)]

private theorem finiteChargeBodyPolynomialGrowth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) {k : ℕ}
    (K : Spatial → E) (hK : Continuous K) (ℓ : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hPoly : ∀ x, ‖K x‖ ≤ C * ‖x‖ ^ ℓ) :
    let J (p : Positions k) := ∑ i, fragmentPointCharge m ν d i • K (bodyFrameChargePosition m ν d Z p i)
    Continuous J ∧ ∃ D ≥ 0, ∀ p, ‖J p‖ ≤ D * (1 + ‖p‖) ^ ℓ := by
  let q : FragmentChargeIndex m ν d k → ℝ := fragmentPointCharge m ν d
  let B := 1 + ∑ a, ‖Z.val a‖
  have hB : 0 ≤ B := by
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨continuous_finset_sum _ fun i _ =>
    continuous_const.smul (hK.comp (continuous_bodyFrameChargePosition m ν d Z i)),
    (∑ i, ‖q i‖) * C * B ^ ℓ, by positivity, fun p => ?_⟩
  calc
    ‖∑ i, q i • K (bodyFrameChargePosition m ν d Z p i)‖
      ≤ ∑ i, ‖q i • K (bodyFrameChargePosition m ν d Z p i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖q i‖ * (C * (B * (1 + ‖p‖)) ^ ℓ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      gcongr
      exact (hPoly _).trans (by gcongr; exact norm_bodyFrameChargePosition_le m ν d Z p i)
    _ = _ := by rw [← Finset.sum_mul, mul_pow]; ring

private theorem norm_spatialOuter_self_le (x : Spatial) : ‖spatialOuter x x‖ ≤ ‖x‖ ^ 2 := by
  apply (Matrix.norm_le_iff (sq_nonneg ‖x‖)).mpr
  intro i j
  change ‖x i * x j‖ ≤ _
  rw [norm_mul, pow_two]
  exact mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j) (norm_nonneg _) (norm_nonneg _)

private theorem continuous_spatialOuter_self : Continuous (fun x : Spatial => spatialOuter x x) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun x : Spatial => x i * x j)
  exact ((EuclideanSpace.proj i).continuous).mul (EuclideanSpace.proj j).continuous

private def quadrupoleTraceFreeMap : M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun S => S - (S.trace / 3) • 1
      map_add' := by
        intro S T
        rw [Matrix.trace_add, add_div, add_smul]
        abel
      map_smul' := by
        intro c S
        simp only [RingHom.id_apply, smul_sub, Matrix.trace_smul, smul_eq_mul, smul_smul, mul_div_assoc] }

theorem continuous_and_polynomialGrowth_bodyFrameDipole
    (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) (k : ℕ) :
    let J (p : Positions k) := chargeDipole (fragmentPointCharge m ν d)
      (bodyFrameChargePosition m ν d Z p)
    Continuous J ∧ ∃ C ≥ 0, ∀ p, ‖J p‖ ≤ C * (1 + ‖p‖) ^ 1 := by
  exact finiteChargeBodyPolynomialGrowth m ν d Z id continuous_id 1 zero_le_one
    (fun x => by simp only [id_eq, pow_one, one_mul, le_refl])

private theorem norm_coulombQuarticDipoleFactor_le (e x : Spatial) (he : ‖e‖ = 1) :
    ‖coulombQuarticDipoleFactor e x‖ ≤ 34 * ‖x‖ ^ 3 := by
  let a := ⟪e, x⟫_ℝ
  let r := ‖x‖
  have ha : |a| ≤ r := by simpa only [a, r, he, one_mul] using abs_real_inner_le_norm e x
  have hC₁ : |(-140 * a ^ 3 + 60 * a * r ^ 2) / 8| ≤ 25 * r ^ 3 := by
    calc
      _ ≤ (|-140 * a ^ 3| + |60 * a * r ^ 2|) / 8 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ ≤ (140 * r ^ 3 + 60 * r * r ^ 2) / 8 := by
        simp only [abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ r from norm_nonneg x)]
        norm_num
        gcongr
      _ = _ := by ring
  have hC₂ : |(60 * a ^ 2 - 12 * r ^ 2) / 8| ≤ 9 * r ^ 2 := by
    calc
      _ ≤ (|60 * a ^ 2| + |12 * r ^ 2|) / 8 := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
        have h := abs_add_le (60 * a ^ 2) (-(12 * r ^ 2))
        rw [← sub_eq_add_neg, abs_neg] at h
        exact div_le_div_of_nonneg_right h (by norm_num)
      _ ≤ (60 * r ^ 2 + 12 * r ^ 2) / 8 := by
        have hSq : a ^ 2 ≤ r ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
        simp only [abs_mul, abs_pow, abs_of_nonneg (show 0 ≤ r from norm_nonneg x)]
        norm_num
        linarith only [hSq]
      _ = _ := by ring
  change ‖((-140 * a ^ 3 + 60 * a * r ^ 2) / 8) • e +
    ((60 * a ^ 2 - 12 * r ^ 2) / 8) • x‖ ≤ 34 * r ^ 3
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, he, mul_one, ← show r = ‖x‖ from rfl]
  calc
    _ ≤ 25 * r ^ 3 + 9 * r ^ 2 * r := add_le_add hC₁
      (mul_le_mul_of_nonneg_right hC₂ (norm_nonneg x))
    _ = _ := by ring

theorem continuous_and_polynomialGrowth_bodyFrameQuarticFactor
    (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) (k : ℕ) (U : SpatialSO3)
    (e : Spatial) (he : ‖e‖ = 1) :
    let J (p : Positions k) := ∑ j, fragmentPointCharge m ν d j •
      coulombQuarticDipoleFactor e (SpatialSO3.toIsometry U (bodyFrameChargePosition m ν d Z p j))
    Continuous J ∧ ∃ C ≥ 0, ∀ p, ‖J p‖ ≤ C * (1 + ‖p‖) ^ 3 := by
  have hK : Continuous (coulombQuarticDipoleFactor e) := by
    unfold coulombQuarticDipoleFactor
    fun_prop
  exact finiteChargeBodyPolynomialGrowth m ν d Z
    (fun x => coulombQuarticDipoleFactor e (SpatialSO3.toIsometry U x))
    (hK.comp (SpatialSO3.toIsometry U).continuous) 3 (C := 34) (by norm_num)
    (fun x => by simpa only [(SpatialSO3.toIsometry U).norm_map] using
      norm_coulombQuarticDipoleFactor_le e (SpatialSO3.toIsometry U x) he)

/-- The actual instantaneous traceless quadrupole is continuous and
grows at most quadratically in the electron positions. -/
theorem continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole
    (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) (k : ℕ) :
    Continuous (fun p : Positions k => bodyFrameChargeQuadrupole m ν d Z p) ∧
      ∃ C ≥ 0, ∀ p : Positions k, ‖bodyFrameChargeQuadrupole m ν d Z p‖ ≤ C * (1 + ‖p‖) ^ 2 := by
  let J (p : Positions k) := ∑ i,
    fragmentPointCharge m ν d i • spatialOuter (bodyFrameChargePosition m ν d Z p i)
      (bodyFrameChargePosition m ν d Z p i)
  obtain ⟨hJ, C, hC, hGrowth⟩ := finiteChargeBodyPolynomialGrowth (k := k) m ν d Z
    (fun x => spatialOuter x x) continuous_spatialOuter_self 2 zero_le_one
    (by simpa only [one_mul] using norm_spatialOuter_self_le)
  change Continuous (fun p : Positions k => quadrupoleTraceFreeMap (J p)) ∧
    ∃ C ≥ 0, ∀ p : Positions k, ‖quadrupoleTraceFreeMap (J p)‖ ≤ C * (1 + ‖p‖) ^ 2
  refine ⟨quadrupoleTraceFreeMap.continuous.comp hJ, ‖quadrupoleTraceFreeMap‖ * C, by positivity,
    fun p => ?_⟩
  exact (quadrupoleTraceFreeMap.le_opNorm (J p)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hGrowth p) (norm_nonneg _))

/-- The actual compressed (2,2) angular coefficient on isolated ground
spinors has a joint tensor expansion, with moment integrability supplied
by the molecular exponential localization theorem. -/
theorem bodyFrameQuadrupoleExpectation_eq_joint_moments_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let A := bodyFrameJointQuadrupoleLeft m ν Z₁ S u z z'
    let B := bodyFrameJointQuadrupoleRight m ν Z₂ S v
    (∀ i, (A i)ᵀ = A i) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i, (B i)ᵀ = B i) ∧ (∀ i, (B i).trace = 0) ∧
    ∀ U, bodyFrameQuadrupoleExpectation m ν Z₁ Z₂ S u v z z' e U =
      SpatialSO3.jointQuadrupoleAngular (coulombQuadrupoleBilinear e) A B U := by
  obtain ⟨hKL, C, hC, hGrowthL⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole
    m ν false Z₁ S.card
  obtain ⟨hKR, D, hD, hGrowthR⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole
    m ν true Z₂ (n - S.card)
  have hL (s : Spins n) (ij : ι × ι) := integrable_ground_weighted_multipole
    (nuclearFragment m ν false) Z₁ h₁ hNe₁ (u ij.1) (u ij.2) (hu ij.1) (hu ij.2)
    (electronicClusterSpinSplit S s).1 (z ij.1) (z' ij.2)
    (bodyFrameChargeQuadrupole m ν false Z₁) hKL hC 2 hGrowthL
  have hR (s : Spins n) (ij : ι × ι) := integrable_ground_weighted_multipole
    (nuclearFragment m ν true) Z₂ h₂ hNe₂ (v ij.1) (v ij.2) (hv ij.1) (hv ij.2)
    (electronicClusterSpinSplit S s).2 1 1
    (bodyFrameChargeQuadrupole m ν true Z₂) hKR hD 2 hGrowthR
  exact bodyFrameQuadrupoleExpectation_eq_joint_moments m ν Z₁ Z₂ S u v z z' e he
    (fun s ij => (hL s ij).1) (fun s ij => (hL s ij).2)
    (fun s ij => by simpa only [one_mul, bodyFrameProductWeightRight] using (hR s ij).1)
    (fun s ij => by simpa only [one_mul, bodyFrameProductWeightRight] using (hR s ij).2)

/-- Existence form of the joint moment representation on exact ground spinors. -/
theorem bodyFrameQuadrupoleExpectation_eq_joint_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let κ := Spins n × (ι × ι)
    ∃ A B : κ ⊕ κ → M,
      (∀ i, (A i)ᵀ = A i) ∧ (∀ i, (A i).trace = 0) ∧
      (∀ i, (B i)ᵀ = B i) ∧ (∀ i, (B i).trace = 0) ∧
      ∀ U, bodyFrameQuadrupoleExpectation m ν Z₁ Z₂ S u v z z' e U =
        SpatialSO3.jointQuadrupoleAngular (coulombQuadrupoleBilinear e) A B U :=
  ⟨bodyFrameJointQuadrupoleLeft m ν Z₁ S u z z', bodyFrameJointQuadrupoleRight m ν Z₂ S v,
    bodyFrameQuadrupoleExpectation_eq_joint_moments_of_ground m ν Z₁ Z₂ S u v z z' e he
    h₁ h₂ hNe₁ hNe₂ hu hv⟩

end Isomerization
