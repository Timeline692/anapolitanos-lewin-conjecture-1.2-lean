import Isomerization.GroundMixedCoulombNullFactor

open MeasureTheory MvPolynomial
open scoped BigOperators ComplexConjugate

noncomputable section
namespace Isomerization

private def axialCartesianKernel
    {k d : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (t : Fin d → Fin 3) (p : Positions k) : ℂ :=
  ∑ i : FragmentChargeIndex m ν side k, (fragmentPointCharge m ν side i : ℂ) *
    ∏ j, (U (bodyFrameChargePosition m ν side Z p i) (t j) : ℂ)

private theorem axialCartesianKernel_continuous_growth
    {k d : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (t : Fin d → Fin 3) :
    let K := axialCartesianKernel m ν side Z U t (k := k)
    Continuous K ∧ ∃ C ≥ 0, ∀ p, ‖K p‖ ≤ C * (1 + ‖p‖) ^ d := by
  intro K
  let B := 1 + ∑ i, ‖Z.val i‖
  let q : FragmentChargeIndex m ν side k → ℝ := fragmentPointCharge m ν side
  have hBsum : (0 : ℝ) ≤ ∑ i, ‖Z.val i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hPos (i : FragmentChargeIndex m ν side k) :
      Continuous (fun p : Positions k => bodyFrameChargePosition m ν side Z p i) := by
    cases i
    · exact continuous_const
    · exact continuous_apply _
  have hPosBound (p : Positions k) (i : FragmentChargeIndex m ν side k) :
      ‖bodyFrameChargePosition m ν side Z p i‖ ≤ B * (1 + ‖p‖) := by
    cases i with
    | inl i =>
      change ‖Z.val i‖ ≤ _
      have h := Finset.single_le_sum (fun j _ => norm_nonneg (Z.val j)) (Finset.mem_univ i)
      dsimp [B]
      nlinarith [norm_nonneg p, mul_nonneg hBsum (norm_nonneg p)]
    | inr i =>
      change ‖p i‖ ≤ _
      have h := norm_le_pi_norm p i
      dsimp [B]
      nlinarith [norm_nonneg p, mul_nonneg hBsum (norm_nonneg p)]
  refine ⟨continuous_finset_sum _ (fun i _ => continuous_const.mul
    (continuous_finset_prod _ (fun j _ => Complex.continuous_ofReal.comp
      ((EuclideanSpace.proj (t j)).continuous.comp (U.continuous.comp (hPos i)))))),
    (∑ i, ‖q i‖) * B ^ d, by positivity, fun p => ?_⟩
  calc
    ‖K p‖ ≤ ∑ i, ‖(q i : ℂ) * ∏ j, (U (bodyFrameChargePosition m ν side Z p i) (t j) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, ‖q i‖ * (B ^ d * (1 + ‖p‖) ^ d) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, norm_prod]
      apply mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        _ ≤ ∏ _ : Fin d, B * (1 + ‖p‖) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
          rw [Complex.norm_real]
          refine (PiLp.norm_apply_le _ (t j)).trans ?_
          rw [U.norm_map]
          exact hPosBound p i
        _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

private theorem bodyFrameComplexAxialChargeMoment_eq_cartesian
    {k : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (e : Fin 3 → ℂ) (d : ℕ) (p : Positions k) :
    bodyFrameComplexAxialChargeMoment m ν side Z U e d p =
      ∑ t : Fin d → Fin 3, (∏ j, e (t j)) * axialCartesianKernel m ν side Z U t p := by
  simp only [bodyFrameComplexAxialChargeMoment, complexCoulombChargeMoment, complexCoulombAxial,
    Fintype.sum_pow, Finset.prod_mul_distrib, axialCartesianKernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem integrable_weight_axialCartesianKernel
    {k d : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (u v : sobolevGraphClosure k)
    (hu : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k u)
    (hv : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k v)
    (t : Fin d → Fin 3) (s : Spins k) :
    Integrable (fun p => (conj (u.val (s, none) p) * v.val (s, none) p) *
      axialCartesianKernel m ν side Z U t p) := by
  let K := axialCartesianKernel m ν side Z U t (k := k)
  let W (p : Positions k) := conj (u.val (s, none) p) * v.val (s, none) p
  obtain ⟨hK, B, hB, hGrowth⟩ := axialCartesianKernel_continuous_growth m ν side Z U t (k := k)
  obtain ⟨hRe, hIm⟩ := integrable_ground_weighted_multipole _ Z hk hkN u v hu hv s 1 1 K hK hB d hGrowth
  refine (hRe.add (hIm.const_mul Complex.I)).congr (ae_of_all _ fun p => ?_)
  simp only [one_mul]
  change (W p).re • K p + Complex.I * ((W p).im • K p) = W p * K p
  simp only [Complex.real_smul]
  calc
    _ = (↑(W p).re + ↑(W p).im * Complex.I) * K p := by ring
    _ = _ := by rw [Complex.re_add_im]

private def axialGroundEntryPolynomial
    {k : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u v : sobolevGraphClosure k) (s : Spins k) (d : ℕ) : MvPolynomial (Fin 3) ℂ :=
  ∑ t : Fin d → Fin 3, (∏ j, X (t j)) *
    C (∫ p, (conj (u.val (s, none) p) * v.val (s, none) p) * axialCartesianKernel m ν side Z U t p)

private theorem eval_axialGroundEntryPolynomial
    {k : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (u v : sobolevGraphClosure k)
    (hu : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k u)
    (hv : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k v)
    (s : Spins k) (e : Fin 3 → ℂ) (d : ℕ) :
    (axialGroundEntryPolynomial m ν side Z U u v s d).eval e =
      ∫ p, (conj (u.val (s, none) p) * v.val (s, none) p) *
        bodyFrameComplexAxialChargeMoment m ν side Z U e d p := by
  simp only [axialGroundEntryPolynomial, map_sum, map_mul, map_prod, eval_X, eval_C,
    bodyFrameComplexAxialChargeMoment_eq_cartesian, Finset.mul_sum]
  rw [integral_finset_sum _ (fun t _ =>
    ((integrable_weight_axialCartesianKernel m ν side Z U hk hkN u v hu hv t s).const_mul _).congr
      (ae_of_all _ fun _ => by ring))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

/-- An actual mixed axial moment is the evaluation of a complex polynomial
whose coefficients are the corresponding Cartesian charge integrals. -/
theorem exists_polynomial_eval_bodyFrameComplexAxialMixedMoment
    {k : ℕ} {ι a : Type*} [Fintype ι] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (u : ι → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (α : a → ℝ) (z : a → ι → ℂ) (d : ℕ) :
    ∃ P : MvPolynomial (Fin 3) ℂ, ∀ e, P.eval e = bodyFrameComplexAxialMixedMoment m ν side Z U u α z e d := by
  refine ⟨∑ a, C (α a : ℂ) * ∑ ij : ι × ι, C (conj (z a ij.1)) *
    (∑ s : Spins k, axialGroundEntryPolynomial m ν side Z U (u ij.1) (u ij.2) s d) * C (z a ij.2),
    fun e => ?_⟩
  simp only [map_sum, map_mul, eval_C, bodyFrameComplexAxialMixedMoment, bodyFrameComplexAxialGroundMatrix,
    eval_axialGroundEntryPolynomial m ν side Z U hk hkN _ _ (hu _) (hu _)]
  rfl

theorem bodyFrameComplexAxialMixedMoment_zero_of_neutral
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure n) (w : κ → ℝ) (z : κ → ι → ℂ)
    (e : Fin 3 → ℂ) (hNeutral : n = (nuclearFragment m ν side).electrons) :
    bodyFrameComplexAxialMixedMoment m ν side Z U u w z e 0 = 0 := by
  simp only [bodyFrameComplexAxialMixedMoment,
    bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν side Z U e u hNeutral,
    Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]

end Isomerization
