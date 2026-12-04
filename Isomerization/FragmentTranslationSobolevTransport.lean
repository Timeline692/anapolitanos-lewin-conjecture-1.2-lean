import Isomerization.FragmentTranslationCoreTransport
import Isomerization.FragmentTranslationFormClosure

open Filter Function MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem integrable_coreMassDensity (ψ : FermionFormCore n) (s : Spins n) :
    Integrable (fun x => ‖ψ.val s x‖ ^ 2) :=
  (spinorL2_integrable_norm_sq (formCoreGraph n ψ (s, none))).congr
    ((formCoreGraph_massEntry ψ s).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

private theorem integral_coreMassDensity (ψ : FermionFormCore n) (s : Spins n) :
    (∫ x, ‖ψ.val s x‖ ^ 2) = ‖formCoreGraph n ψ (s, none)‖ ^ 2 := by
  rw [spinorL2_norm_sq_eq_integral]
  exact integral_congr_ae ((formCoreGraph_massEntry ψ s).symm.mono
    fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

private theorem integrable_coreDerivativeDensity (ψ : FermionFormCore n) (s : Spins n)
    (i : Fin n) (k : Fin 3) :
    Integrable (fun x => ‖fderiv ℝ (ψ.val s) x (coordinateDirection i k)‖ ^ 2) :=
  (spinorL2_integrable_norm_sq (formCoreGraph n ψ (s, some (i, k)))).congr
    ((formCoreGraph_derivativeEntry ψ s i k).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

private theorem integral_coreDerivativeDensity (ψ : FermionFormCore n) (s : Spins n)
    (i : Fin n) (k : Fin 3) :
    (∫ x, ‖fderiv ℝ (ψ.val s) x (coordinateDirection i k)‖ ^ 2) =
      ‖formCoreGraph n ψ (s, some (i, k))‖ ^ 2 := by
  rw [spinorL2_norm_sq_eq_integral]
  exact integral_congr_ae ((formCoreGraph_derivativeEntry ψ s i k).symm.mono
    fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

/-- Changing variables in each squared derivative estimate bounds the full
Sobolev graph norm. The constant is independent of the core state. -/
theorem fragmentTranslationFormCore_norm_le_of_pointwise (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) {C : ℝ} (hC : 0 ≤ C)
    (hPointwise : ∀ (ψ : FermionFormCore n) s (x : Positions n) i j,
      ‖fderiv ℝ (fragmentTranslationSpinorPullback r c y ψ.val s) x (coordinateDirection i j)‖ ^ 2 ≤
        fragmentTranslationJacobian r c y x * (C *
          (‖ψ.val s (fragmentTranslationPositions r c y x)‖ ^ 2 + ∑ k : Fin 3,
            ‖fderiv ℝ (ψ.val s) (fragmentTranslationPositions r c y x) (coordinateDirection i k)‖ ^ 2)))
    (ψ : FermionFormCore n) :
    ‖formCoreToClosure n (fragmentTranslationFormCore r c y H hH hJ ψ)‖ ≤
      ((Fintype.card (JetIndex n) : ℝ) * (1 + 4 * C) + 1) * ‖formCoreToClosure n ψ‖ := by
  classical
  let φ := fragmentTranslationFormCore r c y H hH hJ ψ
  let G := formCoreGraph n ψ
  let K := (Fintype.card (JetIndex n) : ℝ) * (1 + 4 * C)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hEntry (a : JetIndex n) : ‖G a‖ ^ 2 ≤ ‖G‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le G a)
  have hMass (s : Spins n) : ‖formCoreGraph n φ (s, none)‖ ^ 2 = ‖G (s, none)‖ ^ 2 := by
    rw [← integral_coreMassDensity, ← integral_coreMassDensity]
    change (∫ x, ‖fragmentTranslationSpinorPullback r c y ψ.val s x‖ ^ 2) = ∫ x, ‖ψ.val s x‖ ^ 2
    have hSquare (x : Positions n) : ‖fragmentTranslationSpinorPullback r c y ψ.val s x‖ ^ 2 =
        fragmentTranslationJacobian r c y x • ‖ψ.val s (fragmentTranslationPositions r c y x)‖ ^ 2 := by
      rw [fragmentTranslationSpinorPullback, norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (fragmentTranslationJacobian_pos r c y hJ x).le,
        smul_eq_mul]
    simp_rw [hSquare]
    exact (integral_fragmentTranslationPositions r c y hF hJ (fun z => ‖ψ.val s z‖ ^ 2)).symm
  have hDeriv (s : Spins n) (i : Fin n) (j : Fin 3) :
      ‖formCoreGraph n φ (s, some (i, j))‖ ^ 2 ≤ (4 * C) * ‖G‖ ^ 2 := by
    let input (z : Positions n) := ‖ψ.val s z‖ ^ 2 +
      ∑ k : Fin 3, ‖fderiv ℝ (ψ.val s) z (coordinateDirection i k)‖ ^ 2
    have hParts (k : Fin 3) := integrable_coreDerivativeDensity ψ s i k
    have hInt : Integrable input := (integrable_coreMassDensity ψ s).add
      (integrable_finset_sum Finset.univ fun k _ => hParts k)
    have hRight := (integrable_fragmentTranslationPositions_iff r c y hF hJ
      (fun z => C * input z)).mp (hInt.const_mul C)
    have hPoint (x : Positions n) :
        ‖fderiv ℝ (φ.val s) x (coordinateDirection i j)‖ ^ 2 ≤
          fragmentTranslationJacobian r c y x • (C * input (fragmentTranslationPositions r c y x)) :=
      hPointwise ψ s x i j
    have hSum : (∑ k : Fin 3, ‖G (s, some (i, k))‖ ^ 2) ≤ 3 * ‖G‖ ^ 2 := by
      calc
        _ ≤ ∑ _k : Fin 3, ‖G‖ ^ 2 := Finset.sum_le_sum fun k _ => hEntry (s, some (i, k))
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hInput : (∫ z, input z) ≤ 4 * ‖G‖ ^ 2 := by
      dsimp only [input]
      rw [integral_add (integrable_coreMassDensity ψ s) (integrable_finset_sum Finset.univ fun k _ => hParts k),
        integral_finset_sum Finset.univ (fun k _ => hParts k), integral_coreMassDensity]
      simp_rw [integral_coreDerivativeDensity]
      linarith only [hEntry (s, none), hSum]
    rw [← integral_coreDerivativeDensity]
    calc
      _ ≤ ∫ x, fragmentTranslationJacobian r c y x • (C * input (fragmentTranslationPositions r c y x)) :=
        integral_mono (integrable_coreDerivativeDensity φ s i j) hRight hPoint
      _ = ∫ z, C * input z :=
        (integral_fragmentTranslationPositions r c y hF hJ (fun z : Positions n => C * input z)).symm
      _ = C * ∫ z, input z := integral_const_mul C _
      _ ≤ C * (4 * ‖G‖ ^ 2) := mul_le_mul_of_nonneg_left hInput hC
      _ = _ := by ring
  have hOutput (a : JetIndex n) : ‖formCoreGraph n φ a‖ ^ 2 ≤ (1 + 4 * C) * ‖G‖ ^ 2 := by
    rcases a with ⟨s, _ | ⟨i, j⟩⟩
    · rw [hMass]
      exact (hEntry _).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hC]))
    · exact (hDeriv s i j).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hTotal : ‖formCoreGraph n φ‖ ^ 2 ≤ K * ‖G‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _a : JetIndex n, (1 + 4 * C) * ‖G‖ ^ 2 := Finset.sum_le_sum fun a _ => hOutput a
      _ = _ := by simp only [K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  change ‖formCoreGraph n φ‖ ≤ (K + 1) * ‖G‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
  calc
    _ ≤ K * ‖G‖ ^ 2 := hTotal
    _ ≤ (K + 1) ^ 2 * ‖G‖ ^ 2 := by
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hK, sq_nonneg K]) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

/-- The exact cutoff translation maps the completed fermionic H¹ graph
to itself. On physical values its action is the Jacobian-weighted pullback. -/
theorem exists_fragmentTranslationFormTransport (r : ℝ) (hr : 0 < r) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) :
    ∃ L : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n,
      (∀ u, formEmbedding n (L u) =
        fragmentTranslationFermionIsometry r c y hF hJ (formEmbedding n u)) ∧
      ∀ ψ, L (formCoreToClosure n ψ) =
        formCoreToClosure n (fragmentTranslationFormCore r c y H hH hJ ψ) := by
  obtain ⟨C, hC, hPoint⟩ := exists_fragmentTranslationSpinorPullback_derivative_sq_bound r hr c y hJ
  have hBound := fragmentTranslationFormCore_norm_le_of_pointwise (n := n) r c y H hH hF hJ hC
    (by
      intro ψ s x i j
      have hDiff : DifferentiableAt ℝ (ψ.val s) (fragmentTranslationPositions r c y x) :=
        (ψ.property.2 s).1.differentiable (by simp) _
      simpa only [mul_assoc] using hPoint ψ.val s x i j hDiff)
  obtain ⟨L, hValues, hCore, _⟩ := exists_formDomainTransport_of_core_bound
    (fragmentTranslationFormCore r c y H hH hJ)
    (fragmentTranslationFermionIsometry r c y hF hJ).toContinuousLinearMap
    (by positivity) (fragmentTranslationFormCore_L2 r c y H hH hF hJ) hBound
  exact ⟨L, hValues, hCore⟩

set_option maxHeartbeats 700000 in
/-- The geometric small-displacement bound suffices for transport on the
full Coulomb form domain in every electron number. -/
theorem exists_small_fragmentTranslationFormTransport :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ c y : ι → Spatial, (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∃ (hF : Bijective (fragmentTranslationMap r c y))
        (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det),
        ∀ n : ℕ, ∃ L : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n,
          ∀ u, formEmbedding n (L u) =
            fragmentTranslationFermionIsometry r c y hF hJ (formEmbedding n u) := by
  obtain ⟨C₁, hC₁, hDiff⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := ι)
  obtain ⟨C₂, hC₂, hDet⟩ := exists_fragmentTranslationMap_jacobian_pos (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y hy => ?_⟩
  have hSmall₁ := hy.trans (div_le_div_of_nonneg_left hr.le (by positivity : 0 < 2 * C₁)
    (mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (by norm_num : (0 : ℝ) ≤ 2)))
  have hSmall₂ := hy.trans (div_le_div_of_nonneg_left hr.le (by positivity : 0 < 2 * C₂)
    (mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (by norm_num : (0 : ℝ) ≤ 2)))
  obtain ⟨H, hH, _⟩ := hDiff r hr c y hSmall₁
  have hF : Bijective (fragmentTranslationMap r c y) := hH ▸ H.bijective
  have hJ := hDet r hr c y hSmall₂
  refine ⟨hF, hJ, fun n => ?_⟩
  obtain ⟨L, hValues, _⟩ := exists_fragmentTranslationFormTransport (n := n) r hr c y H hH hF hJ
  exact ⟨L, hValues⟩

end Isomerization
