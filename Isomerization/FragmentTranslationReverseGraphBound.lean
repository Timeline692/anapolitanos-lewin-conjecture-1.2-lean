import Isomerization.FragmentTranslationInverseKineticBound

open Function MeasureTheory Filter
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

set_option maxHeartbeats 1500000 in
/-- The graph norm before the fragment pullback is bounded by the graph norm
of the transformed smooth core state, uniformly in the state. -/
theorem exists_fragmentTranslationFormCore_reverse_norm_bound (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) (H : Spatial ≃ₜ Spatial)
    (hH : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    {K : ℝ} (hK : 0 ≤ K) (hInv : ∀ z, ‖((A z).symm : Spatial →L[ℝ] Spatial)‖ ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ : FermionFormCore n,
      ‖formCoreToClosure n ψ‖ ≤ C * ‖formCoreToClosure n (fragmentTranslationFormCore r c y H hH hJ ψ)‖ := by
  obtain ⟨B, hB, hPoint⟩ := exists_fragmentTranslationCorrectedDerivative_sq_bound r hr c y hJ A hK hInv
  let D := 1 + (3 * B) * ((n : ℝ) + 1)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D, zero_lt_one.trans_le hD, fun ψ => ?_⟩
  let φ := fragmentTranslationFormCore r c y H hH hJ ψ
  let J (s : Spins n) (i : Fin n) (x : Positions n) :=
    ∑ j : Fin 3, ‖fragmentTranslationCorrectedDerivative r c y φ.val s x i
      ((A (x i)).symm (EuclideanSpace.single j 1))‖ ^ 2
  have hMassInt (s : Spins n) : Integrable (fun x => ‖φ.val s x‖ ^ 2) :=
    (spinorL2_integrable_norm_sq ((fermionCoreToL2 n φ).val s)).congr
      ((fermionCoreToL2_coe φ s).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  have hDiffInt (s : Spins n) (i : Fin n) (j : Fin 3) :
      Integrable (fun x => ‖fderiv ℝ (φ.val s) x (coordinateDirection i j)‖ ^ 2) :=
    (spinorL2_integrable_norm_sq (formCoreGraph n φ (s, some (i, j)))).congr
      ((formCoreGraph_derivativeEntry φ s i j).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  have hIntBound (s : Spins n) (i : Fin n) :
      (∫ x, J s i x) ≤ (3 * B) * ((∫ x, ‖φ.val s x‖ ^ 2) + electronKineticEnergy φ.val s i) := by
    let f (x : Positions n) := ‖φ.val s x‖ ^ 2 +
      ∑ j : Fin 3, ‖fderiv ℝ (φ.val s) x (coordinateDirection i j)‖ ^ 2
    have hSumInt : Integrable (fun x => ∑ j : Fin 3, ‖fderiv ℝ (φ.val s) x (coordinateDirection i j)‖ ^ 2) :=
      integrable_finset_sum _ fun j _ => hDiffInt s i j
    have hInt : Integrable f := (hMassInt s).add hSumInt
    have hPoint' (x : Positions n) : J s i x ≤ (3 * B) * f x := by
      calc
        _ ≤ ∑ _j : Fin 3, B * f x := Finset.sum_le_sum fun j _ => hPoint φ.val s x i j
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, mul_assoc]
    calc
      _ ≤ ∫ x, (3 * B) * f x := integral_mono_of_nonneg
        (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _) (hInt.const_mul (3 * B))
        (Eventually.of_forall hPoint')
      _ = _ := by
        rw [integral_const_mul]
        unfold f electronKineticEnergy
        rw [integral_add (hMassInt s) hSumInt]
  have hKin : kineticEnergy ψ.val ≤ (3 * B) * ((n : ℝ) * mass φ.val + kineticEnergy φ.val) := by
    rw [kineticEnergy_fragmentTranslation_pullback_expression r c y hF hJ A hA ψ]
    change (∑ s, ∑ i, ∫ x, J s i x) ≤ _
    calc
      _ ≤ ∑ s, ∑ i, (3 * B) * ((∫ x, ‖φ.val s x‖ ^ 2) + electronKineticEnergy φ.val s i) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => hIntBound s i
      _ = _ := by
        unfold mass kineticEnergy
        simp_rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
  have hMass : mass φ.val = mass ψ.val := mass_fragmentTranslationSpinorPullback r c y hF hJ ψ.val
  have hM : 0 ≤ mass φ.val := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ kineticEnergy φ.val := kineticEnergy_nonneg φ.val
  have hFactor : 1 + (3 * B) * (n : ℝ) ≤ D := by dsimp only [D]; linarith only [hB]
  have hFactor' : 3 * B ≤ D := by
    dsimp only [D]
    nlinarith only [mul_nonneg hB (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hGraph : ‖formCoreGraph n ψ‖ ^ 2 ≤ D * ‖formCoreGraph n φ‖ ^ 2 := by
    rw [formCoreGraph_norm_sq, formCoreGraph_norm_sq, ← hMass]
    calc
      _ ≤ (1 + (3 * B) * (n : ℝ)) * mass φ.val + (3 * B) * kineticEnergy φ.val := by
        nlinarith only [hKin]
      _ ≤ D * mass φ.val + D * kineticEnergy φ.val :=
        add_le_add (mul_le_mul_of_nonneg_right hFactor hM) (mul_le_mul_of_nonneg_right hFactor' hE)
      _ = _ := by ring
  change ‖formCoreGraph n ψ‖ ≤ D * ‖formCoreGraph n φ‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hD) (norm_nonneg _))).mp
  rw [mul_pow]
  exact hGraph.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hD (by decide)) (sq_nonneg _))

end Isomerization
