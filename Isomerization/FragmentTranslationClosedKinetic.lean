import Isomerization.FragmentTranslationClosedDerivative
import Isomerization.FragmentTranslationFormEquiv

open Set MeasureTheory
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

set_option maxHeartbeats 700000 in
/-- The kinetic part of the closed form equals the L² norm of the corrected
reference weak derivatives. The identity holds throughout the H¹ domain. -/
theorem closedKinetic_fragmentTranslation_pullback (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (U : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n)
    (hCore : ∀ ψ, U (formCoreToClosure n ψ) =
      formCoreToClosure n (fragmentTranslationFormCore r c y H hMap hJ ψ))
    (u : sobolevGraphClosure n) :
    ‖u‖ ^ 2 - closedMass u = ∑ s, ∑ i, ∑ j : Fin 3,
      ‖fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j (U u)‖ ^ 2 := by
  let D := fragmentTranslationClosedDerivative (n := n) r c y H hSmooth hLip hJ hB
  have hD : Continuous (fun v => ∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ‖D s i j (U v)‖ ^ 2) :=
    continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => (((D s i j).continuous.comp U.continuous).norm.pow 2)
  refine (formCoreToClosure_denseRange n).induction_on u ?_ ?_
  · exact isClosed_eq ((continuous_norm.pow 2).sub (continuous_closedMass n)) hD
  · intro ψ
    let φ := fragmentTranslationFormCore r c y H hMap hJ ψ
    rw [hCore, closedMass_core]
    change ‖formCoreGraph n ψ‖ ^ 2 - mass ψ.val =
      ∑ s, ∑ i, ∑ j : Fin 3, ‖D s i j (formCoreToClosure n φ)‖ ^ 2
    rw [formCoreGraph_norm_sq, add_sub_cancel_left]
    have hF : Function.Bijective (fragmentTranslationMap r c y) := hMap ▸ H.bijective
    have hAxis (z : Spatial) (j : Fin 3) :
        (A z).symm (EuclideanSpace.single j 1) = fragmentTranslationInverseAxis H z j :=
      congrArg (fun T : Spatial →L[ℝ] Spatial => T (EuclideanSpace.single j 1))
        (inverse_fragmentTranslationDifferential_eq r c y H hMap hSmooth A hA z)
    rw [kineticEnergy_fragmentTranslation_pullback_expression r c y hF hJ A hA ψ]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro i _
    simp only [hAxis]
    have hEntry (j : Fin 3) :
        (D s i j (formCoreToClosure n φ) : Positions n → ℂ) =ᵐ[volume] fun x =>
          fragmentTranslationCorrectedDerivative r c y φ.val s x i
            (fragmentTranslationInverseAxis H (x i) j) :=
      fragmentTranslationClosedDerivative_core_ae r c y H hSmooth hLip hJ hB φ s i j
    have hSquared (j : Fin 3) := (hEntry j).mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
    have hI (j : Fin 3) : Integrable (fun x => ‖fragmentTranslationCorrectedDerivative r c y φ.val s x i
        (fragmentTranslationInverseAxis H (x i) j)‖ ^ 2) :=
      (spinorL2_integrable_norm_sq (D s i j (formCoreToClosure n φ))).congr (hSquared j)
    change (∫ x, ∑ j : Fin 3, ‖fragmentTranslationCorrectedDerivative r c y φ.val s x i
        (fragmentTranslationInverseAxis H (x i) j)‖ ^ 2) =
      ∑ j : Fin 3, ‖D s i j (formCoreToClosure n φ)‖ ^ 2
    rw [integral_finset_sum Finset.univ (fun j _ => hI j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [spinorL2_norm_sq_eq_integral]
    exact integral_congr_ae ((hEntry j).symm.mono fun _ hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)

/-- The closed derivative norm is the integral of the explicit corrected
weak derivative built from the state and its Cartesian Sobolev jet. -/
theorem norm_sq_fragmentTranslationClosedDerivative_eq_integral (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial))
    (hLip : LipschitzWith 2 H.symm) (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    ‖fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u‖ ^ 2 =
      ∫ x, ‖(∑ k : Fin 3, fragmentTranslationInverseAxis H (x i) j k • u.val (s, some (i, k)) x) -
        fragmentTranslationLogCoefficient r c y H (x i) j • u.val (s, none) x‖ ^ 2 := by
  rw [spinorL2_norm_sq_eq_integral]
  exact integral_congr_ae ((fragmentTranslationClosedDerivative_ae r c y H hSmooth hLip hJ hB u s i j).mono
    fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)

end Isomerization
