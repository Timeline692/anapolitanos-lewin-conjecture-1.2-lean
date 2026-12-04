import Isomerization.FragmentTranslationCoreTransport
import Isomerization.FragmentTranslationCoulombPullback

open Function MeasureTheory
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The reference-coordinate derivative with its logarithmic Jacobian term
removed. Evaluation at the inverse differential gives the laboratory gradient. -/
def fragmentTranslationCorrectedDerivative (r : ℝ) (c y : ι → Spatial)
    (φ : Spinor n) (s : Spins n) (x : Positions n) (i : Fin n) (v : Spatial) : ℂ :=
  fderiv ℝ (φ s) x (Pi.single i v) -
    ((1 / 2 : ℝ) * fderiv ℝ (fun z => Real.log (fragmentTranslationSingleJacobian r c y z))
      (x i) v) • φ s x

/-- Exact kinetic energy of a transported smooth spinor, written on the
reference coordinates. The three inverse differential directions encode
the quadratic metric `A⁻¹ A⁻ᵀ`; the volume factor cancels the squared amplitude. -/
theorem kineticEnergy_fragmentTranslation_pullback_expression (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (ψ : FermionFormCore n) :
    kineticEnergy ψ.val = ∑ s, ∑ i, ∫ x, ∑ k : Fin 3,
      ‖fragmentTranslationCorrectedDerivative r c y (fragmentTranslationSpinorPullback r c y ψ.val)
        s x i ((A (x i)).symm (EuclideanSpace.single k 1))‖ ^ 2 := by
  unfold kineticEnergy electronKineticEnergy
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_fragmentTranslationPositions r c y hF hJ]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact jacobian_mul_norm_fderiv_fragmentTranslation_of_pullback_sq r c y hJ
    (fragmentTranslationSpinorPullback r c y ψ.val) ψ.val rfl s x i (EuclideanSpace.single k 1)
    (A (x i)) (hA (x i)) ((ψ.property.2 s).1.differentiable (by simp) _)

/-- Exact physical Coulomb energy after changing all electronic coordinates.
The nuclear positions are moved by the same map as the electrons. -/
theorem energyForm_fragmentTranslation_pullback_expression {m : Molecule}
    (Y : Configuration m) (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (ψ : FermionFormCore m.electrons) :
    let φ := fragmentTranslationSpinorPullback r c y ψ.val
    energyForm m (fragmentTranslationImageConfiguration r c y Y hF.injective) ψ.val =
      ∑ s, ∫ x, (∑ i, ∑ k : Fin 3, ‖fragmentTranslationCorrectedDerivative r c y φ
        s x i ((A (x i)).symm (EuclideanSpace.single k 1))‖ ^ 2) +
        fragmentTranslationCoulombPotential m Y r c y x * ‖φ s x‖ ^ 2 := by
  intro φ
  unfold energyForm
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_fragmentTranslationPositions r c y hF hJ]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  dsimp only
  rw [smul_add]
  congr 1
  · simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    exact jacobian_mul_norm_fderiv_fragmentTranslation_of_pullback_sq r c y hJ φ ψ.val rfl
      s x i (EuclideanSpace.single k 1) (A (x i)) (hA (x i)) ((ψ.property.2 s).1.differentiable (by simp) _)
  · rw [potential_fragmentTranslationImageConfiguration]
    change fragmentTranslationJacobian r c y x • (fragmentTranslationCoulombPotential m Y r c y x *
        ‖ψ.val s (fragmentTranslationPositions r c y x)‖ ^ 2) =
      fragmentTranslationCoulombPotential m Y r c y x *
        ‖Real.sqrt (fragmentTranslationJacobian r c y x) •
          ψ.val s (fragmentTranslationPositions r c y x)‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (fragmentTranslationJacobian_pos r c y hJ x).le, smul_eq_mul]
    ring

end Isomerization
