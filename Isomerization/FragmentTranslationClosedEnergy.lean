import Isomerization.FragmentTranslationClosedKinetic
import Isomerization.ClosedCoulombPotentialIntegral

open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 950000 in
/-- The exact full Coulomb form in the fixed reference coordinates. The
identity includes the displaced nuclear repulsion and holds for every
completed fermionic H¹ state. -/
theorem closedFragmentEnergyForm_fragmentTranslation_pullback {m : Molecule}
    (Y : Configuration m) (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hF : Function.Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (U : sobolevGraphClosure m.electrons →L[ℂ] sobolevGraphClosure m.electrons)
    (hCore : ∀ ψ, U (formCoreToClosure m.electrons ψ) =
      formCoreToClosure m.electrons (fragmentTranslationFormCore r c y H hMap hJ ψ))
    (hValues : ∀ u, formEmbedding m.electrons (U u) =
      fragmentTranslationFermionIsometry r c y hF hJ (formEmbedding m.electrons u))
    (u : sobolevGraphClosure m.electrons) :
    closedFragmentEnergyForm m (fragmentTranslationImageConfiguration r c y Y hF.injective) m.electrons u =
      (∑ s, ∑ i, ∑ j : Fin 3, ‖fragmentTranslationClosedDerivative r c y H hSmooth hLip
        hJ hB s i j (U u)‖ ^ 2) +
      ∑ s, ∫ x, fragmentTranslationCoulombPotential m Y r c y x * ‖(U u).val (s, none) x‖ ^ 2 := by
  let Z := fragmentTranslationImageConfiguration r c y Y hF.injective
  have hKin := closedKinetic_fragmentTranslation_pullback r c y H hMap hSmooth hLip hJ hB A hA U hCore u
  have hBare : (∑ s : Spins m.electrons, ∑ i : Fin m.electrons, ∑ j : Fin 3,
      ∫ x, ‖u.val (s, some (i, j)) x‖ ^ 2) = ‖u‖ ^ 2 - closedMass u := by
    rw [closedGraph_norm_sq_eq_mass_add_derivative_integrals, add_sub_cancel_left]
  change closedFragmentEnergyForm m Z m.electrons u = _
  rw [closedFragmentEnergyForm_eq_kinetic_add_potential m Z u, hBare, hKin]
  congr 1
  have hPot := sum_integral_fragmentTranslationCoulombPotential Y r c y hF hJ (formEmbedding m.electrons u).val
  have hOut : (formEmbedding m.electrons (U u)).val =
      fragmentTranslationAmbientPullback r c y hF hJ (formEmbedding m.electrons u).val :=
    congrArg Subtype.val (hValues u)
  rw [← hOut] at hPot
  exact hPot

end Isomerization
