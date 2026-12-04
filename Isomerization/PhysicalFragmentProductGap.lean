import Isomerization.FragmentGroundBasis
import Isomerization.DecoupledFragmentEnergy
import Isomerization.ProductSliceGap
import Isomerization.SpinorProductL2

open MeasureTheory Filter
open scoped BigOperators ContDiff InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The isolated ground vectors represented as scalar spin-position L² states. -/
def coulombGroundBasisJointOfBinding (m : Molecule) (Y : Configuration m) (hb : FragmentBindingCondition m Y n)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) : SpinPositionL2 n :=
  spinorAmbientL2ToL2 n (coulombGroundBasisVectorOfBinding m Y hb i).val

def coulombGroundBasisJoint (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) : SpinPositionL2 n :=
  coulombGroundBasisJointOfBinding m Y (fragmentBindingCondition_of_le_charge m Y hnZ) i

theorem coulombGroundBasisJointOfBinding_orthonormal (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n) : Orthonormal ℂ (coulombGroundBasisJointOfBinding m Y hb) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [coulombGroundBasisJointOfBinding, coulombGroundBasisJointOfBinding, spinorAmbientL2ToL2_inner]
  exact (orthonormal_iff_ite.mp (coulombGroundBasisVectorOfBinding_orthonormal m Y hb)) i j

theorem coulombGroundBasisJoint_orthonormal (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    Orthonormal ℂ (coulombGroundBasisJoint m Y hnZ) :=
  coulombGroundBasisJointOfBinding_orthonormal m Y (fragmentBindingCondition_of_le_charge m Y hnZ)

/-- Encode a smooth spinor as one vector in the product of the two fragment
spin-position spaces. The input need not be globally antisymmetric. -/
def smoothSpinorProductL2 (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))) :=
  spinorL2ClusterSplit S (smoothSpinorAmbientL2 ψ hψ)

theorem smoothSpinorProductL2_norm_sq (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    ‖smoothSpinorProductL2 S ψ hψ‖ ^ 2 = mass ψ := by
  rw [smoothSpinorProductL2, LinearIsometry.norm_map, smoothSpinorAmbientL2_norm_sq]

/-- The partial tensor coefficient of the product state is the physical
ground-basis coefficient of the corresponding frozen fragment. -/
theorem smoothSpinorProductL2_leftGroundCoefficientOfBinding_ae (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hb : FragmentBindingCondition m Y S.card) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y))
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y S.card))) :
    ((l2ProductTensorLeft (coulombGroundBasisJointOfBinding m Y hb i)).adjoint
      (smoothSpinorProductL2 S ψ hψ) : Spins (n - S.card) × Positions (n - S.card) → ℂ) =ᵐ[
      spinPositionMeasure (n - S.card)] fun w => inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i)
        (fermionCoreToL2 S.card (fermionCoreOfSlice S ψ hψ w.1 w.2 (hanti w.1 w.2))) := by
  let A := Spins S.card × Positions S.card
  let X := Spins (n - S.card) × Positions (n - S.card)
  let μ := spinPositionMeasure S.card
  let ν := spinPositionMeasure (n - S.card)
  let z := smoothSpinorProductL2 S ψ hψ
  let a := coulombGroundBasisJointOfBinding m Y hb i
  let f (w : X) := fermionCoreToL2 S.card (fermionCoreOfSlice S ψ hψ w.1 w.2 (hanti w.1 w.2))
  have hZ : (z : A × X → ℂ) =ᵐ[μ.prod ν] fun p => sliceClusterSpinor S ψ p.2.1 p.2.2 p.1.1 p.1.2 :=
    spinorL2ClusterSplit_of_ae S (smoothSpinorAmbientL2 ψ hψ) ψ (smoothSpinorAmbientL2_ae ψ hψ)
  let hSwap : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hZSlice : ∀ᵐ w ∂ν, ∀ᵐ p ∂μ, z (p, w) = sliceClusterSpinor S ψ w.1 w.2 p.1 p.2 :=
    Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae hZ)
  refine (l2ProductTensorLeft_adjoint_ae_integral a z).trans ?_
  filter_upwards [hZSlice] with w hw
  let F := spinorAmbientL2ToL2 S.card (f w).val
  have hF : (F : A → ℂ) =ᵐ[μ] fun p => sliceClusterSpinor S ψ w.1 w.2 p.1 p.2 :=
    spinorAmbientL2ToL2_of_ae _ _ (fermionCoreToL2_coe (fermionCoreOfSlice S ψ hψ w.1 w.2 (hanti w.1 w.2)))
  calc
    _ = ∫ p, inner ℂ (a p) (F p) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hw, hF] with p hp hfp
      rw [hp, hfp]
    _ = inner ℂ a F := (MeasureTheory.L2.inner_def a F).symm
    _ = _ := spinorAmbientL2ToL2_inner _ _

theorem smoothSpinorProductL2_leftGroundCoefficient_ae (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hnZ : S.card ≤ m.electrons) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y))
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y S.card))) :
    ((l2ProductTensorLeft (coulombGroundBasisJoint m Y hnZ i)).adjoint
      (smoothSpinorProductL2 S ψ hψ) : Spins (n - S.card) × Positions (n - S.card) → ℂ) =ᵐ[
      spinPositionMeasure (n - S.card)] fun w => inner ℂ (coulombGroundBasisVector m Y hnZ i)
        (fermionCoreToL2 S.card (fermionCoreOfSlice S ψ hψ w.1 w.2 (hanti w.1 w.2))) :=
  smoothSpinorProductL2_leftGroundCoefficientOfBinding_ae m Y S (fragmentBindingCondition_of_le_charge m Y hnZ)
    ψ hψ hanti i

/-- The actual isolated Coulomb gap bounds the left product-space defect
using the finite physical ground basis, with both spin and position counted. -/
theorem restrictedFragmentEnergy_ge_leftBoundGroundProductDefect_of_gap (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hb : FragmentBindingCondition m Y S.card) (g : ℝ)
    (hgap : BoundFragmentGroundBasisGap m Y hb g)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y)) :
    let z := smoothSpinorProductL2 S ψ hψ
    g * (‖z‖ ^ 2 - ∑ i, ‖(l2ProductTensorLeft (coulombGroundBasisJointOfBinding m Y hb i)).adjoint z‖ ^ 2) ≤
      restrictedFragmentEnergy m Y S ψ - fragmentGroundEnergy m Y S.card * mass ψ := by
  let z := smoothSpinorProductL2 S ψ hψ
  let E := fragmentGroundEnergy m Y S.card
  let c i := (l2ProductTensorLeft (coulombGroundBasisJointOfBinding m Y hb i)).adjoint z
  let ms (t : Spins (n - S.card)) (y : Positions (n - S.card)) := mass (sliceClusterSpinor S ψ t y)
  let e (t : Spins (n - S.card)) (y : Positions (n - S.card)) :=
    unnormalizedFragmentEnergyForm m Y S.card (sliceClusterSpinor S ψ t y) - E * ms t y
  have hm (t) : Integrable (ms t) := integrable_sliceClusterSpinor_mass S ψ hψ t
  have he (t) : Integrable (e t) :=
    (integrable_sliceClusterSpinor_energy m Y S ψ hψ t).sub ((hm t).const_mul E)
  have hmass : (∑ t, ∫ y, ms t y) = ‖z‖ ^ 2 :=
    (mass_eq_integral_slices S ψ hψ).symm.trans (smoothSpinorProductL2_norm_sq S ψ hψ).symm
  have hEval (t : Spins (n - S.card)) : ∀ᵐ y : Positions (n - S.card) ∂volume, ∀ i,
      c i (t, y) = inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i)
        (fermionCoreToL2 S.card (fermionCoreOfSlice S ψ hψ t y (hanti t y))) := by
    apply ae_all_iff.mpr
    intro i
    exact ae_count_prod_slice (smoothSpinorProductL2_leftGroundCoefficientOfBinding_ae m Y S hb ψ hψ hanti i) t
  have hpoint (t : Spins (n - S.card)) : ∀ᵐ y : Positions (n - S.card) ∂volume,
      g * (ms t y - ∑ i, ‖c i (t, y)‖ ^ 2) ≤ e t y := by
    filter_upwards [hEval t] with y hy
    simp_rw [hy]
    exact hgap (fermionCoreOfSlice S ψ hψ t y (hanti t y))
  have hle := productSliceGap_of_ae_coefficients c ms e hm he hmass hpoint
  have heq : (∑ t, ∫ y, e t y) = restrictedFragmentEnergy m Y S ψ - E * mass ψ := by
    rw [restrictedFragmentEnergy_eq_integral_slices m Y S ψ hψ, mass_eq_integral_slices S ψ hψ,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← integral_const_mul, ← integral_sub (integrable_sliceClusterSpinor_energy m Y S ψ hψ t)
      ((hm t).const_mul E)]
  exact hle.trans_eq heq

theorem restrictedFragmentEnergy_ge_leftGroundProductDefect_of_gap (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hnZ : S.card ≤ m.electrons) (g : ℝ) (hgap : FragmentGroundBasisGap m Y hnZ g)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y)) :
    let z := smoothSpinorProductL2 S ψ hψ
    g * (‖z‖ ^ 2 - ∑ i, ‖(l2ProductTensorLeft (coulombGroundBasisJoint m Y hnZ i)).adjoint z‖ ^ 2) ≤
      restrictedFragmentEnergy m Y S ψ - fragmentGroundEnergy m Y S.card * mass ψ :=
  restrictedFragmentEnergy_ge_leftBoundGroundProductDefect_of_gap m Y S
    (fragmentBindingCondition_of_le_charge m Y hnZ) g hgap ψ hψ hanti

end Isomerization
