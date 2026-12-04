import Isomerization.PhysicalFragmentProductGap
import Isomerization.ClusterComplementSpinSlices
import Isomerization.SpinorProductSliceCoefficients
import Isomerization.ProductGapWithGroundProjection

open MeasureTheory Filter
open scoped BigOperators ContDiff InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- A right frozen electronic slice with its native product-space spin indexing. -/
def fermionCoreOfRightSlice (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y))
    (s : Spins S.card) (x : Positions S.card) : FermionFormCore (n - S.card) :=
  ⟨rightSliceClusterSpinor S ψ s x, rightSliceClusterSpinor_antisymmetric S ψ hanti s x,
    rightSliceClusterSpinor_smooth S ψ hψ s x⟩

theorem smoothSpinorProductL2_rightGroundCoefficientOfBinding_ae (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hb : FragmentBindingCondition m Y (n - S.card)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y))
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y (n - S.card)))) :
    ((l2ProductTensorRight (coulombGroundBasisJointOfBinding m Y hb i)).adjoint
      (smoothSpinorProductL2 S ψ hψ) : Spins S.card × Positions S.card → ℂ) =ᵐ[
      spinPositionMeasure S.card] fun w => inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i)
        (fermionCoreToL2 (n - S.card) (fermionCoreOfRightSlice S ψ hψ hanti w.1 w.2)) := by
  let f (w : Spins S.card × Positions S.card) :=
    fermionCoreToL2 (n - S.card) (fermionCoreOfRightSlice S ψ hψ hanti w.1 w.2)
  exact spinorL2ClusterSplit_rightCoefficient_ae S (coulombGroundBasisVectorOfBinding m Y hb i).val
    (smoothSpinorAmbientL2 ψ hψ) ψ (smoothSpinorAmbientL2_ae ψ hψ) (fun w => (f w).val)
    (fun w t => fermionCoreToL2_coe (fermionCoreOfRightSlice S ψ hψ hanti w.1 w.2) t)

theorem smoothSpinorProductL2_rightGroundCoefficient_ae (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hnZ : n - S.card ≤ m.electrons) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y))
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y (n - S.card)))) :
    ((l2ProductTensorRight (coulombGroundBasisJoint m Y hnZ i)).adjoint
      (smoothSpinorProductL2 S ψ hψ) : Spins S.card × Positions S.card → ℂ) =ᵐ[
      spinPositionMeasure S.card] fun w => inner ℂ (coulombGroundBasisVector m Y hnZ i)
        (fermionCoreToL2 (n - S.card) (fermionCoreOfRightSlice S ψ hψ hanti w.1 w.2)) :=
  smoothSpinorProductL2_rightGroundCoefficientOfBinding_ae m Y S (fragmentBindingCondition_of_le_charge m Y hnZ)
    ψ hψ hanti i

set_option maxHeartbeats 1000000 in
/-- The right restricted energy controls the actual right product-space
defect for the isolated Coulomb ground basis. -/
theorem restrictedFragmentEnergy_ge_rightBoundGroundProductDefect_of_gap (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hb : FragmentBindingCondition m Y (n - S.card)) (g : ℝ)
    (hgap : BoundFragmentGroundBasisGap m Y hb g)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y)) :
    let z := smoothSpinorProductL2 S ψ hψ
    g * (‖z‖ ^ 2 - ∑ i, ‖(l2ProductTensorRight (coulombGroundBasisJointOfBinding m Y hb i)).adjoint z‖ ^ 2) ≤
      restrictedFragmentEnergy m Y Sᶜ ψ - fragmentGroundEnergy m Y (n - S.card) * mass ψ := by
  let z := smoothSpinorProductL2 S ψ hψ
  let E := fragmentGroundEnergy m Y (n - S.card)
  let c i := (l2ProductTensorRight (coulombGroundBasisJointOfBinding m Y hb i)).adjoint z
  let ms (s : Spins S.card) (x : Positions S.card) := mass (rightSliceClusterSpinor S ψ s x)
  let e (s : Spins S.card) (x : Positions S.card) :=
    unnormalizedFragmentEnergyForm m Y (n - S.card) (rightSliceClusterSpinor S ψ s x) - E * ms s x
  have hm (s) : Integrable (ms s) := integrable_rightSliceClusterSpinor_mass S ψ hψ s
  have he (s) : Integrable (e s) :=
    (integrable_rightSliceClusterSpinor_energy m Y S ψ hψ s).sub ((hm s).const_mul E)
  have hmass : (∑ s, ∫ x, ms s x) = ‖z‖ ^ 2 :=
    (mass_eq_integral_rightSlices S ψ hψ).symm.trans (smoothSpinorProductL2_norm_sq S ψ hψ).symm
  have hEval (s : Spins S.card) : ∀ᵐ x : Positions S.card ∂volume, ∀ i,
      c i (s, x) = inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i)
        (fermionCoreToL2 (n - S.card) (fermionCoreOfRightSlice S ψ hψ hanti s x)) := by
    apply ae_all_iff.mpr
    intro i
    exact ae_count_prod_slice (smoothSpinorProductL2_rightGroundCoefficientOfBinding_ae m Y S hb ψ hψ hanti i) s
  have hpoint (s : Spins S.card) : ∀ᵐ x : Positions S.card ∂volume,
      g * (ms s x - ∑ i, ‖c i (s, x)‖ ^ 2) ≤ e s x := by
    filter_upwards [hEval s] with x hx
    simp_rw [hx]
    exact hgap (fermionCoreOfRightSlice S ψ hψ hanti s x)
  have hle := productSliceGap_of_ae_coefficients c ms e hm he hmass hpoint
  have heq : (∑ s, ∫ x, e s x) = restrictedFragmentEnergy m Y Sᶜ ψ - E * mass ψ := by
    rw [restrictedFragmentEnergy_eq_integral_rightSlices m Y S ψ hψ, mass_eq_integral_rightSlices S ψ hψ,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← integral_const_mul, ← integral_sub (integrable_rightSliceClusterSpinor_energy m Y S ψ hψ s)
      ((hm s).const_mul E)]
  exact hle.trans_eq heq

theorem restrictedFragmentEnergy_ge_rightGroundProductDefect_of_gap (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (hnZ : n - S.card ≤ m.electrons) (g : ℝ) (hgap : FragmentGroundBasisGap m Y hnZ g)
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y)) :
    let z := smoothSpinorProductL2 S ψ hψ
    g * (‖z‖ ^ 2 - ∑ i, ‖(l2ProductTensorRight (coulombGroundBasisJoint m Y hnZ i)).adjoint z‖ ^ 2) ≤
      restrictedFragmentEnergy m Y Sᶜ ψ - fragmentGroundEnergy m Y (n - S.card) * mass ψ :=
  restrictedFragmentEnergy_ge_rightBoundGroundProductDefect_of_gap m Y S
    (fragmentBindingCondition_of_le_charge m Y hnZ) g hgap ψ hψ hanti

/-- The squared norm of the projection onto the finite product of the two
isolated ground eigenspaces. -/
def twoFragmentGroundWeightOfBinding (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (z : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))) : ℝ :=
  ∑ i, ∑ j, ‖inner ℂ (l2ProductTensor (coulombGroundBasisJointOfBinding m₁ Y₁ hb₁ i)
    (coulombGroundBasisJointOfBinding m₂ Y₂ hb₂ j)) z‖ ^ 2

def twoFragmentGroundWeight (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ m₁.electrons) (hnZ₂ : n - S.card ≤ m₂.electrons)
    (z : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))) : ℝ :=
  twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S (fragmentBindingCondition_of_le_charge m₁ Y₁ hnZ₁)
    (fragmentBindingCondition_of_le_charge m₂ Y₂ hnZ₂) z

theorem twoFragmentGroundWeightOfBinding_smul (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (a : ℂ) (z : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))) :
    twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (a • z) =
      ‖a‖ ^ 2 * twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ z := by
  simp only [twoFragmentGroundWeightOfBinding, inner_smul_right, norm_mul, mul_pow, ← Finset.mul_sum]

theorem twoFragmentGroundWeight_smul (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ m₁.electrons) (hnZ₂ : n - S.card ≤ m₂.electrons) (a : ℂ)
    (z : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))) :
    twoFragmentGroundWeight m₁ Y₁ m₂ Y₂ S hnZ₁ hnZ₂ (a • z) =
      ‖a‖ ^ 2 * twoFragmentGroundWeight m₁ Y₁ m₂ Y₂ S hnZ₁ hnZ₂ z :=
  twoFragmentGroundWeightOfBinding_smul m₁ Y₁ m₂ Y₂ S (fragmentBindingCondition_of_le_charge m₁ Y₁ hnZ₁)
    (fragmentBindingCondition_of_le_charge m₂ Y₂ hnZ₂) a z

theorem continuous_twoFragmentGroundWeightOfBinding (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    Continuous (twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂) := by
  unfold twoFragmentGroundWeightOfBinding
  exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    (continuous_const.inner continuous_id).norm.pow 2

theorem continuous_twoFragmentGroundWeight (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ m₁.electrons) (hnZ₂ : n - S.card ≤ m₂.electrons) :
    Continuous (twoFragmentGroundWeight m₁ Y₁ m₂ Y₂ S hnZ₁ hnZ₂) :=
  continuous_twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S (fragmentBindingCondition_of_le_charge m₁ Y₁ hnZ₁)
    (fragmentBindingCondition_of_le_charge m₂ Y₂ hnZ₂)

/-- A gap on the smooth decoupled product, with the product of the isolated
ground eigenspaces removed from the physical mass. -/
def BoundDecoupledFragmentProductGap (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (g : ℝ) : Prop :=
    ∀ (ψ : Spinor n)
      (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)),
      (∀ t y, antisymmetric (sliceClusterSpinor S ψ t y)) →
      (∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y)) →
      g * (mass ψ - twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (smoothSpinorProductL2 S ψ hψ)) ≤
        decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ -
        (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)) * mass ψ

def DecoupledFragmentProductGap (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ m₁.electrons) (hnZ₂ : n - S.card ≤ m₂.electrons) (g : ℝ) : Prop :=
  BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S (fragmentBindingCondition_of_le_charge m₁ Y₁ hnZ₁)
    (fragmentBindingCondition_of_le_charge m₂ Y₂ hnZ₂) g

theorem boundDecoupledFragmentProductGap_of_fragment_gaps (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (h₁ : BoundFragmentGroundBasisGap m₁ Y₁ hb₁ g₁) (h₂ : BoundFragmentGroundBasisGap m₂ Y₂ hb₂ g₂) :
    BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (min g₁ g₂) := by
  intro ψ hψ hanti₁ hanti₂
  have h := l2Product_excess_ge_min_gap_mul_groundProjection_defect (coulombGroundBasisJointOfBinding m₁ Y₁ hb₁)
    (coulombGroundBasisJointOfBinding m₂ Y₂ hb₂) (coulombGroundBasisJointOfBinding_orthonormal m₁ Y₁ hb₁)
    (coulombGroundBasisJointOfBinding_orthonormal m₂ Y₂ hb₂) (smoothSpinorProductL2 S ψ hψ)
    hg₁ hg₂ (restrictedFragmentEnergy_ge_leftBoundGroundProductDefect_of_gap m₁ Y₁ S hb₁ g₁ h₁ ψ hψ hanti₁)
      (restrictedFragmentEnergy_ge_rightBoundGroundProductDefect_of_gap m₂ Y₂ S hb₂ g₂ h₂ ψ hψ hanti₂)
  rw [smoothSpinorProductL2_norm_sq] at h
  unfold decoupledTwoFragmentEnergy twoFragmentGroundWeightOfBinding
  linarith only [h]

theorem decoupledFragmentProductGap_of_fragment_gaps (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ m₁.electrons) (hnZ₂ : n - S.card ≤ m₂.electrons)
    {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (h₁ : FragmentGroundBasisGap m₁ Y₁ hnZ₁ g₁) (h₂ : FragmentGroundBasisGap m₂ Y₂ hnZ₂ g₂) :
    DecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hnZ₁ hnZ₂ (min g₁ g₂) :=
  boundDecoupledFragmentProductGap_of_fragment_gaps m₁ Y₁ m₂ Y₂ S
    (fragmentBindingCondition_of_le_charge m₁ Y₁ hnZ₁) (fragmentBindingCondition_of_le_charge m₂ Y₂ hnZ₂)
    hg₁ hg₂ h₁ h₂

theorem exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    ∃ g > 0, BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g := by
  obtain ⟨g₁, hg₁, h₁⟩ := exists_boundFragmentGroundBasis_gap_on_core m₁ Y₁ hb₁
  obtain ⟨g₂, hg₂, h₂⟩ := exists_boundFragmentGroundBasis_gap_on_core m₂ Y₂ hb₂
  exact ⟨min g₁ g₂, lt_min hg₁ hg₂,
    boundDecoupledFragmentProductGap_of_fragment_gaps m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hg₁.le hg₂.le h₁ h₂⟩

theorem exists_decoupledTwoFragmentEnergy_ge_productGroundDefect (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ m₁.electrons) (hnZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ g > 0, DecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hnZ₁ hnZ₂ g :=
  exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Y₁ m₂ Y₂ S
    (fragmentBindingCondition_of_le_charge m₁ Y₁ hnZ₁) (fragmentBindingCondition_of_le_charge m₂ Y₂ hnZ₂)

end Isomerization
