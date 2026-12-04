import Isomerization.FullProductFormDomain
import Isomerization.OccupationProductComplement

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

abbrev FullProductJointL2 (S : Finset (Fin n)) :=
  Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))

private theorem clusterInsidePermutation_mem_iff (S : Finset (Fin n))
    (p : Equiv.Perm (Fin S.card)) (i : Fin n) : clusterInsidePermutation S p i ∈ S ↔ i ∈ S := by
  by_cases hi : i ∈ S
  · rw [clusterInsidePermutation_apply_inside S p ⟨i, hi⟩]
    exact iff_of_true ((clusterInsideIndex S).symm (p (clusterInsideIndex S ⟨i, hi⟩))).property hi
  · rw [clusterInsidePermutation_apply_outside S p hi]

theorem fullProductCore_leftSlice_antisymmetric (S : Finset (Fin n)) (ψ : FullProductFormCore S)
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
    antisymmetric (sliceClusterSpinor S ψ.val t y) := by
  apply sliceClusterSpinor_antisymmetric_of_inside
  intro p s x
  simpa only [clusterInsidePermutation_sign] using
    ψ.property.1 (clusterInsidePermutation S p) (clusterInsidePermutation_mem_iff S p) s x

theorem fullProductCore_rightSlice_antisymmetric (S : Finset (Fin n)) (ψ : FullProductFormCore S)
    (t : Spins (n - Sᶜ.card)) (y : Positions (n - Sᶜ.card)) :
    antisymmetric (sliceClusterSpinor Sᶜ ψ.val t y) := by
  apply sliceClusterSpinor_antisymmetric_of_inside
  intro p s x
  have hp (i : Fin n) : clusterInsidePermutation Sᶜ p i ∈ S ↔ i ∈ S := by
    simpa only [Finset.mem_compl, not_not] using not_congr (clusterInsidePermutation_mem_iff Sᶜ p i)
  simpa only [clusterInsidePermutation_sign] using ψ.property.1 (clusterInsidePermutation Sᶜ p) hp s x

/-- Full product graph states in the same physical product coordinates as
the normalized representative of a closed occupation state. -/
def fullProductJointEmbedding (S : Finset (Fin n)) : fullProductFormDomain S →L[ℂ]
    Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))) :=
  (spinorL2ClusterSplit S).toContinuousLinearMap.comp (fullProductAmbientEmbedding S)

theorem fullProductJointEmbedding_core (S : Finset (Fin n)) (ψ : FullProductFormCore S) :
    fullProductJointEmbedding S (fullProductCoreToClosure S ψ) = smoothSpinorProductL2 S ψ.val ψ.property.2 := by
  change spinorL2ClusterSplit S (fullProductAmbientEmbedding S (fullProductCoreToClosure S ψ)) = _
  rw [fullProductAmbientEmbedding_core]
  rfl

theorem fullProductFormMass_eq_norm_sq_jointEmbedding (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    fullProductFormMass S u = ‖fullProductJointEmbedding S u‖ ^ 2 := by
  rw [fullProductFormMass_eq_norm_sq_ambientEmbedding]
  change _ = ‖spinorL2ClusterSplit S (fullProductAmbientEmbedding S u)‖ ^ 2
  rw [LinearIsometry.norm_map]

theorem fullProductJointEmbedding_injective (S : Finset (Fin n)) :
    Function.Injective (fullProductJointEmbedding S) :=
  (spinorL2ClusterSplit S).injective.comp (fullProductAmbientEmbedding_injective S)

/-- Extension of the physical gap inequality from separately antisymmetric
smooth spinors to the closed full-space graph. -/
theorem fullProductForm_massGap_of_core (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (F : fullProductFormDomain S → ℝ) (hF : Continuous F)
    (hCore : ∀ ψ : FullProductFormCore S, F (fullProductCoreToClosure S ψ) =
      decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ.val -
        (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)) * mass ψ.val)
    {g : ℝ} (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g)
    (u : fullProductFormDomain S) :
    g * (fullProductFormMass S u -
      twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (fullProductJointEmbedding S u)) ≤ F u := by
  have hMass : Continuous (fullProductFormMass S) := by
    convert (fullProductJointEmbedding S).continuous.norm.pow 2 using 1
    exact funext (fullProductFormMass_eq_norm_sq_jointEmbedding S)
  refine (fullProductCoreToClosure_denseRange S).induction_on u ?_ ?_
  · exact isClosed_le (continuous_const.mul (hMass.sub
      ((continuous_twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂).comp
        (fullProductJointEmbedding S).continuous))) hF
  · intro ψ
    rw [fullProductFormMass_core, fullProductJointEmbedding_core, hCore]
    exact hGap ψ.val ψ.property.2 (fullProductCore_leftSlice_antisymmetric S ψ)
      (fullProductCore_rightSlice_antisymmetric S ψ)

/-- The closed graph complement of the actual product ground tensor span. -/
def fullProductGroundComplementFormDomain (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    Submodule ℂ (fullProductFormDomain S) :=
  (twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂)ᗮ.comap
    (fullProductJointEmbedding S).toLinearMap

theorem isClosed_fullProductGroundComplementFormDomain (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    IsClosed (fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂ : Set (fullProductFormDomain S)) :=
  (Submodule.isClosed_orthogonal _).preimage (fullProductJointEmbedding S).continuous

theorem fullProductGroundComplementFormDomain_weight_zero (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {u : fullProductFormDomain S} (hu : u ∈ fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :
    twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (fullProductJointEmbedding S u) = 0 :=
  twoFragmentGroundWeightOfBinding_eq_zero_of_mem_orthogonal m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hu

end Isomerization
