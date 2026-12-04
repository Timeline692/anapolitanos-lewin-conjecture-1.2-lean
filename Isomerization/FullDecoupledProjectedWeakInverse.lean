import Isomerization.FullDecoupledGroundInverse
import Isomerization.ProductCutoffProjection

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

section GroundProjection

variable (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
  (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
  (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))

local notation "H" => FullProductJointL2 S
local notation "P" => twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂

/-- The actual orthogonal projection onto the isolated full-space ground
tensor span, in the same product L² as the physical inverse. -/
def fullProductGroundProjection : H →L[ℂ] H :=
  l2ProductTensorProjection (coulombGroundBasisJointOfBinding m₁ Y₁ hb₁)
    (coulombGroundBasisJointOfBinding m₂ Y₂ hb₂)

theorem range_fullProductGroundProjection :
    LinearMap.range (fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂).toLinearMap = P :=
  range_l2ProductTensorProjection _ _

theorem sub_fullProductGroundProjection_mem_orthogonal (x : H) :
    x - fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ x ∈ Pᗮ :=
  sub_l2ProductTensorProjection_mem_orthogonal _ _ x

theorem fullProductGroundProjection_inner (x y : H) :
    inner ℂ (fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ x) y =
      inner ℂ x (fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ y) :=
  l2ProductTensorProjection_inner _ _ x y

end GroundProjection

set_option maxHeartbeats 2000000 in
/-- Testing the complementary weak inverse against all form-domain vectors
projects the forcing off the isolated product ground space. -/
theorem fullDecoupledGroundComplement_weak_eq_projectedForce (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    let P := twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := fullProductJointEmbedding S
    let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
    (∀ p ∈ P, ∃ w : fullProductFormDomain S, J w = p ∧ ∀ v, F v w = 0) →
    ∀ (u : Q) (f : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))),
      (∀ v : Q, F v.val u.val = inner ℂ (J v.val) f) →
      ∀ v : fullProductFormDomain S,
        F v u.val = inner ℂ (J v) (f - fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ f) := by
  let P := twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let J := fullProductJointEmbedding S
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
  let proj := fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  dsimp only
  intro hLift u f hInv v
  have hp : proj (J v) ∈ P := by
    change proj (J v) ∈ twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    rw [← range_fullProductGroundProjection]
    exact ⟨J v, rfl⟩
  obtain ⟨w, hw, hNull⟩ := hLift (proj (J v)) hp
  have hJ : J (v - w) = J v - proj (J v) := by rw [map_sub, hw]
  have hRem : v - w ∈ Q := by
    change J (v - w) ∈ Pᗮ
    rw [hJ]
    exact sub_fullProductGroundProjection_mem_orthogonal m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (J v)
  have hZero : F w u.val = 0 := by
    have h := fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S
      (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) u.val w
    change conj (F u.val w) = F w u.val at h
    rw [hNull u.val, map_zero] at h
    exact h.symm
  have hTest := hInv ⟨v - w, hRem⟩
  change F (v - w) u.val = inner ℂ (J (v - w)) f at hTest
  rw [map_sub, ContinuousLinearMap.sub_apply, hZero, sub_zero, hJ, inner_sub_left] at hTest
  change F v u.val = inner ℂ (J v) (f - proj f)
  rw [inner_sub_right, ← fullProductGroundProjection_inner m₁ Y₁ m₂ Y₂ S hb₁ hb₂]
  exact hTest

end Isomerization
