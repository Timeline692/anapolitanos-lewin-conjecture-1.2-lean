import Isomerization.FullDecoupledForm
import Isomerization.FullProductGroundProjection
import Isomerization.PhysicalMassResolvent

open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The sum of the isolated ground energies for a fixed electronic split. -/
def fullProductGroundEnergy (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) : ℝ :=
  fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)

/-- The positive lower bound for the closed decoupled form outside the
actual physical product ground span. -/
theorem fullDecoupledGroundComplement_massGap (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g : ℝ} (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g)
    (u : fullProductFormDomain S) (hu : u ∈ fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :
    g * fullProductFormMass S u ≤
      (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) u u).re := by
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have h := fullProductForm_massGap_of_core m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (fun v => (F v v).re)
    (Complex.continuous_re.comp (F.continuous.clm_apply continuous_id))
    (fullDecoupledAtEnergyPair_core_diag m₁ Y₁ m₂ Y₂ S E) hGap u
  rw [fullProductGroundComplementFormDomain_weight_zero m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hu, sub_zero] at h
  exact h

/-- A graph coercivity constant controlled by the physical mass gap and
the canonical configuration-independent form shift. -/
def fullDecoupledComplementCoercivity (m₁ m₂ : Molecule) (n : ℕ) (E g : ℝ) : ℝ :=
  (2 * (1 + max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0 / g))⁻¹

theorem fullDecoupledComplementCoercivity_pos (m₁ m₂ : Molecule) (n : ℕ) (E : ℝ)
    {g : ℝ} (hg : 0 < g) : 0 < fullDecoupledComplementCoercivity m₁ m₂ n E g := by
  unfold fullDecoupledComplementCoercivity
  have hK : 0 ≤ max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0 := le_max_right _ _
  positivity

theorem fullDecoupledAtEnergyPair_graph_coercive_of_massGap (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (E : ℝ)
    {g : ℝ} (hg : 0 < g) (u : fullProductFormDomain S)
    (hGap : g * fullProductFormMass S u ≤ (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u u).re) :
    fullDecoupledComplementCoercivity m₁ m₂ n E g * ‖u‖ ^ 2 ≤
      (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u u).re := by
  let X := (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u u).re
  let β := E + (fullDecoupledFormShift m₁ m₂ n + 1)
  let K := max β 0
  have hK : 0 ≤ K := le_max_right _ _
  have hM : 0 ≤ fullProductFormMass S u := by rw [fullProductFormMass_eq_norm_sq_jointEmbedding]; positivity
  have hMass : fullProductFormMass S u ≤ X / g := (le_div_iff₀ hg).mpr (by rw [mul_comm]; exact hGap)
  have hHalf : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (1 + K / g) * X := calc
    _ ≤ (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (-(fullDecoupledFormShift m₁ m₂ n + 1)) u u).re :=
      fullDecoupledAtEnergyPair_coercive m₁ Y₁ m₂ Y₂ S u
    _ = X + β * fullProductFormMass S u := fullDecoupledAtEnergyPair_shift_diag m₁ Y₁ m₂ Y₂ S E u
    _ ≤ X + K * fullProductFormMass S u :=
      add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) X
    _ ≤ X + K * (X / g) := add_le_add_left (mul_le_mul_of_nonneg_left hMass hK) X
    _ = _ := by ring
  change (2 * (1 + K / g))⁻¹ * ‖u‖ ^ 2 ≤ X
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * (1 + K / g))]
  linarith only [hHalf, show (1 + K / g) * X * 2 = X * (2 * (1 + K / g)) by ring]

theorem norm_fullProductJointEmbedding_apply_le (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    ‖fullProductJointEmbedding S u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← fullProductFormMass_eq_norm_sq_jointEmbedding, fullProductFormDomain_norm_sq]
  apply le_add_of_nonneg_right
  unfold fullProductFormKineticEnergy
  positivity

set_option maxHeartbeats 3500000 in
/-- The true full-space decoupled Coulomb weak inverse on the orthogonal
complement of its isolated product ground space. The source lives in the
physical product L², and the solution is a vector of the completed graph. -/
theorem exists_fullDecoupledGroundComplement_weakInverse_of_gap (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g : ℝ} (hg : 0 < g) (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g) :
    let H := Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := (fullProductJointEmbedding S).comp Q.subtypeL
    ∃ U : H →L[ℂ] Q,
      (∀ f (v : Q), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v.val (U f).val = inner ℂ (J v) f) ∧
      ‖J.comp U‖ ≤ g⁻¹ ∧ ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹ := by
  let H := Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : InnerProductSpace ℂ Q := Submodule.innerProductSpace Q
  letI : CompleteSpace Q := (isClosed_fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂).completeSpace_coe
  let j : Q →L[ℂ] fullProductFormDomain S := Q.subtypeL
  let J : Q →L[ℂ] H := (fullProductJointEmbedding S).comp j
  let F : fullProductFormDomain S →L⋆[ℂ] fullProductFormDomain S →L[ℂ] ℂ :=
    fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let B : Q →L⋆[ℂ] Q →L[ℂ] ℂ := ((F.flip.comp j).flip).comp j
  let c := fullDecoupledComplementCoercivity m₁ m₂ n E g
  have hc : 0 < c := fullDecoupledComplementCoercivity_pos m₁ m₂ n E hg
  have hM (v : Q) : g * fullProductFormMass S v.val ≤ (F v.val v.val).re :=
    fullDecoupledGroundComplement_massGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hGap v.val v.property
  have hB (v : Q) : c * ‖v‖ ^ 2 ≤ (B v v).re :=
    fullDecoupledAtEnergyPair_graph_coercive_of_massGap m₁ Y₁ m₂ Y₂ S E hg v.val (hM v)
  have hHerm (u v : Q) : conj (B u v) = B v u :=
    fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E u.val v.val
  have hNormGap (v : Q) : g * ‖J v‖ ^ 2 ≤ (B v v).re := by
    have h := hM v
    rw [fullProductFormMass_eq_norm_sq_jointEmbedding] at h
    exact h
  have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact norm_fullProductJointEmbedding_apply_le S v.val
  let U : H →L[ℂ] Q := coerciveWeakSolution J B hc hB
  have hSolve (f : H) (v : Q) : B v (U f) = inner ℂ (J v) f :=
    coerciveWeakSolution_spec J B hc hB hHerm f v
  refine ⟨U, hSolve, norm_physicalWeakInverse_le_of_massGap J B U hg hNormGap hSolve, ?_⟩
  calc
    ‖U‖ ≤ ‖J‖ / c := norm_coerciveWeakSolution_le J B hc hB
    _ ≤ 1 / c := div_le_div_of_nonneg_right hJ hc.le
    _ = c⁻¹ := one_div _

set_option maxHeartbeats 1300000 in
theorem exists_fullDecoupledGroundComplement_weakInverse (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    let H := Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := (fullProductJointEmbedding S).comp Q.subtypeL
    ∃ g > 0, ∃ U : H →L[ℂ] Q,
      (∀ f (v : Q), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v.val (U f).val = inner ℂ (J v) f) ∧
      ‖J.comp U‖ ≤ g⁻¹ ∧ ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹ := by
  dsimp only
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  exact ⟨g, hg, exists_fullDecoupledGroundComplement_weakInverse_of_gap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hg hGap⟩

end Isomerization
