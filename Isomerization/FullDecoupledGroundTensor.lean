import Isomerization.FullDecoupledForm
import Isomerization.FullProductTensorLift
import Isomerization.OccupationSupportedProductEnergy
import Isomerization.FragmentBallCutoffBasis

open MeasureTheory Filter Set
open scoped ComplexConjugate Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Subtracting the isolated fragment threshold gives a nonnegative form on the entire two-block graph. -/
theorem fullDecoupledAtGroundPair_nonneg (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    0 ≤ (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S
      (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)) u u).re := by
  let E := fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have hB : Continuous (fun v : fullProductFormDomain S => (B v v).re) :=
    Complex.continuous_re.comp (B.continuous.clm_apply continuous_id)
  change 0 ≤ (B u u).re
  refine (fullProductCoreToClosure_denseRange S).induction_on u (isClosed_le continuous_const hB) ?_
  intro ψ
  dsimp only [B]
  rw [fullDecoupledAtEnergyPair_core_diag, sub_nonneg]
  exact decoupledTwoFragmentEnergy_ge_fragments_of_antisymmetric_slices m₁ Y₁ m₂ Y₂ S ψ.val ψ.property.2
    (fullProductCore_leftSlice_antisymmetric S ψ) (fullProductCore_rightSlice_antisymmetric S ψ)

set_option maxHeartbeats 2000000 in
/-- Exact diagonal of the two-block form on tensors of closed isolated fragment states. -/
theorem exists_fullProductTensorLift_energy_diag (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (E : ℝ)
    (v : sobolevGraphClosure S.card) (w : sobolevGraphClosure (n - S.card)) :
    ∃ u : fullProductFormDomain S,
      fullProductJointEmbedding S u = l2ProductTensor (fermionFormJointL2 S.card v)
        (fermionFormJointL2 (n - S.card) w) ∧
      (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u u).re =
        closedFragmentEnergyForm m₁ Y₁ S.card v * closedMass w +
          closedMass v * closedFragmentEnergyForm m₂ Y₂ (n - S.card) w -
          E * (closedMass v * closedMass w) := by
  obtain ⟨f, hf, hfv⟩ := mem_closure_iff_seq_limit.mp (formCoreToClosure_denseRange S.card v)
  obtain ⟨g, hg, hgw⟩ := mem_closure_iff_seq_limit.mp (formCoreToClosure_denseRange (n - S.card) w)
  choose ψ hψ using hf
  choose φ hφ using hg
  have h₁ : Tendsto (fun j => formCoreToClosure S.card (ψ j)) atTop (𝓝 v) :=
    by simpa only [hψ] using hfv
  have h₂ : Tendsto (fun j => formCoreToClosure (n - S.card) (φ j)) atTop (𝓝 w) :=
    by simpa only [hφ] using hgw
  obtain ⟨u, hu, hrep, _⟩ := exists_fullProductTensorLift_of_coreLimits S v w ψ φ h₁ h₂
  refine ⟨u, hrep, ?_⟩
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have hB : Continuous (fun x : fullProductFormDomain S => (B x x).re) :=
    Complex.continuous_re.comp (B.continuous.clm_apply continuous_id)
  have hL := hB.continuousAt.tendsto.comp hu
  have hE₁ := (continuous_closedFragmentEnergyForm m₁ Y₁ S.card).continuousAt.tendsto.comp h₁
  have hE₂ := (continuous_closedFragmentEnergyForm m₂ Y₂ (n - S.card)).continuousAt.tendsto.comp h₂
  have hm₁ := (continuous_closedMass S.card).continuousAt.tendsto.comp h₁
  have hm₂ := (continuous_closedMass (n - S.card)).continuousAt.tendsto.comp h₂
  have hR := ((hE₁.mul hm₂).add (hm₁.mul hE₂)).sub (tendsto_const_nhds (x := E).mul (hm₁.mul hm₂))
  refine tendsto_nhds_unique hL (hR.congr (fun j => ?_))
  dsimp only [Function.comp_def, B]
  rw [closedFragmentEnergyForm_core, closedFragmentEnergyForm_core, closedMass_core, closedMass_core,
    fullDecoupledAtEnergyPair_core_diag]
  change _ = decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S (clusterProduct S (ψ j).val (φ j).val) -
    E * mass (clusterProduct S (ψ j).val (φ j).val)
  rw [decoupledTwoFragmentEnergy_clusterProduct, mass_clusterProduct]

private theorem fermionFormJointL2_coulombGroundBasisFormOfBinding (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) :
    fermionFormJointL2 n (coulombGroundBasisFormOfBinding m Y hb i) = coulombGroundBasisJointOfBinding m Y hb i := by
  unfold fermionFormJointL2 coulombGroundBasisJointOfBinding
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, formEmbedding_coulombGroundBasisFormOfBinding]
  rfl

private theorem closedFragmentEnergyForm_groundBasis (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) :
    closedFragmentEnergyForm m Y n (coulombGroundBasisFormOfBinding m Y hb i) =
      fragmentGroundEnergy m Y n * closedMass (coulombGroundBasisFormOfBinding m Y hb i) := by
  let u := coulombGroundBasisFormOfBinding m Y hb i
  have h := closedFragmentGroundExcessPair_apply_ground m Y n u u
    (coulombGroundProjectionLiftOfBinding_mem m Y hb (coulombGroundBasisVectorOfBinding m Y hb i))
  have hre := congrArg Complex.re h
  rw [closedFragmentGroundExcessPair_diag_re, Complex.zero_re] at hre
  exact sub_eq_zero.mp hre

private theorem exists_fullDecoupledGroundBasisTensorLift (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)))
    (j : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))) :
    ∃ u : fullProductFormDomain S,
      fullProductJointEmbedding S u = l2ProductTensor (coulombGroundBasisJointOfBinding m₁ Y₁ hb₁ i)
        (coulombGroundBasisJointOfBinding m₂ Y₂ hb₂ j) ∧
      ∀ v, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S
        (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)) v u = 0 := by
  let E := fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  obtain ⟨u, hRep, hD⟩ := exists_fullProductTensorLift_energy_diag m₁ Y₁ m₂ Y₂ S E
    (coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i) (coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ j)
  rw [fermionFormJointL2_coulombGroundBasisFormOfBinding, fermionFormJointL2_coulombGroundBasisFormOfBinding] at hRep
  refine ⟨u, hRep, fun v => ?_⟩
  have hZero : (B u u).re = 0 := by
    change (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u u).re = 0
    rw [hD, closedFragmentEnergyForm_groundBasis, closedFragmentEnergyForm_groundBasis]
    dsimp only [E]
    ring
  exact hermitianForm_pair_eq_zero_of_diag_zero B
    (fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E)
    (fullDecoupledAtGroundPair_nonneg m₁ Y₁ m₂ Y₂ S) u v hZero

/-- Every vector in the physical isolated product ground span has a graph lift
annihilated by the decoupled threshold form against every two-block test. -/
theorem exists_fullDecoupledGroundTensorLift (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {f : Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)))}
    (hf : f ∈ twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :
    ∃ u : fullProductFormDomain S, fullProductJointEmbedding S u = f ∧
      ∀ v, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S
        (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)) v u = 0 := by
  let E := fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let K : Submodule ℂ (fullProductFormDomain S) := ⨅ v, LinearMap.ker (B v).toLinearMap
  let J := (fullProductJointEmbedding S).toLinearMap
  have hSpan : twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂ ≤ K.map J := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    obtain ⟨u, hu, hZero⟩ := exists_fullDecoupledGroundBasisTensorLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂ i j
    exact ⟨u, (Submodule.mem_iInf _).mpr hZero, hu⟩
  obtain ⟨u, hu, huu⟩ := hSpan hf
  exact ⟨u, huu, (Submodule.mem_iInf _).mp hu⟩

end Isomerization
