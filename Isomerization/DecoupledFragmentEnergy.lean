import Isomerization.DirichletSpectralGap
import Isomerization.RestrictedClusterEnergy

open MeasureTheory Set Filter
open scoped ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Only the terms of the chosen nuclear fragment and electronic label set. -/
def restrictedFragmentEnergy (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n) : ℝ :=
  ∑ s, ∫ x, restrictedFragmentFormDensity m Y S ψ s x

/-- The nuclear, electronic and kinetic form terms internal to either fragment. -/
def decoupledTwoFragmentEnergy (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (ψ : Spinor n) : ℝ :=
  restrictedFragmentEnergy m₁ Y₁ S ψ + restrictedFragmentEnergy m₂ Y₂ Sᶜ ψ

/-- The exact restricted energy is the integral of the energies of the frozen slices. -/
theorem restrictedFragmentEnergy_eq_integral_slices (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    restrictedFragmentEnergy m Y S ψ = ∑ t : Spins (n - S.card), ∫ y : Positions (n - S.card),
      unnormalizedFragmentEnergyForm m Y S.card (sliceClusterSpinor S ψ t y) := by
  unfold restrictedFragmentEnergy
  rw [clusterSpinIntegral S _ (restrictedFragmentFormDensity_integrable m Y S ψ hψ)]
  refine Finset.sum_congr rfl fun t _ => integral_congr_ae (.of_forall fun y => ?_)
  change (∑ s, ∫ x : Positions S.card, restrictedFragmentFormDensity m Y S ψ
    ((electronicClusterSpinSplit S).symm (s, t)) ((electronicClusterFinSplit S).symm (x, y))) =
      unnormalizedFragmentEnergyForm m Y S.card (sliceClusterSpinor S ψ t y)
  rw [unnormalizedFragmentEnergyForm_eq_integral_density m Y _ (sliceClusterSpinor_smooth S hψ t y)]
  exact Finset.sum_congr rfl fun s _ => integral_congr_ae (.of_forall fun x =>
    restrictedFragmentFormDensity_eq_slice m Y S ψ (fun z => (hψ z).1.differentiable (by simp)) s t x y)

theorem mass_eq_integral_slices (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    mass ψ = ∑ t : Spins (n - S.card), ∫ y : Positions (n - S.card), mass (sliceClusterSpinor S ψ t y) :=
  clusterSpinIntegral S (fun s x => ‖ψ s x‖ ^ 2) fun s =>
    continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2

theorem integrable_sliceClusterSpinor_energy (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (t : Spins (n - S.card)) :
    Integrable (fun y : Positions (n - S.card) =>
      unnormalizedFragmentEnergyForm m Y S.card (sliceClusterSpinor S ψ t y)) := by
  have h (y : Positions (n - S.card)) :=
    unnormalizedFragmentEnergyForm_eq_integral_density m Y _ (sliceClusterSpinor_smooth S hψ t y)
  simp_rw [h]
  refine integrable_finset_sum _ fun s _ => ?_
  let z := (electronicClusterSpinSplit S).symm (s, t)
  have hi := (integrable_electronicClusterFinSplit_iff S _).mpr
    (restrictedFragmentFormDensity_integrable m Y S ψ hψ z)
  refine hi.integral_prod_right.congr (.of_forall fun y => ?_)
  exact integral_congr_ae (.of_forall fun x => restrictedFragmentFormDensity_eq_slice m Y S ψ
    (fun z => (hψ z).1.differentiable (by simp)) s t x y)

theorem integrable_sliceClusterSpinor_mass (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (t : Spins (n - S.card)) :
    Integrable (fun y : Positions (n - S.card) => mass (sliceClusterSpinor S ψ t y)) := by
  unfold mass
  refine integrable_finset_sum _ fun s _ => ?_
  let z := (electronicClusterSpinSplit S).symm (s, t)
  exact ((integrable_electronicClusterFinSplit_iff S _).mpr
    (continuous_compact_mass_integrable (hψ z).1.continuous (hψ z).2)).integral_prod_right

/-- A uniform lower bound for all sliced forms lifts to the whole restricted form. -/
theorem restrictedFragmentEnergy_ge_of_slice_energy_ge (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (d : ℝ)
    (h : ∀ t y, d * mass (sliceClusterSpinor S ψ t y) ≤
      unnormalizedFragmentEnergyForm m Y S.card (sliceClusterSpinor S ψ t y)) :
    d * mass ψ ≤ restrictedFragmentEnergy m Y S ψ := by
  rw [restrictedFragmentEnergy_eq_integral_slices m Y S ψ hψ, mass_eq_integral_slices S ψ hψ,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← integral_const_mul]
  exact integral_mono ((integrable_sliceClusterSpinor_mass S ψ hψ t).const_mul d)
    (integrable_sliceClusterSpinor_energy m Y S ψ hψ t) (h t)

/-- The isolated lower bound needs only antisymmetry within each block. -/
theorem decoupledTwoFragmentEnergy_ge_fragments_of_antisymmetric_slices (m₁ : Molecule)
    (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti₁ : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y))
    (hanti₂ : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y)) :
    (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)) * mass ψ ≤
      decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ := by
  have h₁ := restrictedFragmentEnergy_ge m₁ Y₁ S ψ hψ hanti₁
  have h₂ := restrictedFragmentEnergy_ge m₂ Y₂ Sᶜ ψ hψ hanti₂
  have hcard : (Sᶜ : Finset (Fin n)).card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← hcard, add_mul]
  exact add_le_add h₁ h₂

theorem decoupledTwoFragmentEnergy_ge_fragments (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (ψ : FermionFormCore n) :
    (fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)) * mass ψ.val ≤
      decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ.val :=
  decoupledTwoFragmentEnergy_ge_fragments_of_antisymmetric_slices m₁ Y₁ m₂ Y₂ S ψ.val ψ.property.2
    (sliceClusterSpinor_antisymmetric S ψ.property.1) (sliceClusterSpinor_antisymmetric Sᶜ ψ.property.1)

/-- A smooth slice of a raw assignment spinor belongs to the fragment core
as soon as it is antisymmetric inside the fragment. -/
def fermionCoreOfSlice (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (t : Spins (n - S.card)) (y : Positions (n - S.card))
    (hanti : antisymmetric (sliceClusterSpinor S ψ t y)) : FermionFormCore S.card :=
  ⟨sliceClusterSpinor S ψ t y, hanti, sliceClusterSpinor_smooth S hψ t y⟩

/-- The canonical smooth fermionic slice of a full core state. -/
def fermionCoreSlice (S : Finset (Fin n)) (ψ : FermionFormCore n)
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) : FermionFormCore S.card :=
  fermionCoreOfSlice S ψ.val ψ.property.2 t y (sliceClusterSpinor_antisymmetric S ψ.property.1 t y)

theorem fermionCoreOfSlice_mem_Dirichlet_of_coordinateSupport (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (A : Set Spatial) (hSupport : ∀ s x, ψ s x ≠ 0 → ∀ i ∈ S, x i ∈ A)
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) (hanti : antisymmetric (sliceClusterSpinor S ψ t y)) :
    formCoreToClosure S.card (fermionCoreOfSlice S ψ hψ t y hanti) ∈
      closedDirichletFormDomain {x : Positions S.card | ∀ i, x i ∈ A} := by
  change formCoreToClosure S.card (fermionCoreOfSlice S ψ hψ t y hanti) ∈
    (closedDirichletFormDomain {x : Positions S.card | ∀ i, x i ∈ A} : Set (sobolevGraphClosure S.card))
  rw [closedDirichletFormDomain_carrier]
  refine subset_closure ⟨_, ?_, rfl⟩
  intro s x hx i
  simpa only [Set.mem_setOf_eq, electronicClusterFinSplit_symm_inside, Equiv.apply_symm_apply] using
    hSupport _ _ hx ((clusterInsideIndex S).symm i) ((clusterInsideIndex S).symm i).property

theorem fermionCoreSlice_mem_Dirichlet_of_coordinateSupport (S : Finset (Fin n)) (ψ : FermionFormCore n)
    (A : Set Spatial) (hψ : ∀ s x, ψ.val s x ≠ 0 → ∀ i ∈ S, x i ∈ A)
    (t : Spins (n - S.card)) (y : Positions (n - S.card)) :
    formCoreToClosure S.card (fermionCoreSlice S ψ t y) ∈
      closedDirichletFormDomain {x : Positions S.card | ∀ i, x i ∈ A} :=
  fermionCoreOfSlice_mem_Dirichlet_of_coordinateSupport S ψ.val ψ.property.2 A hψ t y
    (sliceClusterSpinor_antisymmetric S ψ.property.1 t y)

theorem restrictedFragmentEnergy_ge_dirichlet_of_slice_domain (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n) (A : Set (Positions S.card))
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y))
    (hD : ∀ t y, formCoreToClosure S.card (fermionCoreOfSlice S ψ hψ t y (hanti t y)) ∈
      closedDirichletFormDomain A) :
    closedDirichletGroundEnergy m Y A * mass ψ ≤ restrictedFragmentEnergy m Y S ψ := by
  apply restrictedFragmentEnergy_ge_of_slice_energy_ge m Y S ψ hψ
  intro t y
  have h := dirichletExcess_nonneg m Y (hD t y)
  rw [dirichletExcess_eq, closedFragmentEnergyForm_core, closedMass_core, sub_nonneg] at h
  exact h

theorem restrictedFragmentEnergy_ge_dirichlet (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : FermionFormCore n) (A : Set (Positions S.card))
    (hψ : ∀ t y, formCoreToClosure S.card (fermionCoreSlice S ψ t y) ∈ closedDirichletFormDomain A) :
    closedDirichletGroundEnergy m Y A * mass ψ.val ≤ restrictedFragmentEnergy m Y S ψ.val :=
  restrictedFragmentEnergy_ge_dirichlet_of_slice_domain m Y S ψ.val A ψ.property.2
    (sliceClusterSpinor_antisymmetric S ψ.property.1) hψ

theorem decoupledTwoFragmentEnergy_ge_dirichlet (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (ψ : FermionFormCore n)
    (A : Set (Positions S.card)) (B : Set (Positions (Sᶜ : Finset (Fin n)).card))
    (hψ₁ : ∀ t y, formCoreToClosure S.card (fermionCoreSlice S ψ t y) ∈ closedDirichletFormDomain A)
    (hψ₂ : ∀ t y, formCoreToClosure (Sᶜ : Finset (Fin n)).card (fermionCoreSlice Sᶜ ψ t y) ∈
      closedDirichletFormDomain B) :
    (closedDirichletGroundEnergy m₁ Y₁ A + closedDirichletGroundEnergy m₂ Y₂ B) * mass ψ.val ≤
      decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ.val := by
  rw [add_mul]
  exact add_le_add (restrictedFragmentEnergy_ge_dirichlet m₁ Y₁ S ψ A hψ₁)
    (restrictedFragmentEnergy_ge_dirichlet m₂ Y₂ Sᶜ ψ B hψ₂)

/-- The fragment gap also lifts when the slices lie in the physical
orthogonal complement of the entire fragment ground space. -/
theorem exists_restrictedFragmentEnergy_ge_dirichletGap (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (A : Set (Positions S.card)) (hA : Bornology.IsBounded A) :
    ∃ g > 0, ∀ (ψ : FermionFormCore n),
      (∀ t y, formCoreToClosure S.card (fermionCoreSlice S ψ t y) ∈
        closedDirichletComplementFormDomain m Y A) →
      (closedDirichletGroundEnergy m Y A + g) * mass ψ.val ≤ restrictedFragmentEnergy m Y S ψ.val := by
  obtain ⟨g, hg, hgap⟩ := closedDirichletComplement_massGap m Y hA
  refine ⟨g, hg, fun ψ hψ => ?_⟩
  apply restrictedFragmentEnergy_ge_of_slice_energy_ge m Y S ψ.val ψ.property.2
  intro t y
  have h := hgap _ (hψ t y)
  change g * closedMass (formCoreToClosure S.card (fermionCoreSlice S ψ t y)) ≤ dirichletExcess m Y A _ at h
  rw [dirichletExcess_eq, closedFragmentEnergyForm_core, closedMass_core] at h
  change (closedDirichletGroundEnergy m Y A + g) * mass (fermionCoreSlice S ψ t y).val ≤
    unnormalizedFragmentEnergyForm m Y S.card (fermionCoreSlice S ψ t y).val
  linarith only [h]

end Isomerization
