import Isomerization.BoundFragmentProjection
import Isomerization.ClosedJetIntegrals
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Strict stability against removal of an electron, with the vacuum included. -/
abbrev FragmentBindingCondition (m : Molecule) (Y : Configuration m) (n : ℕ) : Prop :=
  0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)

theorem fragmentBindingCondition_of_le_charge (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    FragmentBindingCondition m Y n := fragmentGroundEnergy_lt_prev_of_le_charge m Y hnZ

/-- A finite orthonormal basis of the isolated physical ground eigenspace. -/
def coulombGroundOrthonormalBasisOfBinding (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n) :
    OrthonormalBasis (Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) ℂ
      (coulombHamiltonianGroundEigenspace m Y n) := by
  letI := finiteDimensional_coulombHamiltonianGroundEigenspace_of_binding m Y hb
  exact stdOrthonormalBasis ℂ (coulombHamiltonianGroundEigenspace m Y n)

def coulombGroundOrthonormalBasis (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    OrthonormalBasis (Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) ℂ
      (coulombHamiltonianGroundEigenspace m Y n) :=
  coulombGroundOrthonormalBasisOfBinding m Y (fragmentBindingCondition_of_le_charge m Y hnZ)

/-- The ground orthonormal basis, regarded as vectors of physical L². -/
def coulombGroundBasisVectorOfBinding (m : Molecule) (Y : Configuration m) (hb : FragmentBindingCondition m Y n)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) : FermionHilbertL2 n :=
  (coulombGroundOrthonormalBasisOfBinding m Y hb i).val

def coulombGroundBasisVector (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons)
    (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) : FermionHilbertL2 n :=
  coulombGroundBasisVectorOfBinding m Y (fragmentBindingCondition_of_le_charge m Y hnZ) i

theorem coulombGroundBasisVectorOfBinding_orthonormal (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n) : Orthonormal ℂ (coulombGroundBasisVectorOfBinding m Y hb) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  exact (orthonormal_iff_ite.mp (coulombGroundOrthonormalBasisOfBinding m Y hb).orthonormal) i j

theorem coulombGroundBasisVector_orthonormal (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    Orthonormal ℂ (coulombGroundBasisVector m Y hnZ) :=
  coulombGroundBasisVectorOfBinding_orthonormal m Y (fragmentBindingCondition_of_le_charge m Y hnZ)

theorem coulombGroundProjectionOfBinding_norm_sq_eq_basis (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n)
    (f : FermionHilbertL2 n) :
    ‖coulombGroundProjectionOfBinding m Y hb f‖ ^ 2 =
      ∑ i, ‖inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i) f‖ ^ 2 := by
  let P := coulombGroundProjectionOfBinding m Y hb
  let b := coulombGroundOrthonormalBasisOfBinding m Y hb
  let p : coulombHamiltonianGroundEigenspace m Y n :=
    ⟨P f, coulombGroundProjectionOfBinding_mem m Y hb f⟩
  have h := b.sum_sq_norm_inner_right p
  change (∑ i, ‖inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i) (P f)‖ ^ 2) = ‖P f‖ ^ 2 at h
  have hEq (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) :
      inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i) (P f) =
        inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i) f := by
    have hzero := sub_coulombGroundProjectionOfBinding_mem_orthogonal m Y hb f
      (coulombGroundBasisVectorOfBinding m Y hb i) (b i).property
    rw [inner_sub_right] at hzero
    exact (sub_eq_zero.mp hzero).symm
  simp_rw [hEq] at h
  exact h.symm

theorem coulombGroundProjection_norm_sq_eq_basis (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons)
    (f : FermionHilbertL2 n) :
    ‖coulombGroundProjection m Y hnZ f‖ ^ 2 =
      ∑ i, ‖inner ℂ (coulombGroundBasisVector m Y hnZ i) f‖ ^ 2 :=
  coulombGroundProjectionOfBinding_norm_sq_eq_basis m Y (fragmentBindingCondition_of_le_charge m Y hnZ) f

/-- A prescribed isolated gap in finite ground-basis coordinates on the smooth core. -/
def BoundFragmentGroundBasisGap (m : Molecule) (Y : Configuration m) (hb : FragmentBindingCondition m Y n)
    (g : ℝ) : Prop :=
  ∀ ψ : FermionFormCore n,
    g * (mass ψ.val - ∑ i, ‖inner ℂ (coulombGroundBasisVectorOfBinding m Y hb i) (fermionCoreToL2 n ψ)‖ ^ 2) ≤
      unnormalizedFragmentEnergyForm m Y n ψ.val - fragmentGroundEnergy m Y n * mass ψ.val

def FragmentGroundBasisGap (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons) (g : ℝ) : Prop :=
  BoundFragmentGroundBasisGap m Y (fragmentBindingCondition_of_le_charge m Y hnZ) g

theorem boundFragmentGroundBasisGap_of_projectionGap (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n)
    (g : ℝ) (hgap : ∀ v : sobolevGraphClosure n,
      g * (‖formEmbedding n v‖ ^ 2 - ‖coulombGroundProjectionOfBinding m Y hb (formEmbedding n v)‖ ^ 2) ≤
        closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v) :
    BoundFragmentGroundBasisGap m Y hb g := by
  intro ψ
  have h := hgap (formCoreToClosure n ψ)
  rw [← closedMass_eq_norm_sq_formEmbedding, closedMass_core, closedFragmentEnergyForm_core,
    formEmbedding_core, coulombGroundProjectionOfBinding_norm_sq_eq_basis] at h
  exact h

theorem fragmentGroundBasisGap_of_projectionGap (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons)
    (g : ℝ) (hgap : ∀ v : sobolevGraphClosure n,
      g * (‖formEmbedding n v‖ ^ 2 - ‖coulombGroundProjection m Y hnZ (formEmbedding n v)‖ ^ 2) ≤
        closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v) :
    FragmentGroundBasisGap m Y hnZ g :=
  boundFragmentGroundBasisGap_of_projectionGap m Y (fragmentBindingCondition_of_le_charge m Y hnZ) g hgap

theorem exists_boundFragmentGroundBasis_gap_on_core (m : Molecule) (Y : Configuration m)
    (hb : FragmentBindingCondition m Y n) : ∃ g > 0, BoundFragmentGroundBasisGap m Y hb g := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundProjectionGap_of_binding m Y hb
  exact ⟨g, hg, boundFragmentGroundBasisGap_of_projectionGap m Y hb g hgap⟩

theorem exists_fragmentGroundBasis_gap_on_core (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons) :
    ∃ g > 0, FragmentGroundBasisGap m Y hnZ g := by
  exact exists_boundFragmentGroundBasis_gap_on_core m Y (fragmentBindingCondition_of_le_charge m Y hnZ)

/-- The physical spin-summed class of a smooth compactly supported spinor,
including spinors with antisymmetry only within each fragment. -/
def smoothSpinorAmbientL2 (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) : FermionAmbientL2 n :=
  WithLp.toLp 2 (fun s => ((hψ s).1.continuous.memLp_of_hasCompactSupport (hψ s).2).toLp (ψ s))

theorem smoothSpinorAmbientL2_ae (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (s : Spins n) :
    (smoothSpinorAmbientL2 ψ hψ s : Positions n → ℂ) =ᵐ[volume] ψ s :=
  ((hψ s).1.continuous.memLp_of_hasCompactSupport (hψ s).2).coeFn_toLp

theorem smoothSpinorAmbientL2_norm_sq (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    ‖smoothSpinorAmbientL2 ψ hψ‖ ^ 2 = mass ψ := by
  rw [PiLp.norm_sq_eq_of_L2, mass]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [spinorL2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [smoothSpinorAmbientL2_ae ψ hψ s] with x hx
  rw [hx]

theorem smoothSpinorAmbientL2_of_core (ψ : FermionFormCore n) :
    smoothSpinorAmbientL2 ψ.val ψ.property.2 = (fermionCoreToL2 n ψ).val := by
  apply PiLp.ext
  intro s
  exact Lp.ext ((smoothSpinorAmbientL2_ae ψ.val ψ.property.2 s).trans (fermionCoreToL2_coe ψ s).symm)

end Isomerization
