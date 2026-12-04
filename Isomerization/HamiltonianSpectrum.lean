import Isomerization.Hamiltonian
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Normed.Operator.Banach

open ContinuousLinearMap Set

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A point of the resolvent set has an everywhere-defined bounded inverse
for the operator minus that spectral parameter. -/
def partialOperatorResolventSet (A : E →ₗ.[ℂ] E) : Set ℂ :=
  {z | ∃ R : E →L[ℂ] E, ∀ x y, (x, y + z • x) ∈ A.graph ↔ x = R y}

def partialOperatorSpectrum (A : E →ₗ.[ℂ] E) : Set ℂ :=
  (partialOperatorResolventSet A)ᶜ

private theorem coulombHamiltonian_shifted_graph (m : Molecule) (Y : Configuration m)
    (n : ℕ) (z : ℂ) (x y : FermionHilbertL2 n) :
    (x, y + z • x) ∈ (coulombHamiltonian m Y n).graph ↔
      ((1 : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n) -
        (z - (nuclearEnergyShift m Y n : ℂ)) • coulombFormResolvent m Y n) x =
          coulombFormResolvent m Y n y := by
  rw [mem_coulombHamiltonian_graph]
  rw [add_sub_assoc, ← sub_smul, map_add, map_smul]
  change x = _ + _ ↔ x - _ = _
  exact sub_eq_iff_eq_add.symm

/-- The resolvent test for the unbounded Coulomb operator reduces to a
bounded operator on the same physical Hilbert space. -/
theorem mem_coulombHamiltonian_resolvent_iff_isUnit (m : Molecule) (Y : Configuration m)
    (n : ℕ) (z : ℂ) :
    z ∈ partialOperatorResolventSet (coulombHamiltonian m Y n) ↔
      IsUnit ((1 : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n) -
        (z - (nuclearEnergyShift m Y n : ℂ)) • coulombFormResolvent m Y n) := by
  let R := coulombFormResolvent m Y n
  let d := z - (nuclearEnergyShift m Y n : ℂ)
  let S : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n := 1 - d • R
  change (∃ K : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n,
    ∀ x y, (x, y + z • x) ∈ (coulombHamiltonian m Y n).graph ↔ x = K y) ↔ IsUnit S
  simp only [coulombHamiltonian_shifted_graph]
  change (∃ K : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n,
    ∀ x y, S x = R y ↔ x = K y) ↔ IsUnit S
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      have hz : S (x₁ - x₂) = R 0 := by rw [map_sub, h, sub_self, map_zero]
      exact sub_eq_zero.mp (by simpa using (hK (x₁ - x₂) 0).mp hz)
    · intro y
      have hy : S (K y) = R y := (hK (K y) y).mpr rfl
      refine ⟨y + d • K y, ?_⟩
      rw [S.map_add, S.map_smul, hy]
      change y - d • R y + d • R y = y
      exact sub_add_cancel _ _
  · intro h
    let e := ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr h.1)
      (LinearMap.range_eq_top.mpr h.2)
    refine ⟨e.symm.toContinuousLinearMap.comp R, ?_⟩
    intro x y
    change e x = R y ↔ x = e.symm (R y)
    exact e.eq_symm_apply.symm

theorem nuclearEnergyShift_mem_resolvent (m : Molecule) (Y : Configuration m) (n : ℕ) :
    (nuclearEnergyShift m Y n : ℂ) ∈ partialOperatorResolventSet (coulombHamiltonian m Y n) := by
  rw [mem_coulombHamiltonian_resolvent_iff_isUnit, sub_self,
    zero_smul ℂ (coulombFormResolvent m Y n), sub_zero]
  exact isUnit_one

/-- Reciprocal spectral parameters away from the chosen shift. -/
theorem mem_coulombHamiltonian_spectrum_iff (m : Molecule) (Y : Configuration m)
    (n : ℕ) {z : ℂ} (hz : z ≠ (nuclearEnergyShift m Y n : ℂ)) :
    z ∈ partialOperatorSpectrum (coulombHamiltonian m Y n) ↔
      (z - (nuclearEnergyShift m Y n : ℂ))⁻¹ ∈ spectrum ℂ (coulombFormResolvent m Y n) := by
  let R := coulombFormResolvent m Y n
  let d := z - (nuclearEnergyShift m Y n : ℂ)
  have hd : d ≠ 0 := sub_ne_zero.mpr hz
  let T := algebraMap ℂ (FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n) d⁻¹ - R
  have hfactor : 1 - d • R = algebraMap ℂ _ d * T := by
    rw [← Algebra.smul_def]
    change 1 - d • R = d • ((algebraMap ℂ _) d⁻¹ - R)
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hd, one_smul]
  have hunit : IsUnit (algebraMap ℂ (FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n) d) :=
    (isUnit_iff_ne_zero.mpr hd).map _
  change z ∉ partialOperatorResolventSet (coulombHamiltonian m Y n) ↔ d⁻¹ ∈ spectrum ℂ R
  rw [spectrum.mem_iff, mem_coulombHamiltonian_resolvent_iff_isUnit]
  change ¬IsUnit (1 - d • R) ↔ ¬IsUnit T
  rw [hfactor]
  obtain ⟨u, hu⟩ := hunit
  rw [← hu]
  exact not_congr (u.isUnit_units_mul T)

theorem coulombHamiltonian_spectrum_eq (m : Molecule) (Y : Configuration m) (n : ℕ) :
    partialOperatorSpectrum (coulombHamiltonian m Y n) =
      (fun w => (nuclearEnergyShift m Y n : ℂ) + w⁻¹) ''
        (spectrum ℂ (coulombFormResolvent m Y n) \ {0}) := by
  ext z
  let a : ℂ := (nuclearEnergyShift m Y n : ℂ)
  constructor
  · intro hz
    have hne : z ≠ a := by
      rintro rfl
      exact hz (nuclearEnergyShift_mem_resolvent m Y n)
    refine ⟨(z - a)⁻¹, ⟨(mem_coulombHamiltonian_spectrum_iff m Y n hne).mp hz, ?_⟩, ?_⟩
    · exact fun hz0 => inv_ne_zero (sub_ne_zero.mpr hne) (Set.mem_singleton_iff.mp hz0)
    · change a + ((z - a)⁻¹)⁻¹ = z
      rw [inv_inv, add_comm, sub_add_cancel]
  · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
    have hne : a + w⁻¹ ≠ a := by
      intro heq
      have hwne : w ≠ 0 := fun h => hw0 (Set.mem_singleton_iff.mpr h)
      exact inv_ne_zero hwne (add_left_cancel (heq.trans (add_zero a).symm))
    apply (mem_coulombHamiltonian_spectrum_iff m Y n hne).mpr
    change (a + w⁻¹ - a)⁻¹ ∈ spectrum ℂ (coulombFormResolvent m Y n)
    rwa [add_sub_cancel_left, inv_inv]

end Isomerization
