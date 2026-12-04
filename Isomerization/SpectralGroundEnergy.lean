import Isomerization.HamiltonianSpectrum
import Isomerization.ResolventRayleigh
import Isomerization.ResolventSpectrum

open Set

noncomputable section

namespace Isomerization

/-- The full complex spectrum is real and no lower than the variational energy. -/
theorem coulombHamiltonian_spectrum_subset (m : Molecule) (Y : Configuration m) (n : ℕ) :
    partialOperatorSpectrum (coulombHamiltonian m Y n) ⊆
      Complex.ofReal '' Ici (fragmentGroundEnergy m Y n) := by
  intro z hz
  rw [coulombHamiltonian_spectrum_eq] at hz
  obtain ⟨w, ⟨hw, hw0⟩, rfl⟩ := hz
  obtain ⟨r, hr, rfl⟩ := coulombFormResolvent_spectrum_subset m Y n hw
  have hrne : r ≠ 0 := by
    intro h
    apply hw0
    simp [h]
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hrne)
  have hle := (inv_le_inv₀ (coulombFormResolvent_norm_pos m Y n) hrpos).mpr hr.2
  refine ⟨nuclearEnergyShift m Y n + r⁻¹, ?_, ?_⟩
  · change fragmentGroundEnergy m Y n ≤ nuclearEnergyShift m Y n + r⁻¹
    rw [fragmentGroundEnergy_eq_inv_norm_add_shift]
    linarith only [hle]
  · push_cast
    rfl

theorem fragmentGroundEnergy_mem_spectrum (m : Molecule) (Y : Configuration m) (n : ℕ) :
    (fragmentGroundEnergy m Y n : ℂ) ∈ partialOperatorSpectrum (coulombHamiltonian m Y n) := by
  rw [coulombHamiltonian_spectrum_eq]
  refine ⟨(‖coulombFormResolvent m Y n‖ : ℂ),
    ⟨coulombFormResolvent_norm_mem_spectrum m Y n, ?_⟩, ?_⟩
  · simpa only [Set.mem_singleton_iff, Complex.ofReal_eq_zero] using
      (coulombFormResolvent_norm_pos m Y n).ne'
  · rw [fragmentGroundEnergy_eq_inv_norm_add_shift]
    push_cast
    exact add_comm _ _

theorem fragmentGroundEnergy_isLeast_spectrum (m : Molecule) (Y : Configuration m) (n : ℕ) :
    IsLeast {r : ℝ | (r : ℂ) ∈ partialOperatorSpectrum (coulombHamiltonian m Y n)}
      (fragmentGroundEnergy m Y n) := by
  refine ⟨fragmentGroundEnergy_mem_spectrum m Y n, ?_⟩
  intro x hx
  obtain ⟨r, hr, heq⟩ := coulombHamiltonian_spectrum_subset m Y n hx
  exact (Complex.ofReal_injective heq) ▸ hr

theorem fragmentGroundEnergy_eq_sInf_spectrum (m : Molecule) (Y : Configuration m) (n : ℕ) :
    fragmentGroundEnergy m Y n =
      sInf {r : ℝ | (r : ℂ) ∈ partialOperatorSpectrum (coulombHamiltonian m Y n)} :=
  (fragmentGroundEnergy_isLeast_spectrum m Y n).csInf_eq.symm

theorem groundEnergy_eq_sInf_spectrum (m : Molecule) (Y : Configuration m) :
    groundEnergy m Y =
      sInf {r : ℝ | (r : ℂ) ∈ partialOperatorSpectrum (coulombHamiltonian m Y m.electrons)} := by
  rw [← fragmentGroundEnergy_neutral, fragmentGroundEnergy_eq_sInf_spectrum]

end Isomerization
