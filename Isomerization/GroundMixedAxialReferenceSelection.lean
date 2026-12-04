import Isomerization.CoulombAxialMomentOrder
import Isomerization.FragmentGroundBasis
import Isomerization.GroundMixedAxialPolynomial

open scoped BigOperators

noncomputable section
namespace Isomerization

/-- Isolation of the physical ground eigenspace supplies a nonempty
coefficient basis for the choice of reference mixture. -/
theorem nonempty_coulombGroundBasisIndices_of_binding
    (m : Molecule) (Z : Configuration m) {n : ℕ} (hb : FragmentBindingCondition m Z n) :
    Nonempty (Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Z n))) := by
  obtain ⟨f, hf, hGraph⟩ := coulombHamiltonian_groundEigen_of_binding m Z hb
  have hf₀ : f ≠ 0 := by
    intro h
    rw [h, norm_zero] at hf
    exact zero_ne_one hf
  let E := coulombHamiltonianGroundEigenspace m Z n
  let f₀ : E := ⟨f, hGraph⟩
  let basis := coulombGroundOrthonormalBasisOfBinding m Z hb
  by_contra h
  letI := not_nonempty_iff.mp h
  have hCoefficients : basis.repr f₀ = 0 := by
    ext i
    exact isEmptyElim i
  have hZero : f₀ = 0 := basis.repr.injective (hCoefficients.trans basis.repr.map_zero.symm)
  exact hf₀ (congrArg Subtype.val hZero)

/-- A finite mixture of unit coefficient vectors in a fragment ground
space. Its size may vary when maximizing the order of axial cancellation. -/
structure GroundCoefficientMixture (ι : Type*) [Fintype ι] where
  size : ℕ
  weight : Fin size → ℝ
  coefficient : Fin size → EuclideanSpace ℂ ι
  weight_nonneg : ∀ a, 0 ≤ weight a
  sum_weight : ∑ a, weight a = 1
  norm_coefficient : ∀ a, ‖coefficient a‖ = 1

/-- The original-body-frame moment of a finite normalized ground mixture. -/
def GroundCoefficientMixture.axialMoment
    {ι : Type*} [Fintype ι] {n : ℕ} (ρ : GroundCoefficientMixture ι)
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : ι → sobolevGraphClosure n)
    (e : Fin 3 → ℂ) (d : ℕ) : ℂ :=
  bodyFrameComplexAxialMixedMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
    u ρ.weight (fun a i => ρ.coefficient a i) e d

/-- A neutral fragment with a nonempty coefficient space admits a
normalized mixture at its maximal delayed moment order. Every
normalized mixture attaining that order has a leading null-cone
witness when the order is below the cutoff. -/
theorem exists_maximal_groundCoefficientMixture_axial_moment_order
    {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : ι → sobolevGraphClosure n)
    (hNeutral : n = (nuclearFragment m ν side).electrons) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 5 ∧
      (∃ ρ : GroundCoefficientMixture ι, ∀ e ∈ complexNullCone, ∀ d < p, ρ.axialMoment m ν side Z u e d = 0) ∧
      (p < 5 → ∀ ρ : GroundCoefficientMixture ι,
        (∀ e ∈ complexNullCone, ∀ d < p, ρ.axialMoment m ν side Z u e d = 0) →
        ∃ e ∈ complexNullCone, ρ.axialMoment m ν side Z u e p ≠ 0) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  letI : Nonempty (GroundCoefficientMixture ι) :=
    ⟨⟨1, fun _ => 1, fun _ => EuclideanSpace.single i 1, fun _ => zero_le_one, by simp, fun _ => by simp⟩⟩
  exact exists_maximal_axial_moment_order (fun ρ : GroundCoefficientMixture ι => ρ.axialMoment m ν side Z u)
    (fun ρ e _ => bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν side Z
      (LinearIsometryEquiv.refl ℝ Spatial) u ρ.weight (fun a i => ρ.coefficient a i) e hNeutral)

end Isomerization
