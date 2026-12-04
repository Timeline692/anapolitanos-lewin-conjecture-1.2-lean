import Isomerization.TwoClusterNeutralQuadrupoleDipoleBoundary
import Isomerization.TwoClusterNeutralDipoleBoundary
import Isomerization.TwoClusterNeutralQuinticProductConnection

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- A nonempty neutral fragment has a normalized canonical mixture at
its largest attainable cancellation order through the retained cutoff.
Below the cutoff every maximizing mixture has a nonzero leading moment. -/
theorem exists_canonical_neutralGroundAxialOrder_through_five
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) :
    let f := nuclearFragment m ν side
    let hb := fragmentBindingCondition_of_le_charge f Z (le_rfl : f.electrons ≤ f.electrons)
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f Z f.electrons))
    let u := coulombGroundBasisFormOfBinding f Z hb
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ 5 ∧
      (∃ ρ : GroundCoefficientMixture I, ∀ e ∈ complexNullCone, ∀ d < p, ρ.axialMoment m ν side Z u e d = 0) ∧
      (p < 5 → HasMaximalNeutralGroundAxialOrder m ν side Z p) := by
  intro f hb I u
  letI : Nonempty I := nonempty_coulombGroundBasisIndices_of_binding f Z hb
  obtain ⟨p, hp, hp₅, hWitness, hMax⟩ := exists_maximal_groundCoefficientMixture_axial_moment_order
    m ν side Z u (rfl : f.electrons = f.electrons)
  exact ⟨p, hp, hp₅, hWitness, fun h => ⟨hWitness, hMax h⟩⟩

/-- At an attained maximal order below the cutoff, the same canonical
mixture is a witness for the leading pure permanent order. -/
theorem HasMaximalNeutralGroundAxialOrder.hasMixtureAxialOrder
    {m : Molecule} {ν : Fin m.nuclei → Bool} {side : Bool}
    {Z : Configuration (nuclearFragment m ν side)} {p : ℕ}
    (h : HasMaximalNeutralGroundAxialOrder m ν side Z p) : HasNeutralGroundMixtureAxialOrder m ν side Z p := by
  obtain ⟨⟨ρ, hρ⟩, hMax⟩ := h
  exact ⟨ρ, hρ, hMax ρ hρ⟩

/-- Maximal first order gives the unavoidable dipole condition on the
canonical neutral ground space. -/
theorem HasMaximalNeutralGroundAxialOrder.hasUnavoidableDipole
    {m : Molecule} {ν : Fin m.nuclei → Bool} {side : Bool}
    {Z : Configuration (nuclearFragment m ν side)}
    (h : HasMaximalNeutralGroundAxialOrder m ν side Z 1) : HasUnavoidableNeutralGroundDipole m ν side Z :=
  h.2

end Isomerization
