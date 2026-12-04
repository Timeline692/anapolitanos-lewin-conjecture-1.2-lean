import Isomerization.OccupationSchurScales
import Isomerization.RigidOccupationEnergy

noncomputable section
namespace Isomerization

/-- The neutral or charged assignment's trial-energy set is nonempty beyond
one separation threshold for all independent rigid motions of the shapes. -/
theorem exists_assignmentTrialEnergies_nonempty_rigid_uniform
    {n : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true)) :
    ∃ r₀ : ℝ, 1 ≤ r₀ ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
      (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ),
      r₀ ≤ r → ‖e‖ = 1 → c true - c false = r • e →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false)
        (rotateConfiguration (nuclearFragment m ν false) A Z₁) →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true)
        (rotateConfiguration (nuclearFragment m ν true) B Z₂) →
      (dirichletTrialEnergies m Y (clusterOccupationSector (r / 10) c (clusterAssignmentAllocation σ))).Nonempty := by
  let Q : ∀ a, Configuration (nuclearFragment m ν a) := fun
    | false => Z₁
    | true => Z₂
  obtain ⟨R₀, _, hNear⟩ := clusterOccupation_dirichlet_energy_near_isolated_rigid_uniform m ν n Q zero_lt_one
  refine ⟨max 1 (10 * R₀), le_max_left _ _, fun A B c Y e r hr he hSep hY₁ hY₂ => ?_⟩
  let U : Bool → Spatial ≃ₗᵢ[ℝ] Spatial := fun a => if a then B else A
  have hY (a : Bool) : nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a)
      (rotateConfiguration (nuclearFragment m ν a) (U a) (Q a)) := by
    cases a
    · exact hY₁
    · exact hY₂
  have hrPos : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hrLarge : R₀ ≤ r / 10 := by
    linarith only [(le_max_right 1 (10 * R₀)).trans hr]
  have hGeo := clusterAssignment_tenth_geometry c e hrPos he hSep
  exact (hNear Y U c hY (r / 10) hrLarge hGeo.2.2.2.1 (clusterAssignmentAllocation σ)).1

end Isomerization
