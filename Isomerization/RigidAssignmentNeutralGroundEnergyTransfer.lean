import Isomerization.AssignmentNeutralGroundEnergyTransfer

open scoped BigOperators

noncomputable section
namespace Isomerization

/-- The transfer from the neutral occupation to the unrestricted molecular
ground energy uses the same constants for all independent fragment motions. -/
theorem exists_assignmentNeutral_groundEnergy_transfer_rigid_uniform
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (hZ : 0 < m.electrons)
    (σ : Fin m.electrons → Bool) (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 1 ≤ r₀ ∧
      ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) (r : ℝ),
        r₀ ≤ r → ‖e‖ = 1 → c true - c false = r • e →
        nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false)
          (rotateConfiguration (nuclearFragment m ν false) A (Q false)) →
        nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true)
          (rotateConfiguration (nuclearFragment m ν true) B (Q true)) →
        let G := closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c (clusterAssignmentAllocation σ))
        let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) (Q false)
          (nuclearFragment m ν true) (Q true) (electronicRegionIndices (some ∘ σ) false)
        |groundEnergy m Y - G| ≤ C * r⁻¹ ^ 7 ∧
        ∀ B V : ℝ, |G - E₀ - V| ≤ B * r⁻¹ ^ 7 →
          |groundEnergy m Y - E₀ - V| ≤ (C + B) * r⁻¹ ^ 7 := by
  obtain ⟨C, r₀, hC, hR₀, hApprox⟩ :=
    groundEnergy_sub_rigid_clusterOccupation_le_inv_seventh m ν hZ (neutralFragmentAllocation m ν) Q hStrict
  refine ⟨C, r₀, hC, hR₀, fun A B Y c e r hR he hSep hY₁ hY₂ => ?_⟩
  let U : Bool → Spatial ≃ₗᵢ[ℝ] Spatial := fun i => if i then B else A
  have hY (i : Bool) : nuclearFragmentConfiguration m Y ν i =
      translate (nuclearFragment m ν i) (c i) (rotateConfiguration (nuclearFragment m ν i) (U i) (Q i)) := by
    cases i
    · exact hY₁
    · exact hY₂
  have hPos : 0 < r := zero_lt_one.trans_le (hR₀.trans hR)
  have hDist : dist (c true) (c false) = r := by
    rw [dist_eq_norm, hSep, norm_smul, Real.norm_eq_abs, abs_of_pos hPos, he, mul_one]
  have hPairs : Pairwise fun i j => r ≤ dist (c i) (c j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · rw [dist_comm, hDist]
    · rw [hDist]
    · exact (hij rfl).elim
  have hRate := hApprox Y U c hY r hR hPairs
  rw [← hσ] at hRate
  intro G E₀
  refine ⟨hRate, fun D V hModel => ?_⟩
  have hSum : groundEnergy m Y - E₀ - V = (groundEnergy m Y - G) + (G - E₀ - V) := by ring
  rw [hSum]
  calc
    _ ≤ |groundEnergy m Y - G| + |G - E₀ - V| := abs_add_le _ _
    _ ≤ C * r⁻¹ ^ 7 + D * r⁻¹ ^ 7 := add_le_add hRate hModel
    _ = (C + D) * r⁻¹ ^ 7 := by ring

end Isomerization
