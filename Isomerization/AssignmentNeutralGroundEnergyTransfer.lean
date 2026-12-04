import Isomerization.FullDecoupledGroundInverse
import Isomerization.NeutralClusterAssignment

open scoped BigOperators

noncomputable section
namespace Isomerization

/-- The dependent family whose two entries are the prescribed reference shapes. -/
def twoFragmentReferenceShapes (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true)) :
    ∀ a, Configuration (nuclearFragment m ν a)
  | false => Z₁
  | true => Z₂

/-- For a neutral assignment, the product reference energy is the sum of
the two neutral fragment energies at their reference shapes. -/
theorem neutral_fullProductGroundEnergy_eq_fragment_sum
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (σ : Fin m.electrons → Bool) (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν) :
    fullProductGroundEnergy (nuclearFragment m ν false) (Q false)
      (nuclearFragment m ν true) (Q true) (electronicRegionIndices (some ∘ σ) false) =
      ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons := by
  obtain ⟨h₁, h₂⟩ := twoFragment_assignment_cards σ (neutralFragmentAllocation m ν) hσ
    (electronicRegionIndices (some ∘ σ) false) rfl
  unfold fullProductGroundEnergy
  rw [h₂, h₁, Fintype.sum_bool, add_comm]
  rfl

/-- Strict preference for the neutral allocation identifies the dissociation
threshold with the product reference energy. -/
theorem fragmentThreshold_eq_neutral_referenceEnergy
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (σ : Fin m.electrons → Bool) (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    fragmentThreshold (nuclearFragment m ν) Q m.electrons =
      fullProductGroundEnergy (nuclearFragment m ν false) (Q false)
        (nuclearFragment m ν true) (Q true) (electronicRegionIndices (some ∘ σ) false) := by
  have hmin := dissociationThreshold_eq_of_strict_allocation
    (fun a k => fragmentGroundEnergy (nuclearFragment m ν a) (Q a) k) m.electrons
    (neutralFragmentAllocation m ν) hStrict
  exact hmin.symm.trans (neutral_fullProductGroundEnergy_eq_fragment_sum m ν Q σ hσ).symm

/-- The translated neutral occupation also has the body reference threshold. -/
theorem clusterOccupationThreshold_eq_neutral_referenceEnergy
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (c : Bool → Spatial)
    (hY : ∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a))
    (σ : Fin m.electrons → Bool) (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν) :
    clusterOccupationThreshold m Y ν (clusterAssignmentAllocation σ) =
      fullProductGroundEnergy (nuclearFragment m ν false) (Q false)
        (nuclearFragment m ν true) (Q true) (electronicRegionIndices (some ∘ σ) false) := by
  rw [clusterOccupationThreshold_translate m Y ν Q c hY, hσ]
  exact (neutral_fullProductGroundEnergy_eq_fragment_sum m ν Q σ hσ).symm

/-- The sixth-order estimate for the preferred neutral occupation transfers
to the unrestricted molecular energy with an additional inverse-seventh
remainder. The constants are uniform in both centers and the direction. -/
theorem exists_assignmentNeutral_groundEnergy_transfer
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (hZ : 0 < m.electrons)
    (σ : Fin m.electrons → Bool) (hσ : clusterAssignmentAllocation σ = neutralFragmentAllocation m ν)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 1 ≤ r₀ ∧
      ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) (r : ℝ),
        r₀ ≤ r → ‖e‖ = 1 → c true - c false = r • e →
        nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) (Q false) →
        nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) (Q true) →
        let G := closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c (clusterAssignmentAllocation σ))
        let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) (Q false)
          (nuclearFragment m ν true) (Q true) (electronicRegionIndices (some ∘ σ) false)
        |groundEnergy m Y - G| ≤ C * r⁻¹ ^ 7 ∧
        ∀ B V : ℝ, |G - E₀ - V| ≤ B * r⁻¹ ^ 7 →
          |groundEnergy m Y - E₀ - V| ≤ (C + B) * r⁻¹ ^ 7 := by
  obtain ⟨C, r₀, hC, hR₀, hApprox⟩ :=
    groundEnergy_sub_rigid_clusterOccupation_le_inv_seventh m ν hZ (neutralFragmentAllocation m ν) Q hStrict
  refine ⟨C, r₀, hC, hR₀, fun Y c e r hR he hSep hY₁ hY₂ => ?_⟩
  let U : Bool → Spatial ≃ₗᵢ[ℝ] Spatial := fun _ => LinearIsometryEquiv.refl ℝ Spatial
  have hY (i : Bool) : nuclearFragmentConfiguration m Y ν i =
      translate (nuclearFragment m ν i) (c i) (rotateConfiguration (nuclearFragment m ν i) (U i) (Q i)) := by
    have hId : rotateConfiguration (nuclearFragment m ν i) (U i) (Q i) = Q i :=
      Subtype.ext (funext fun _ => rfl)
    rw [hId]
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
  refine ⟨hRate, fun B V hModel => ?_⟩
  have hSum : groundEnergy m Y - E₀ - V = (groundEnergy m Y - G) + (G - E₀ - V) := by ring
  rw [hSum]
  calc
    _ ≤ |groundEnergy m Y - G| + |G - E₀ - V| := abs_add_le _ _
    _ ≤ C * r⁻¹ ^ 7 + B * r⁻¹ ^ 7 := add_le_add hRate hModel
    _ = (C + B) * r⁻¹ ^ 7 := by ring

end Isomerization
