import Isomerization.TwoClusterNeutralMomentClassification
import Isomerization.TwoClusterNeutralOctupoleDipoleBoundary
import Isomerization.TwoClusterNeutralQuinticBoundary
import Isomerization.TwoClusterAllDirectionBoundaryPatch
import Isomerization.NeutralFragmentRelabelSymmetry

open Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
/-- Every two-fragment equality splice follows from the verified ionic,
dipolar, mixed-order and dispersion alternatives and the single remaining
case of maximal mean moment order two on both fragments. -/
theorem exists_twoClusterBoundaryPatch_of_doubleQuadrupoleSplice
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x)
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons = c) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    let S := {y : AnchoredConfiguration m i | groundEnergy m y.val ≤ c}
    let Patch := ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z
    ((∀ s : ElectronAllocation Bool m.electrons, s ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (s.val a)) →
      HasMaximalNeutralGroundAxialOrder m ν false (Z false) 2 →
      HasMaximalNeutralGroundAxialOrder m ν true (Z true) 2 → Patch) → Patch := by
  intro ν Z S Patch hDouble
  rcases strictNeutral_or_exists_optimalAllocation_oppositeCharges m ν Z with hStrict | ⟨q, hMin, hCharge⟩
  · obtain ⟨p, hp, _, hLeft, hMaxLeft⟩ := exists_canonical_neutralGroundAxialOrder_through_five m ν false (Z false)
    obtain ⟨q, hq, _, hRight, hMaxRight⟩ := exists_canonical_neutralGroundAxialOrder_through_five m ν true (Z true)
    by_cases hLarge : 6 ≤ p + q
    · exact exists_twoClusterBoundaryPatch_of_dispersion_mixtures x Q hQ ξ p q hLarge hLevel.le hStrict hLeft hRight
    have hMax₁ := hMaxLeft (show p < 5 by omega)
    have hMax₂ := hMaxRight (show q < 5 by omega)
    let e : Bool ≃ Bool := Equiv.swap false true
    let ξ' := e.trans ξ
    let ν' := ξ'.symm ∘ nuclearClusterLabel x
    let Z' := relabelFragmentShape m (nuclearClusterLabel x) ξ' Q
    have he₁ : e false = true := Equiv.swap_apply_left false true
    have he₂ : e true = false := Equiv.swap_apply_right false true
    have hShape : relabelFragmentShape m ν e Z = Z' :=
      funext (relabelFragmentShape_trans m (nuclearClusterLabel x) ξ e Q)
    have hStrict' : ∀ s : ElectronAllocation Bool m.electrons, s ≠ neutralFragmentAllocation m ν' →
        (∑ a, fragmentGroundEnergy (nuclearFragment m ν' a) (Z' a) (nuclearFragment m ν' a).electrons) <
          ∑ a, fragmentGroundEnergy (nuclearFragment m ν' a) (Z' a) (s.val a) := by
      have h := (strictNeutralFragmentAllocation_relabel_iff m ν e Z).mpr hStrict
      rw [hShape] at h
      exact h
    have hMax'₁ : HasMaximalNeutralGroundAxialOrder m ν' false (Z' false) q := by
      change HasMaximalNeutralGroundAxialOrder m (e.symm ∘ ν) false (Z' false) q
      rw [← hShape, hasMaximalNeutralGroundAxialOrder_relabel m ν e Z false q, he₁]
      exact hMax₂
    have hMax'₂ : HasMaximalNeutralGroundAxialOrder m ν' true (Z' true) p := by
      change HasMaximalNeutralGroundAxialOrder m (e.symm ∘ ν) true (Z' true) p
      rw [← hShape, hasMaximalNeutralGroundAxialOrder_relabel m ν e Z true p, he₂]
      exact hMax₁
    have hCases : p + q = 2 ∨ p + q = 3 ∨ p + q = 4 ∨ p + q = 5 := by omega
    rcases hCases with h₂ | h₃ | h₄ | h₅
    · obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 1 := by omega
      exact exists_twoClusterBoundaryPatch_of_neutral_dipole x Q hQ ξ hLevel hStrict
        hMax₁.hasUnavoidableDipole hMax₂.hasUnavoidableDipole
    · have h : (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) := by omega
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact exists_twoClusterBoundaryPatch_of_neutral_quadrupole_dipole x Q hQ ξ hLevel hStrict hMax₁ hMax₂
      · exact exists_twoClusterBoundaryPatch_of_neutral_quadrupole_dipole x Q hQ ξ' hLevel hStrict' hMax'₁ hMax'₂
    · have h : (p = 3 ∧ q = 1) ∨ (p = 2 ∧ q = 2) ∨ (p = 1 ∧ q = 3) := by omega
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact exists_twoClusterBoundaryPatch_of_neutral_octupole_dipole x Q hQ ξ hLevel hStrict hMax₁ hMax₂
      · exact hDouble hStrict hMax₁ hMax₂
      · exact exists_twoClusterBoundaryPatch_of_neutral_octupole_dipole x Q hQ ξ' hLevel hStrict' hMax'₁ hMax'₂
    · exact exists_twoClusterBoundaryPatch_of_neutral_quintic x Q hQ ξ hp hq h₅ hLevel hStrict
        hMax₁.hasMixtureAxialOrder hMax₂.hasMixtureAxialOrder
  · exact exists_twoClusterBoundaryPatch_of_optimal_ionic_allocation x Q hQ ξ q hLevel.le hMin hCharge

end Isomerization
