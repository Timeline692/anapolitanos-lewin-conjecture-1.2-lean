import Isomerization.GroundMixedDispersionDominated
import Isomerization.TwoClusterNeutralBoundary

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7500000 in
/-- Cancellation through the retained permanent orders by a normalized
product mixture makes the actual two-cluster boundary point approachable
from the strict threshold sublevel. -/
theorem twoClusterBoundary_mem_strictClosure_of_neutral_mixed_dispersion
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ b, Configuration (nuclearFragment m (nuclearClusterLabel x) b))
    (hQ : ∀ b j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) b j, b.out) = ↑((Q b).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) (e : {e : Spatial // ‖e‖ = 1}) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (p.val a)) →
    (∀ σ : Fin m.electrons → Bool, clusterAssignmentAllocation σ = neutralFragmentAllocation m ν →
      let S := electronicRegionIndices (some ∘ σ) false
      let m₁ := nuclearFragment m ν false
      let m₂ := nuclearFragment m ν true
      ∀ (h₁ : S.card = m₁.electrons) (h₂ : m.electrons - S.card = m₂.electrons),
        let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Z false) h₁.le
        let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Z true) h₂.le
        let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Z false) S.card))
        let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Z true) (m.electrons - S.card)))
        let U := coulombGroundBasisFormOfBinding m₁ (Z false) hb₁
        let V := coulombGroundBasisFormOfBinding m₂ (Z true) hb₂
        ∃ (ρ : GroundCoefficientMixture I) (τ : GroundCoefficientMixture J) (p q : ℕ),
          6 ≤ p + q ∧
          (∀ d ∈ complexNullCone, ∀ k < p, ρ.axialMoment m ν false (Z false) U d k = 0) ∧
          (∀ d ∈ complexNullCone, ∀ k < q, τ.axialMoment m ν true (Z true) V d k = 0)) →
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  intro ν Z hStrict hMixtures
  obtain ⟨σ, hσ, h₁, h₂, δ, R, hδ, hR, hUpper⟩ :=
    exists_neutralMolecular_mixedProduct_dispersion_margin_rigid_uniform m ν Z
      (relabelNuclearCluster_nuclei_pos x ξ false) (relabelNuclearCluster_nuclei_pos x ξ true) hStrict
  obtain ⟨ρ, τ, p, q, hpq, hLeft, hRight⟩ := hMixtures σ hσ h₁ h₂
  apply twoClusterBoundary_mem_strictClosure_of_neutral_rayBinding x Q hQ ξ σ e R hσ hStrict
  intro Y c r hr hSep hY₁ hY₂
  have hRotation (a : Bool) :
      rotateConfiguration (nuclearFragment m ν a) (SpatialSO3.toIsometry 1) (Z a) = Z a := by
    rw [SpatialSO3.toIsometry_one]
    apply Subtype.ext
    rfl
  have hY₁' : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false)
        (rotateConfiguration (nuclearFragment m ν false) (SpatialSO3.toIsometry 1) (Z false)) := by
    rw [hRotation]
    exact hY₁
  have hY₂' : nuclearFragmentConfiguration m Y ν true =
      translate (nuclearFragment m ν true) (c true)
        (rotateConfiguration (nuclearFragment m ν true) (SpatialSO3.toIsometry 1) (Z true)) := by
    rw [hRotation]
    exact hY₂
  have hMargin := hUpper ρ τ p q hpq hLeft hRight 1 1 e Y c r hr hSep hY₁' hY₂'
  by_contra! hNot
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 1).trans (hR.trans hr)
  have hNonneg := mul_nonneg (pow_nonneg hr₀ 6) (sub_nonneg.mpr hNot)
  linarith only [hNonneg, hMargin, hδ]

end Isomerization
