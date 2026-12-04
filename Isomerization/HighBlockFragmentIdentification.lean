import Isomerization.HighBlockCentre

open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

theorem highCellDecoupled_eq_translated
    {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (c : Bool → Spatial)
    (hY₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true =
      translate (nuclearFragment m ν true) (c true) Z₂)
    (S : Finset (Fin n)) (ρ : ℝ) (σ : Fin n → Bool) (E : ℝ) :
    HighCellDecoupled m Y ν S ρ c σ E =
      fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
        (translate (nuclearFragment m ν false) (c false) Z₁)
        (nuclearFragment m ν true) (translate (nuclearFragment m ν true) (c true) Z₂)
        S (clusterAssignmentCell ρ c σ) E :=
  congrArg₂ (fun Y₁ Y₂ => fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false) Y₁
    (nuclearFragment m ν true) Y₂ S (clusterAssignmentCell ρ c σ) E) hY₁ hY₂

theorem clusterOccupationThreshold_assignment_eq_fullProductGroundEnergy
    {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (σ : Fin n → Bool) :
    clusterOccupationThreshold m Y ν (clusterAssignmentAllocation σ) =
      fullProductGroundEnergy (nuclearFragment m ν false)
        (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
        (nuclearFragmentConfiguration m Y ν true) (electronicRegionIndices (some ∘ σ) false) := by
  unfold clusterOccupationThreshold fullProductGroundEnergy
  rw [Fintype.sum_bool, ← electronicRegionIndices_some_comp_card σ false,
    ← electronicRegionIndices_some_comp_card σ true, electronicRegionIndices_bool_true_eq_compl,
    clusterComplementCard, add_comm]

theorem boolCentres_eq (c : Bool → Spatial) : (fun a : Bool => if a then c true else c false) = c := by
  funext a
  cases a <;> rfl

end Isomerization
