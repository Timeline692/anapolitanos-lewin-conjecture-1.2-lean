import Isomerization.GroundDipoleCutoffContradiction
import Isomerization.GroundDispersionFromNoninvariance

noncomputable section
namespace Isomerization

set_option maxHeartbeats 3000000 in
/-- For two bound neutral fragments with complete ground coordinates, the
physical sixth-order dispersion is strictly positive on every nonzero
ground coefficient vector, at every unit direction and placement. -/
theorem AssignmentNeutralDispersionModel.pos_of_nonzero
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hCoords : AssignmentZeroCentreGroundCoordinates m ν σ Z₁ Z₂ h₁ h₂ u v)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (z : PiLp 2 (fun _ : ι => ℂ)) (hz : z ≠ 0) :
    0 < (D c e z).re := by
  refine hD.pos_of_dipole_noninvariance hCoords hn₁ hn₂ c e z hz ?_
  intro q f hq hf
  exact productDipoleSource_not_mem_fullProductAmbientGroundSpan _ _ _ _ _
    hn₁ h₁ hn₂ h₂ _ _ e.val _ _ e.property q hq f hf

end Isomerization
