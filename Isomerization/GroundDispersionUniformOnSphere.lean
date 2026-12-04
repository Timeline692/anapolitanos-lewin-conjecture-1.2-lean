import Isomerization.GroundHarmonicDispersionField
import Isomerization.NeutralGroundDispersionPositive

open Set

noncomputable section
namespace Isomerization

private theorem isCompact_norm_eq_one {V : Type*} [NormedAddCommGroup V]
    [ProperSpace V] : IsCompact {x : V | ‖x‖ = 1} := by
  have h : {x : V | ‖x‖ = 1} = Metric.sphere (0 : V) 1 := by
    ext x
    simp only [mem_setOf_eq, Metric.mem_sphere, dist_zero_right]
  rw [h]
  exact isCompact_sphere _ _

set_option maxHeartbeats 3000000 in
/-- For fixed oriented fragment shapes, one strictly positive dispersion
bound works for every placement, unit separation direction and normalized
vector of the complete physical product ground space. -/
theorem AssignmentNeutralDispersionModel.exists_uniform_positive_on_spheres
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
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card) :
    ∃ b : ℝ, 0 < b ∧ ∀ c e z, ‖z‖ = 1 → b ≤ (D c e z).re := by
  let V := PiLp 2 (fun _ : ι => ℂ)
  let Dir := {e : Spatial // ‖e‖ = 1}
  let c₀ : Bool → Spatial := fun _ => 0
  by_cases hUnit : ∃ z : V, ‖z‖ = 1
  · obtain ⟨z₀, hz₀⟩ := hUnit
    let F (p : Dir × V) : ℝ := (D c₀ p.1 p.2).re
    have hContinuous := @AssignmentNeutralDispersionModel.continuous_direction_coefficients
      n ι _ m ν σ Z₁ Z₂ h₁ h₂ u v D hD c₀
    have hc : Continuous F := Complex.continuous_re.comp hContinuous
    letI : CompactSpace Dir := isCompact_iff_compactSpace.mp isCompact_norm_eq_one
    let K : Set (Dir × V) := univ ×ˢ {z | ‖z‖ = 1}
    have hK : IsCompact K := isCompact_univ.prod isCompact_norm_eq_one
    let e₀ : Dir := ⟨dipoleDirectionAxis 0, norm_dipoleDirectionAxis 0⟩
    have hNonempty : K.Nonempty := ⟨(e₀, z₀), mem_univ _, hz₀⟩
    have hPos (p : Dir × V) (hp : p ∈ K) : 0 < F p := by
      obtain ⟨e, z⟩ := p
      have hz : z ≠ 0 := by
        intro h
        have hOne : ‖z‖ = 1 := hp.2
        rw [h, norm_zero] at hOne
        exact zero_ne_one hOne
      exact @AssignmentNeutralDispersionModel.pos_of_nonzero n ι _ m ν σ Z₁ Z₂ h₁ h₂ u v D
        hD hCoords hn₁ hn₂ c₀ e z hz
    obtain ⟨b, hb, hBound⟩ := Spectral.positive_lower_bound_on_compact hK hNonempty hc.continuousOn hPos
    refine ⟨b, hb, fun c e z hz => ?_⟩
    rw [@AssignmentNeutralDispersionModel.eq_at_zero_centers n ι _ m ν σ Z₁ Z₂ h₁ h₂ u v D hD c e z]
    exact hBound (e, z) ⟨mem_univ _, hz⟩
  · exact ⟨1, zero_lt_one, fun _ _ z hz => (hUnit ⟨z, hz⟩).elim⟩

end Isomerization
