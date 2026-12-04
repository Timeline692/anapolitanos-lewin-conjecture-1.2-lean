import Isomerization.AssignmentNeutralFixedRayleigh
import Isomerization.BufferedTrialShellWitness

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- The physical neutral Rayleigh minimum supplies a buffered entrance
once the true ground energy has a sixth-order margin. The constant in
the sufficient radius comes directly from the two-sided expansion. -/
theorem AssignmentNeutralExpansionBound.exists_unit_buffered_entry_of_energy_margin
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    {C r₀ β κ : ℝ}
    (hBound : AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v D (fun Y _ _ => groundEnergy m Y) C r₀)
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (Y : Configuration m) (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ)
    (hr : max r₀ (2 * C / (κ - β) + 1) ≤ r) (hβκ : β < κ)
    (hSep : c true - c false = r • e.val)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (z₀ : PiLp 2 (fun _ : ι => ℂ)) (hz₀ : ‖z₀‖ = 1) :
    let S := electronicRegionIndices (some ∘ σ) false
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ S
    let J (z : PiLp 2 (fun _ : ι => ℂ)) :=
      assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e.val r (D c e) z + C * r⁻¹ ^ 7
    groundEnergy m Y - E₀ ≤ -(κ / r ^ (6 : ℕ)) →
    ∃ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 ∧
      groundEnergy m Y - E₀ ≤ J z ∧ J z + β / r ^ (6 : ℕ) < 0 := by
  intro S E₀ J hEnergy
  have hr₀ : r₀ ≤ r := (le_max_left _ _).trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le (hBound.2.1.trans hr₀)
  have hRadius : 2 * C < (κ - β) * r := by
    have h := (div_lt_iff₀ (sub_pos.mpr hβκ)).mp
      ((lt_add_one (2 * C / (κ - β))).trans_le ((le_max_right _ _).trans hr))
    simpa only [mul_comm] using h
  obtain ⟨hUpper, z, hz, _, hMin⟩ := hBound.fixed_unit_rayleigh_upper_and_attainment
    hD hn₁ hn₂ hu hv Y c e r hr₀ hSep hY₁ hY₂ z₀ hz₀
  refine ⟨z, hz, hUpper z hz, bufferedTrial_entry_of_sixthOrder_energy_margin hrPos hEnergy ?_ hRadius⟩
  simpa only [J, E₀, S, div_eq_mul_inv, inv_pow] using hMin

end Isomerization
