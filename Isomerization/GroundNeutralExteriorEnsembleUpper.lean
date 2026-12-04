import Isomerization.GroundNeutralExteriorPermanent
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity

open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxHeartbeats 7500000 in
/-- At the same separation and direction, a mixture of normalized
neutral product-ground trials supplies its averaged permanent field
and any common dispersion lower bound to the physical upper estimate. -/
theorem AssignmentNeutralExpansionBound.fixed_ensemble_upper_exteriorPermanent
    {n : ℕ} {ι β : Type*} [Fintype ι] [Fintype β]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    {energy : Configuration m → (Bool → Spatial) → ℝ → ℝ} {C r₀ : ℝ}
    (hBound : AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v D energy C r₀)
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (Y : Configuration m) (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ)
    (hr : r₀ ≤ r) (hSep : c true - c false = r • e.val)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (z : β → PiLp 2 (fun _ : ι => ℂ)) (hz : ∀ b, ‖z b‖ = 1)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hSum : ∑ b, w b = 1)
    {δ : ℝ} (hδ : ∀ b, δ ≤ (D c e (z b)).re) :
    let S := electronicRegionIndices (some ∘ σ) false
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ S
    energy Y c r - E₀ ≤ (∑ b, w b * bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S 1 1 u v (z b) (r • e.val))
      - δ / r ^ (6 : ℕ) + C / r ^ (7 : ℕ) := by
  intro S E₀
  let P (b : β) := bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S 1 1 u v (z b) (r • e.val)
  let E := energy Y c r - E₀
  have hrPos : 0 < r := zero_lt_one.trans_le (hBound.2.1.trans hr)
  have hEach (b : β) : E ≤ P b - δ / r ^ (6 : ℕ) + C / r ^ (7 : ℕ) := by
    have h := hBound.fixed_unit_rayleigh_upper hD hn₁ hn₂ hu hv Y c e r hr hSep hY₁ hY₂ (z b) (hz b)
    have hRay := assignmentNeutralRayleigh_with_error_eq_exteriorPermanent m ν Z₁ Z₂ S 1 1 u v (z b)
      hn₁ hn₂ h₁ h₂ hu hv e.property hrPos C (D c e (z b))
    have hRay' : assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e.val r (D c e) (z b) + C * r⁻¹ ^ 7 =
        P b - (D c e (z b)).re / r ^ (6 : ℕ) + C / r ^ (7 : ℕ) := by
      simpa only [P, assignmentNeutralRayleighValue, rotateConfiguration_one, rotateClosedForm_one] using hRay
    rw [hRay'] at h
    exact h.trans (add_le_add_right (sub_le_sub_left
      (div_le_div_of_nonneg_right (hδ b) (by positivity)) _) _)
  calc
    E = ∑ b, w b * E := by rw [← Finset.sum_mul, hSum, one_mul]
    _ ≤ ∑ b, w b * (P b - δ / r ^ (6 : ℕ) + C / r ^ (7 : ℕ)) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hEach b) (hw b)
    _ = _ := by
      simp only [P, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hSum,
        one_mul]

end Isomerization
