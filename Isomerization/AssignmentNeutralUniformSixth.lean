import Isomerization.AssignmentNeutralFixedRayleigh

noncomputable section
namespace Isomerization

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- On a fixed body slice where the first three permanent expectations
vanish, the sixth-order energy bound has the actual permanent coefficient
minus the physical dispersion, uniformly in the placements of the centres. -/
theorem AssignmentNeutralExpansionBound.fixed_unit_rayleigh_upper_scaled_sixth_uniform_centers
    {n : ℕ} {ι : Type*} [Fintype ι]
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
    (e : {e : Spatial // ‖e‖ = 1}) (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ = 1) :
    let S := electronicRegionIndices (some ∘ σ) false
    let a := neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z (D (fun _ => 0) e z)
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ S
    (∀ k : Fin 4, k < 3 → a k = 0) → ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      r₀ ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      r ^ 6 * (energy Y c r - E₀) ≤ a 3 + C / r := by
  intro S a E₀ hZero Y c r hr hsep hY₁ hY₂
  have hDc := hD.eq_at_zero_centers c e z
  have hFive := hBound.fixed_unit_rayleigh_upper_scaled_fifth hD hn₁ hn₂ hu hv
    Y c e r hr hsep hY₁ hY₂ z hz
  rw [hDc] at hFive
  have hF := hFive (hZero 0 (by decide)) (hZero 1 (by decide))
  change r ^ 5 * (energy Y c r - E₀) ≤ a 2 + a 3 * r⁻¹ + C * r⁻¹ ^ 2 at hF
  rw [hZero 2 (by decide), zero_add] at hF
  have hr₀ : 0 < r := zero_lt_one.trans_le (hBound.2.1.trans hr)
  calc
    _ = r * (r ^ 5 * (energy Y c r - E₀)) := by ring
    _ ≤ r * (a 3 * r⁻¹ + C * r⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hF hr₀.le
    _ = _ := by field_simp [hr₀.ne']


open scoped BigOperators in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
/-- Averaging the neutral Rayleigh trials gives the full permanent
series with any common lower bound on the physical dispersion. -/
theorem AssignmentNeutralExpansionBound.fixed_ensemble_rayleigh_upper_series_of_dispersion_lower_bound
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
    (e : {e : Spatial // ‖e‖ = 1}) (z : β → PiLp 2 (fun _ : ι => ℂ)) (hz : ∀ b, ‖z b‖ = 1)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hSum : ∑ b, w b = 1)
    {δ : ℝ} (hδ : ∀ c b, δ ≤ (D c e (z b)).re) :
    let S := electronicRegionIndices (some ∘ σ) false
    let p (k : Fin 4) := ∑ b, w b * neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val (z b) 0 k
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ S
    ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      r₀ ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      energy Y c r - E₀ ≤ (∑ k : Fin 4, (p k - if k = 3 then δ else 0) / r ^ (k.val + 3)) + C / r ^ 7 := by
  intro S p E₀ Y c r hr hSep hY₁ hY₂
  let H := energy Y c r - E₀
  let a (b : β) := neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val (z b) (δ : ℂ)
  let adjusted (k : Fin 4) := p k - if k = 3 then δ else 0
  let f (b : β) := ∑ k : Fin 4, a b k / r ^ (k.val + 3)
  have hr₀ : 0 < r := zero_lt_one.trans_le (hBound.2.1.trans hr)
  have hWeighted (k : Fin 4) : (∑ b, w b * a b k) = adjusted k := by
    simp only [a, adjusted, p, neutralRayleighCoefficient, Complex.zero_re, Complex.ofReal_re,
      ite_self, sub_zero, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hSum, one_mul]
  have hEach (b : β) : H ≤ f b + C / r ^ 7 := by
    have h := hBound.fixed_unit_rayleigh_upper hD hn₁ hn₂ hu hv Y c e r hr hSep hY₁ hY₂ (z b) (hz b)
    rw [assignmentNeutralRayleighValue, assignmentNeutralRayleigh_with_error_eq_inverse_power_series] at h
    refine h.trans (add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _)
    apply div_le_div_of_nonneg_right _ (pow_nonneg hr₀.le _)
    unfold a neutralRayleighCoefficient
    split_ifs
    · rw [Complex.ofReal_re]
      exact sub_le_sub_left (hδ c b) _
    · exact le_rfl
  have hCombine : H ≤ (∑ k : Fin 4, adjusted k / r ^ (k.val + 3)) + C / r ^ 7 := calc
    _ = ∑ b, w b * H := by rw [← Finset.sum_mul, hSum, one_mul]
    _ ≤ ∑ b, w b * (f b + C / r ^ 7) :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hEach b) (hw b)
    _ = (∑ b, w b * f b) + C / r ^ 7 := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hSum, one_mul]
    _ = _ := by
      simp only [f, Finset.mul_sum, ← mul_div_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_div, hWeighted]
  exact hCombine

open scoped BigOperators in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
/-- A reference ensemble can cancel the three lower permanent terms
after averaging while retaining any common physical dispersion lower bound. -/
theorem AssignmentNeutralExpansionBound.fixed_ensemble_upper_scaled_sixth_of_dispersion_lower_bound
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
    (e : {e : Spatial // ‖e‖ = 1}) (z : β → PiLp 2 (fun _ : ι => ℂ)) (hz : ∀ b, ‖z b‖ = 1)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hSum : ∑ b, w b = 1)
    {δ : ℝ} (hδ : ∀ c b, δ ≤ (D c e (z b)).re) :
    let S := electronicRegionIndices (some ∘ σ) false
    let p (k : Fin 4) := ∑ b, w b * neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val (z b) 0 k
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ S
    (∀ k : Fin 4, k < 3 → p k = 0) → ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      r₀ ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      r ^ 6 * (energy Y c r - E₀) ≤ p 3 - δ + C / r := by
  intro S p E₀ hZero Y c r hr hSep hY₁ hY₂
  let H := energy Y c r - E₀
  let adjusted (k : Fin 4) := p k - if k = 3 then δ else 0
  have hr₀ : 0 < r := zero_lt_one.trans_le (hBound.2.1.trans hr)
  have hCombine : H ≤ (∑ k : Fin 4, adjusted k / r ^ (k.val + 3)) + C / r ^ 7 :=
    hBound.fixed_ensemble_rayleigh_upper_series_of_dispersion_lower_bound
      hD hn₁ hn₂ hu hv e z hz w hw hSum hδ Y c r hr hSep hY₁ hY₂
  have h₀ : adjusted 0 = 0 := by simp [adjusted, hZero 0 (by decide)]
  have h₁ : adjusted 1 = 0 := by simp [adjusted, hZero 1 (by decide)]
  have h₂ : adjusted 2 = 0 := by simp [adjusted, hZero 2 (by decide)]
  rw [Fin.sum_univ_four, h₀, h₁, h₂] at hCombine
  have hSix : H ≤ (p 3 - δ) / r ^ 6 + C / r ^ 7 := by
    simpa only [zero_div, zero_add] using hCombine
  calc
    _ ≤ r ^ 6 * ((p 3 - δ) / r ^ 6 + C / r ^ 7) := mul_le_mul_of_nonneg_left hSix (pow_nonneg hr₀.le _)
    _ = _ := by field_simp [hr₀.ne']

open scoped BigOperators in
/-- The inverse-sixth estimate with only the averaged permanent
coefficient on the right follows by dispersion nonnegativity. -/
theorem AssignmentNeutralExpansionBound.fixed_ensemble_upper_scaled_sixth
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
    (e : {e : Spatial // ‖e‖ = 1}) (z : β → PiLp 2 (fun _ : ι => ℂ)) (hz : ∀ b, ‖z b‖ = 1)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hSum : ∑ b, w b = 1) :
    let S := electronicRegionIndices (some ∘ σ) false
    let p (k : Fin 4) := ∑ b, w b * neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val (z b) 0 k
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ S
    (∀ k : Fin 4, k < 3 → p k = 0) → ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      r₀ ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      r ^ 6 * (energy Y c r - E₀) ≤ p 3 + C / r := by
  simpa only [sub_zero] using hBound.fixed_ensemble_upper_scaled_sixth_of_dispersion_lower_bound
    hD hn₁ hn₂ hu hv e z hz w hw hSum (fun c b => hD.re_nonneg c e (z b))

end Isomerization
