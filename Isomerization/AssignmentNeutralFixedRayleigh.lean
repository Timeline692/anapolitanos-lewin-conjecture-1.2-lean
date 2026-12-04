import Isomerization.NeutralRayleighTrial

open Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- The actual sixth-order neutral Rayleigh expression before adding the error. -/
def assignmentNeutralRayleighValue {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S₀ : Finset (Fin n)) (u : ι → sobolevGraphClosure S₀.card) (v : ι → sobolevGraphClosure (n - S₀.card))
    (e : Spatial) (r : ℝ) (dispersion : PiLp 2 (fun _ : ι => ℂ) → ℂ) (z : PiLp 2 (fun _ : ι => ℂ)) : ℝ :=
  (assignmentReferenceMultipoleForm m ν Z₁ Z₂ S₀ u v e r z z - (r⁻¹ ^ 6 : ℝ) • dispersion z).re

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
/-- The physical expansion gives the Rayleigh upper bound on every unit vector and
its attained minimum lies within twice the remainder of the true energy difference. -/
theorem AssignmentNeutralExpansionBound.fixed_unit_rayleigh_upper_and_attainment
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
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card) (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (Y : Configuration m) (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ)
    (hr : r₀ ≤ r) (hsep : c true - c false = r • e.val)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (z₀ : PiLp 2 (fun _ : ι => ℂ)) (hz₀ : ‖z₀‖ = 1) :
    (∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 → energy Y c r - fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ (electronicRegionIndices (some ∘ σ) false) ≤
      assignmentNeutralRayleighValue m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r (D c e) z + C * r⁻¹ ^ 7) ∧
      ∃ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 ∧ (∀ w : PiLp 2 (fun _ : ι => ℂ), ‖w‖ = 1 →
        assignmentNeutralRayleighValue m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r (D c e) z ≤
        assignmentNeutralRayleighValue m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r (D c e) w) ∧
        assignmentNeutralRayleighValue m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r (D c e) z + C * r⁻¹ ^ 7 ≤
          energy Y c r - fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ (electronicRegionIndices (some ∘ σ) false) + 2 * C * r⁻¹ ^ 7 := by
  let f := assignmentNeutralRayleighValue m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r (D c e)
  have hLow : Continuous (fun w : PiLp 2 (fun _ : ι => ℂ) => assignmentReferenceMultipoleForm m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r w w) := by
    unfold assignmentReferenceMultipoleForm
    exact continuous_finset_sum _ fun j _ => continuous_const.mul
      (continuous_bodyFrameMultipoleMatrixCoefficient_diagonal m Y ν σ Z₁ Z₂ c e.val e.property.le
        hY₁ hY₂ hn₁ hn₂ h₁ h₂ u v hu hv _)
  obtain ⟨W, U, _, _, hPair⟩ := hD c e
  have hDisp : Continuous (D c e) := by
    rw [funext hPair]
    exact W.continuous.inner ((fullProductAmbientEmbedding (electronicRegionIndices (some ∘ σ) false)).continuous.comp (continuous_subtype_val.comp
      (U.continuous.comp W.continuous)))
  have hf : Continuous f := Complex.continuous_re.comp (hLow.sub (continuous_const.smul hDisp))
  let values := {t : ℝ | ∃ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 ∧ t = f z}
  have hSet : values = f '' Metric.sphere (0 : PiLp 2 (fun _ : ι => ℂ)) 1 := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, by simpa only [Metric.mem_sphere, dist_zero_right] using hz, rfl⟩
    · rintro ⟨z, hz, hEq⟩
      exact ⟨z, by simpa only [Metric.mem_sphere, dist_zero_right] using hz, hEq.symm⟩
  have hCompact : IsCompact values := hSet.symm ▸ (isCompact_sphere _ _).image hf
  have hBelow : BddBelow values := hCompact.bddBelow
  have hNe : values.Nonempty := ⟨f z₀, z₀, hz₀, rfl⟩
  have hEstimate : |energy Y c r - fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ (electronicRegionIndices (some ∘ σ) false) - sInf values| ≤ C * r⁻¹ ^ 7 :=
    hBound.2.2 Y c e r hr hsep hY₁ hY₂
  refine ⟨fun z hz => ?_, ?_⟩
  · have hMin := csInf_le hBelow (show f z ∈ values from ⟨z, hz, rfl⟩)
    linarith only [hMin, (abs_le.mp hEstimate).2]
  · obtain ⟨t, ht⟩ := hCompact.exists_isLeast hNe
    obtain ⟨z, hz, rfl⟩ := ht.1
    refine ⟨z, hz, fun w hw => ht.2 (show f w ∈ values from ⟨w, hw, rfl⟩), ?_⟩
    rw [ht.csInf_eq] at hEstimate
    linarith only [(abs_le.mp hEstimate).1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
/-- The fixed-vector variational estimate with the actual multipole and dispersion terms. -/
theorem AssignmentNeutralExpansionBound.fixed_unit_rayleigh_upper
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
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card) (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (Y : Configuration m) (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ)
    (hr : r₀ ≤ r) (hsep : c true - c false = r • e.val)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ = 1) :
    energy Y c r - fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ (electronicRegionIndices (some ∘ σ) false) ≤ assignmentNeutralRayleighValue m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r (D c e) z +
      C * r⁻¹ ^ 7 := by
  exact (hBound.fixed_unit_rayleigh_upper_and_attainment
    hD hn₁ hn₂ hu hv Y c e r hr hsep hY₁ hY₂ z hz).1 z hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
/-- Multiplying the upper bound by the fifth power of the separation leaves the
fifth-order coefficient and the explicit sixth- and seventh-order contributions. -/
theorem AssignmentNeutralExpansionBound.fixed_unit_rayleigh_upper_scaled_fifth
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
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card) (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (Y : Configuration m) (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ)
    (hr : r₀ ≤ r) (hsep : c true - c false = r • e.val)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ = 1)
    (h₀ : neutralRayleighCoefficient m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val z (D c e z) 0 = 0)
    (h₁' : neutralRayleighCoefficient m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val z (D c e z) 1 = 0) :
    r ^ 5 * (energy Y c r - fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ (electronicRegionIndices (some ∘ σ) false)) ≤
      neutralRayleighCoefficient m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val z (D c e z) 2 +
      neutralRayleighCoefficient m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val z (D c e z) 3 * r⁻¹ + C * r⁻¹ ^ 2 := by
  let a := neutralRayleighCoefficient m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val z (D c e z)
  change a 0 = 0 at h₀
  change a 1 = 0 at h₁'
  have hUpper := hBound.fixed_unit_rayleigh_upper hD hn₁ hn₂ hu hv Y c e r hr hsep hY₁ hY₂ z hz
  have hSeries : assignmentNeutralRayleighValue m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r (D c e) z =
      a 2 * r⁻¹ ^ 5 + a 3 * r⁻¹ ^ 6 := by
    unfold assignmentNeutralRayleighValue
    have hEq : (assignmentReferenceMultipoleForm m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false) u v e.val r z z -
        (r⁻¹ ^ 6 : ℝ) • D c e z).re = ∑ j : Fin 4, a j * r⁻¹ ^ (j.val + 3) := by
      unfold a neutralRayleighCoefficient assignmentReferenceMultipoleForm
      simp only [Complex.sub_re, Complex.re_sum, Complex.real_smul, ← Complex.ofReal_pow,
        ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · rw [Finset.sum_congr rfl (g := fun j : Fin 4 =>
          if j = 3 then (D c e z).re * r⁻¹ ^ (j.val + 3) else 0)
          (fun j _ => by by_cases hj : j = 3 <;> simp [hj]), Finset.sum_ite_eq',
          if_pos (Finset.mem_univ _)]
        exact mul_comm _ _
    rw [hEq, Fin.sum_univ_four, h₀, h₁']
    simp
  rw [hSeries] at hUpper
  have hr₀ : 0 < r := zero_lt_one.trans_le (hBound.2.1.trans hr)
  calc
    _ ≤ r ^ 5 * (a 2 * r⁻¹ ^ 5 + a 3 * r⁻¹ ^ 6 + C * r⁻¹ ^ 7) :=
      mul_le_mul_of_nonneg_left hUpper (pow_nonneg hr₀.le _)
    _ = _ := by field_simp [hr₀.ne']; ring

set_option maxHeartbeats 4000000 in
/-- At a fixed direction, frame and vector, the normalized inverse-fifth bound
has one inverse-radius error constant for all center placements and radii. -/
theorem AssignmentNeutralExpansionBound.fixed_unit_rayleigh_upper_scaled_fifth_uniform_centers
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
    a 0 = 0 → a 1 = 0 → ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      r₀ ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      r ^ 5 * (energy Y c r - E₀) ≤ a 2 + (|a 3| + C) / r := by
  intro S a E₀ h₀ h₁' Y c r hr hsep hY₁ hY₂
  have hDc := hD.eq_at_zero_centers c e z
  have hUpper := hBound.fixed_unit_rayleigh_upper_scaled_fifth hD hn₁ hn₂ hu hv
    Y c e r hr hsep hY₁ hY₂ z hz
  rw [hDc] at hUpper
  have hUpper := hUpper h₀ h₁'
  have hr₁ : 1 ≤ r := hBound.2.1.trans hr
  have hi : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_le_one.trans hr₁)
  have hSq : r⁻¹ ^ 2 ≤ r⁻¹ :=
    (pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ hr₁) (show 1 ≤ 2 by decide)).trans_eq (pow_one _)
  refine hUpper.trans ?_
  change a 2 + a 3 * r⁻¹ + C * r⁻¹ ^ 2 ≤ a 2 + (|a 3| + C) / r
  rw [div_eq_mul_inv, add_mul, add_assoc]
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hi)
    (mul_le_mul_of_nonneg_left hSq hBound.1)) _

set_option maxHeartbeats 4000000 in
/-- The reduced-inverse contribution has nonnegative real part on every coefficient vector. -/
theorem AssignmentNeutralDispersionModel.re_nonneg
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (z : PiLp 2 (fun _ : ι => ℂ)) :
    0 ≤ (D c e z).re := by
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := translate m₁ (c false) Z₁
  let Y₂ := translate m₂ (c true) Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let J := fullProductAmbientEmbedding S
  letI : FiniteDimensional ℂ K := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  obtain ⟨W, U, _, hWeak, hPair⟩ := hD c e
  let f := W z
  let q := U f
  have hE : fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S = fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S := by
    simp only [Y₁, Y₂, fullProductGroundEnergy, fragmentGroundEnergy_translate]
  have hTest := hWeak f q.val
  change fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S)
    q.val q.val = inner ℂ (J q.val) (f - P f) at hTest
  rw [hE] at hTest
  have hP : P = K.starProjection := fullProductAmbientGroundProjection_eq_starProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hPMem : P f ∈ K := by rw [hP]; exact K.starProjection_apply_mem f
  have hOrtho : J q.val ∈ Kᗮ := fullProductAmbientEmbedding_mem_groundOrthogonal m₁ Y₁ m₂ Y₂ S hb₁ hb₂ q
  have hLeftZero : inner ℂ (P f) (J q.val) = 0 := (Submodule.mem_orthogonal K _).mp hOrtho _ hPMem
  have hRightZero : inner ℂ (J q.val) (P f) = 0 := by rw [← inner_conj_symm, hLeftZero, map_zero]
  rw [inner_sub_right, hRightZero, sub_zero] at hTest
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hLower := fullDecoupledGroundComplement_massGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hGap q.val q.property
  rw [fullProductFormMass_eq_norm_sq_ambientEmbedding] at hLower
  rw [hPair z]
  change 0 ≤ (inner ℂ f (J q.val)).re
  rw [← inner_conj_symm, Complex.conj_re, ← hTest]
  exact (mul_nonneg hg.le (sq_nonneg _)).trans hLower

end Isomerization
