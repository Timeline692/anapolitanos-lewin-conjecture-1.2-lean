import Isomerization.NeutralRayleighContinuity
import Isomerization.NeutralDispersionCenterIndependence

open Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

private theorem eventually_negative_inverse_series (a : Fin 4 → ℝ) (k : Fin 4) {C : ℝ}
    (hC : 0 ≤ C) (hz : ∀ j < k, a j = 0) (hk : a k < 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R, (∑ j, a j * r⁻¹ ^ (j.val + 3)) + C * r⁻¹ ^ 7 < 0 := by
  classical
  let s := Finset.univ.erase k
  let B := (∑ j ∈ s, |a j|) + C
  let R := max 1 (B / (-a k) + 1)
  refine ⟨R, le_max_left _ _, fun r hr => ?_⟩
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hi₀ : 0 < r⁻¹ := inv_pos.mpr hr₀
  have hi₁ : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr₁
  have hTail : (∑ j ∈ s, a j * r⁻¹ ^ (j.val + 3)) ≤ (∑ j ∈ s, |a j|) * r⁻¹ ^ (k.val + 4) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hjk : j < k
    · rw [hz j hjk, zero_mul]
      positivity
    · have hlt : k < j := lt_of_le_of_ne (le_of_not_gt hjk) (Finset.ne_of_mem_erase hj).symm
      calc
        _ ≤ |a j| * r⁻¹ ^ (j.val + 3) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi₀.le hi₁ (by omega)) (abs_nonneg _)
  have hErr : C * r⁻¹ ^ 7 ≤ C * r⁻¹ ^ (k.val + 4) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi₀.le hi₁ (by omega)) hC
  have hR : B / (-a k) + 1 ≤ r := (le_max_right _ _).trans hr
  have hNeg : 0 < -a k := neg_pos.mpr hk
  have hSmall : B * r⁻¹ < -a k := by
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ hr₀).2
    have h := (div_lt_iff₀ hNeg).1 (show B / (-a k) < r by linarith only [hR])
    rwa [mul_comm] at h
  calc
    _ = (∑ j ∈ s, a j * r⁻¹ ^ (j.val + 3)) + a k * r⁻¹ ^ (k.val + 3) + C * r⁻¹ ^ 7 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    _ ≤ a k * r⁻¹ ^ (k.val + 3) + B * r⁻¹ ^ (k.val + 4) := by
      dsimp only [B]
      rw [add_mul]
      linarith only [hTail, hErr]
    _ = (a k + B * r⁻¹) * r⁻¹ ^ (k.val + 3) := by
      rw [show k.val + 4 = (k.val + 3) + 1 by omega, pow_succ]
      ring
    _ < 0 := mul_neg_of_neg_of_pos (by linarith only [hSmall]) (pow_pos hi₀ _)

/-- The real Rayleigh coefficients at orders three through six. Only the
last order contains the reduced-inverse contribution. -/
def neutralRayleighCoefficient {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (e : Spatial) (z : PiLp 2 (fun _ : ι => ℂ)) (dipole : ℂ) (j : Fin 4) : ℝ :=
  (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z i) e j.succ.succ).re -
    if j = 3 then dipole.re else 0

private theorem assignmentNeutralRayleigh_eq_series {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (e : Spatial) (r : ℝ) (z : PiLp 2 (fun _ : ι => ℂ)) (dipole : ℂ) :
    (assignmentReferenceMultipoleForm m ν Z₁ Z₂ S u v e r z z - (r⁻¹ ^ 6 : ℝ) • dipole).re =
      ∑ j, neutralRayleighCoefficient m ν Z₁ Z₂ S u v e z dipole j * r⁻¹ ^ (j.val + 3) := by
  classical
  unfold neutralRayleighCoefficient assignmentReferenceMultipoleForm
  simp only [Complex.sub_re, Complex.re_sum, Complex.real_smul, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [Finset.sum_congr rfl (g := fun j : Fin 4 => if j = 3 then dipole.re * r⁻¹ ^ (j.val + 3) else 0)
      (fun j _ => by by_cases hj : j = 3 <;> simp [hj]), Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    exact mul_comm _ _

/-- The actual scalar Rayleigh trial is the four permanent and dispersion
orders plus the explicit seventh-order error term. -/
theorem assignmentNeutralRayleigh_with_error_eq_inverse_power_series
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (e : Spatial) (r C : ℝ) (z : PiLp 2 (fun _ : ι => ℂ)) (dipole : ℂ) :
    (assignmentReferenceMultipoleForm m ν Z₁ Z₂ S u v e r z z - (r⁻¹ ^ 6 : ℝ) • dipole).re +
      C * r⁻¹ ^ 7 =
      (∑ j : Fin 4, neutralRayleighCoefficient m ν Z₁ Z₂ S u v e z dipole j / r ^ (j.val + 3)) +
        C / r ^ (7 : ℕ) := by
  rw [assignmentNeutralRayleigh_eq_series]
  simp only [div_eq_mul_inv, inv_pow]

set_option maxHeartbeats 4000000 in
/-- A negative leading coefficient on one unit vector gives strict binding
for all sufficiently large separations along that direction. -/
theorem AssignmentNeutralExpansionBound.eventually_below_reference_of_trial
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
    (e : {e : Spatial // ‖e‖ = 1}) (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ = 1) (k : Fin 4) :
    let S := electronicRegionIndices (some ∘ σ) false
    let a := neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z (D (fun _ => 0) e z)
    (∀ j < k, a j = 0) → a k < 0 →
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      R ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      energy Y c r < fullProductGroundEnergy (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ S := by
  intro S a hLower hk
  obtain ⟨hC, _, hBound'⟩ := hBound.zero_centers hD
  obtain ⟨R, hR, hNeg⟩ := eventually_negative_inverse_series a k hC hLower hk
  refine ⟨max r₀ R, hR.trans (le_max_right _ _), fun Y c r hr hsep hY₁ hY₂ => ?_⟩
  let X := PiLp 2 (fun _ : ι => ℂ)
  let f (w : X) : ℝ := (assignmentReferenceMultipoleForm m ν Z₁ Z₂ S u v e.val r w w -
    (r⁻¹ ^ 6 : ℝ) • D (fun _ => 0) e w).re
  have hLow : Continuous (fun w : X => assignmentReferenceMultipoleForm m ν Z₁ Z₂ S u v e.val r w w) := by
    unfold assignmentReferenceMultipoleForm
    exact continuous_finset_sum _ fun j _ => continuous_const.mul
      (continuous_bodyFrameMultipoleMatrixCoefficient_diagonal m Y ν σ Z₁ Z₂ c e.val e.property.le
        hY₁ hY₂ hn₁ hn₂ h₁ h₂ u v hu hv _)
  obtain ⟨W, U, _, _, hPair⟩ := hD (fun _ => 0) e
  have hDisp : Continuous (D (fun _ => 0) e) := by
    rw [funext hPair]
    exact W.continuous.inner ((fullProductAmbientEmbedding S).continuous.comp (continuous_subtype_val.comp
      (U.continuous.comp W.continuous)))
  have hf : Continuous f := Complex.continuous_re.comp (hLow.sub (continuous_const.smul hDisp))
  have hImg : BddBelow (f '' Metric.sphere (0 : X) 1) := (isCompact_sphere _ _).bddBelow_image hf.continuousOn
  have hSet : {t : ℝ | ∃ w : X, ‖w‖ = 1 ∧ t = f w} = f '' Metric.sphere (0 : X) 1 := by
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, by simpa only [Metric.mem_sphere, dist_zero_right] using hw, rfl⟩
    · rintro ⟨w, hw, hEq⟩
      exact ⟨w, by simpa only [Metric.mem_sphere, dist_zero_right] using hw, hEq.symm⟩
  have hMin := csInf_le (hSet.symm ▸ hImg) (show f z ∈ {t : ℝ | ∃ w : X, ‖w‖ = 1 ∧ t = f w} from ⟨z, hz, rfl⟩)
  have hUpper := (abs_le.mp (hBound' Y c e r ((le_max_left _ _).trans hr) hsep hY₁ hY₂)).2
  have hSeries : f z = ∑ j, a j * r⁻¹ ^ (j.val + 3) :=
    assignmentNeutralRayleigh_eq_series m ν Z₁ Z₂ S u v e.val r z (D (fun _ => 0) e z)
  have hNegative : f z + C * r⁻¹ ^ 7 < 0 := hSeries.symm ▸ hNeg r ((le_max_right _ _).trans hr)
  exact sub_neg.mp (lt_of_le_of_lt
    (le_trans (sub_le_iff_le_add.mp hUpper) (by simpa only [add_comm] using add_le_add_right hMin (C * r⁻¹ ^ 7)))
    hNegative)

end Isomerization
