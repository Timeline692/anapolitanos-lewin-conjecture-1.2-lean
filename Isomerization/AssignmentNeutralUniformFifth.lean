import Isomerization.AssignmentNeutralFixedRayleigh
import Isomerization.RigidGroundLowCross

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

set_option maxHeartbeats 5500000 in
private theorem abs_coefficients_le_of_reciprocal_series
    (a : Fin 4 → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ r : ℝ, 1 ≤ r → |∑ k, a k * r⁻¹ ^ (k.val + 3)| ≤ M) :
    ∀ k, |a k| ≤ 14000 * M := by
  obtain ⟨h₁ₗ, h₁ᵤ⟩ := abs_le.mp (h 1 le_rfl)
  obtain ⟨h₂ₗ, h₂ᵤ⟩ := abs_le.mp (h 2 (by norm_num))
  obtain ⟨h₃ₗ, h₃ᵤ⟩ := abs_le.mp (h 3 (by norm_num))
  obtain ⟨h₄ₗ, h₄ᵤ⟩ := abs_le.mp (h 4 (by norm_num))
  norm_num [Fin.sum_univ_four] at h₁ₗ h₁ᵤ h₂ₗ h₂ᵤ h₃ₗ h₃ᵤ h₄ₗ h₄ᵤ
  intro k
  fin_cases k <;>
    (first
      | change |a 0| ≤ 14000 * M
      | change |a 1| ≤ 14000 * M
      | change |a 2| ≤ 14000 * M
      | change |a 3| ≤ 14000 * M) <;>
    apply abs_le.mpr <;> constructor <;>
    linarith only [hM, h₁ₗ, h₁ᵤ, h₂ₗ, h₂ᵤ, h₃ₗ, h₃ᵤ, h₄ₗ, h₄ᵤ]

set_option maxHeartbeats 6500000 in
/-- The four permanent coefficients have a common absolute bound for
all rigid motions, unit directions and closed unit coefficient balls.
Four distinct samples of the uncut Taylor sum determine the coefficients. -/
theorem exists_neutral_permanent_coefficients_abs_le_rigid_uniform
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true)) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
    0 < S.card → 0 < n - S.card →
    S.card = (nuclearFragment m ν false).electrons →
    n - S.card = (nuclearFragment m ν true).electrons →
    (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i)) →
    (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i)) →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
      let ZA := rotateConfiguration (nuclearFragment m ν false) A Z₁
      let ZB := rotateConfiguration (nuclearFragment m ν true) B Z₂
      let uA (i : ι) := rotateClosedForm S.card A (u i)
      let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
      ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial),
        ‖e‖ ≤ 1 →
        nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) ZA →
        nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) ZB →
        ∀ (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 →
          ∀ k : Fin 4, |(bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S uA vB
            (fun i => z i) (fun i => z i) e k.succ.succ).re| ≤ M := by
  intro S u v hn₁ hn₂ h₁ h₂ hu hv
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  obtain ⟨τ, H, hτ, hH, hMoment⟩ :=
    exists_assignmentGroundProductSum_splitExponentialMoment m₁ Z₁ m₂ Z₂ σ S rfl
      u v hn₁ hn₂ h₁.le h₂.le hu hv
  let b := sourceScale m ν Z₁ Z₂
  let L := 60 * clusterCrossSixthMomentFactor m ν S.card (n - S.card) *
    ((Nat.factorial 5 : ℝ) / (τ / 2) ^ 5) * Real.exp ((τ / 2) * (1 + 2 * b))
  have hL : 0 ≤ L := by
    have hFactor := clusterCrossSixthMomentFactor_nonneg m ν S.card (n - S.card)
    unfold L
    positivity
  refine ⟨14000 * (L * H), by positivity, ?_⟩
  intro A B ZA ZB uA vB Y c e he hY₁ hY₂ z hz
  let X := Positions S.card × Positions (n - S.card)
  let E := electronicClusterFinSplit S
  let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) uA vB
  have hB : 0 ≤ b := (sourceScale_pos m ν Z₁ Z₂).le
  have hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ b := by
    simpa only [b, ZA, ZB, sourceScale_rotate] using dist_le_sourceScale m Y ν ZA ZB c hY₁ hY₂
  have hExp : AssignmentSplitExponentialMomentLE S c τ H U :=
    (assignmentSplitExponentialMomentLE_rotate_iff σ c A B τ H u v (fun i => z i)).mpr
      (hMoment (fun _ => 0) z hz)
  have huA (i : ι) : IsClosedFragmentGroundMinimizer m₁ ZA S.card (uA i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ Z₁ A (u i) (hu i)
  have hvB (i : ι) : IsClosedFragmentGroundMinimizer m₂ ZB (n - S.card) (vB i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ Z₂ B (v i) (hv i)
  have hSample (r : ℝ) (hr : 1 ≤ r) :
      |(assignmentReferenceMultipoleForm m ν ZA ZB S uA vB e r z z).re| ≤ L * H := by
    let ρ (p : X) := max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖
    let K (p : X) := clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2
    let f (s : Spins n) (p : X) := (K p : ℂ) * conj (U s (E.symm p)) * U s (E.symm p)
    let g (s : Spins n) (p : X) := (Real.exp (2 * (τ / 2) * ρ p) * |K p|) * ‖U s (E.symm p)‖ ^ 2
    obtain ⟨hgI, hg⟩ := clusterCrossTaylor_splitMoment_of_exponentialMoment m Y ν S c
      hB hτ hr hY e he U hExp.1
    have hg' : (∑ s, ∫ p, g s p) ≤ L * H :=
      hg.trans (mul_le_mul_of_nonneg_left hExp.2 hL)
    have hPoint (s : Spins n) (p : X) : ‖f s p‖ ≤ g s p := by
      have hρ : 0 ≤ ρ p := (norm_nonneg _).trans (le_max_left _ _)
      have hOne : 1 ≤ Real.exp (2 * (τ / 2) * ρ p) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by positivity)
      have hK : |K p| ≤ Real.exp (2 * (τ / 2) * ρ p) * |K p| :=
        le_mul_of_one_le_left (abs_nonneg _) hOne
      dsimp only [f, g]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
        mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    have hForm : (∑ s, ∫ p, f s p) = assignmentReferenceMultipoleForm m ν ZA ZB S uA vB e r z z :=
      assignmentGround_uncutTaylor_eq_bodyFrameMultipoleMatrix_neutral m Y ν ZA ZB c hY₁ hY₂
        σ e he r uA vB hn₁ hn₂ h₁ h₂ huA hvB z z hz hz
    rw [← hForm]
    calc
      _ ≤ ‖∑ s, ∫ p, f s p‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ s, ‖∫ p, f s p‖ := norm_sum_le _ _
      _ ≤ ∑ s, ∫ p, g s p := by
        refine Finset.sum_le_sum fun s _ => (norm_integral_le_integral_norm _).trans ?_
        exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (hgI s) (Filter.Eventually.of_forall (hPoint s))
      _ ≤ L * H := hg'
  let a (k : Fin 4) := (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S uA vB
    (fun i => z i) (fun i => z i) e k.succ.succ).re
  apply abs_coefficients_le_of_reciprocal_series a (mul_nonneg hL hH)
  intro r hr
  have hRe : (assignmentReferenceMultipoleForm m ν ZA ZB S uA vB e r z z).re =
      ∑ k : Fin 4, a k * r⁻¹ ^ (k.val + 3) := by
    simpa only [Complex.zero_re, Complex.real_smul, mul_zero, sub_zero, zero_mul, add_zero, zero_div,
      div_eq_mul_inv, inv_pow, neutralRayleighCoefficient, ite_self, a] using
      assignmentNeutralRayleigh_with_error_eq_inverse_power_series m ν ZA ZB S uA vB e r 0 z 0
  rw [← hRe]
  exact hSample r hr

/-- The common sixth permanent bound used by the quadrupole estimate
follows from the uniform bound on the complete permanent series. -/
theorem exists_neutral_permanent_sixth_upper_rigid_uniform_of_lower_zero
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true)) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
    0 < S.card → 0 < n - S.card →
    S.card = (nuclearFragment m ν false).electrons →
    n - S.card = (nuclearFragment m ν true).electrons →
    (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i)) →
    (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i)) →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
      let ZA := rotateConfiguration (nuclearFragment m ν false) A Z₁
      let ZB := rotateConfiguration (nuclearFragment m ν true) B Z₂
      let uA (i : ι) := rotateClosedForm S.card A (u i)
      let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
      ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial),
        ‖e‖ ≤ 1 →
        nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) ZA →
        nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) ZB →
        ∀ (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 →
          let a (k : Fin 6) := (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S uA vB
            (fun i => z i) (fun i => z i) e k).re
          a 2 = 0 → a 3 = 0 → a 5 ≤ M := by
  intro S u v hn₁ hn₂ h₁ h₂ hu hv
  obtain ⟨M, hM, hBound⟩ := exists_neutral_permanent_coefficients_abs_le_rigid_uniform
    m ν σ Z₁ Z₂ u v hn₁ hn₂ h₁ h₂ hu hv
  refine ⟨M, hM, ?_⟩
  intro A B ZA ZB uA vB Y c e he hY₁ hY₂ z hz a _ _
  exact (le_abs_self (a 5)).trans (hBound A B Y c e he hY₁ hY₂ z hz 3)

set_option maxHeartbeats 4500000 in
/-- A common upper bound on the sixth permanent coefficient gives the
normalized inverse-fifth estimate with one inverse-radius error constant. -/
theorem AssignmentNeutralExpansionBound.fixed_unit_rayleigh_upper_scaled_fifth_of_permanent_sixth_le
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    {energy : Configuration m → (Bool → Spatial) → ℝ → ℝ} {C r₀ M : ℝ}
    (hBound : AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v D energy C r₀)
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (Y : Configuration m) (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ)
    (hr : r₀ ≤ r) (hsep : c true - c false = r • e.val)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ = 1) :
    let S := electronicRegionIndices (some ∘ σ) false
    let p (k : Fin 6) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z i) e.val k).re
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ S
    p 2 = 0 → p 3 = 0 → p 5 ≤ M →
      r ^ 5 * (energy Y c r - E₀) ≤ p 4 + (M + C) / r := by
  intro S p E₀ hp₂ hp₃ hM
  let a := neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z (D c e z)
  have ha₀ : a 0 = 0 := by
    change p 2 - (if (0 : Fin 4) = 3 then (D c e z).re else 0) = 0
    rwa [if_neg (by decide), sub_zero]
  have ha₁ : a 1 = 0 := by
    change p 3 - (if (1 : Fin 4) = 3 then (D c e z).re else 0) = 0
    rwa [if_neg (by decide), sub_zero]
  have ha₂ : a 2 = p 4 := by
    change p 4 - (if (2 : Fin 4) = 3 then (D c e z).re else 0) = p 4
    rw [if_neg (by decide), sub_zero]
  have ha₃ : a 3 ≤ M := by
    change p 5 - (D c e z).re ≤ M
    exact (sub_le_self _ (hD.re_nonneg c e z)).trans hM
  have hUpper := hBound.fixed_unit_rayleigh_upper_scaled_fifth hD hn₁ hn₂ hu hv
    Y c e r hr hsep hY₁ hY₂ z hz ha₀ ha₁
  change r ^ 5 * (energy Y c r - E₀) ≤ a 2 + a 3 * r⁻¹ + C * r⁻¹ ^ 2 at hUpper
  have hr₁ : 1 ≤ r := hBound.2.1.trans hr
  have hi : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_le_one.trans hr₁)
  have hSq : r⁻¹ ^ 2 ≤ r⁻¹ :=
    (pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ hr₁) (show 1 ≤ 2 by decide)).trans_eq (pow_one _)
  refine hUpper.trans ?_
  rw [ha₂, div_eq_mul_inv, add_mul, add_assoc]
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right ha₃ hi)
    (mul_le_mul_of_nonneg_left hSq hBound.1)) _

end Isomerization
