import Isomerization.AssignmentNeutralFixedRayleigh
import Isomerization.RigidGroundLowCross
import Mathlib.Analysis.Convex.Hull

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

set_option maxHeartbeats 5500000 in
/-- The sixth-order permanent coefficient has one upper bound for all rigid
motions, directions and unit vectors. Four uncut Taylor samples isolate it. -/
theorem exists_neutral_permanent_sixth_upper_rigid_uniform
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
          a 5 ≤ M := by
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
  refine ⟨7400 * (L * H), by positivity, ?_⟩
  intro A B ZA ZB uA vB Y c e he hY₁ hY₂ z hz a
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
  have hRe (r : ℝ) : (assignmentReferenceMultipoleForm m ν ZA ZB S uA vB e r z z).re =
      a 2 * r⁻¹ ^ 3 + a 3 * r⁻¹ ^ 4 + a 4 * r⁻¹ ^ 5 + a 5 * r⁻¹ ^ 6 := by
    simp only [assignmentReferenceMultipoleForm, Complex.add_re, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Fin.sum_univ_four]
    change r⁻¹ ^ 3 * a 2 + r⁻¹ ^ 4 * a 3 + r⁻¹ ^ 5 * a 4 + r⁻¹ ^ 6 * a 5 = _
    ring
  have hSample₁ := hSample 1 (by norm_num)
  have hSample₂ := hSample 2 (by norm_num)
  have hSample₃ := hSample 3 (by norm_num)
  have hSample₄ := hSample 4 (by norm_num)
  rw [hRe] at hSample₁ hSample₂ hSample₃ hSample₄
  norm_num at hSample₁ hSample₂ hSample₃ hSample₄
  linarith only [(abs_le.mp hSample₁).2, (abs_le.mp hSample₂).1,
    (abs_le.mp hSample₃).2, (abs_le.mp hSample₄).1]

set_option maxHeartbeats 4500000 in
/-- A fixed-vector normalized bound retaining the third and fourth coefficients,
so cancellation may take place only after averaging. -/
theorem AssignmentNeutralExpansionBound.fixed_unit_rayleigh_upper_scaled_fifth_all_coefficients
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
    p 5 ≤ M →
      r ^ 5 * (energy Y c r - E₀) ≤ p 2 * r ^ 2 + p 3 * r + p 4 + (M + C) / r := by
  intro S p E₀ hM
  have hUpper := hBound.fixed_unit_rayleigh_upper hD hn₁ hn₂ hu hv Y c e r hr hsep hY₁ hY₂ z hz
  have hRe : assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e.val r (D c e) z =
      p 2 * r⁻¹ ^ 3 + p 3 * r⁻¹ ^ 4 + p 4 * r⁻¹ ^ 5 +
        (p 5 - (D c e z).re) * r⁻¹ ^ 6 := by
    simp only [assignmentNeutralRayleighValue, assignmentReferenceMultipoleForm, Complex.sub_re,
      Complex.add_re, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Fin.sum_univ_four, Complex.smul_re, smul_eq_mul]
    change r⁻¹ ^ 3 * p 2 + r⁻¹ ^ 4 * p 3 + r⁻¹ ^ 5 * p 4 + r⁻¹ ^ 6 * p 5 -
      r⁻¹ ^ 6 * (D c e z).re = _
    ring
  rw [hRe] at hUpper
  have hr₁ : 1 ≤ r := hBound.2.1.trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le hr₁
  have hi : 0 ≤ r⁻¹ := inv_nonneg.mpr hrPos.le
  have hSq : r⁻¹ ^ 2 ≤ r⁻¹ :=
    (pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ hr₁) (show 1 ≤ 2 by decide)).trans_eq (pow_one _)
  have hTail : p 5 - (D c e z).re ≤ M := (sub_le_self _ (hD.re_nonneg c e z)).trans hM
  calc
    _ ≤ r ^ 5 * (p 2 * r⁻¹ ^ 3 + p 3 * r⁻¹ ^ 4 + p 4 * r⁻¹ ^ 5 +
        (p 5 - (D c e z).re) * r⁻¹ ^ 6 + C * r⁻¹ ^ 7) :=
      mul_le_mul_of_nonneg_left hUpper (pow_nonneg hrPos.le _)
    _ = p 2 * r ^ 2 + p 3 * r + p 4 + ((p 5 - (D c e z).re) * r⁻¹ + C * r⁻¹ ^ 2) := by
      field_simp [hrPos.ne']; ring
    _ ≤ _ := by
      rw [div_eq_mul_inv, add_mul]
      exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right hTail hi)
        (mul_le_mul_of_nonneg_left hSq hBound.1)) _

/-- Normalize first, then average the complete three coefficients, allowing the
two lower orders to cancel in the mixture. -/
theorem le_mixed_fifth_after_cancellation
    (r score C : ℝ) {pure : Set (Fin 3 → ℝ)} {mixed : Fin 3 → ℝ}
    (hMix : mixed ∈ convexHull ℝ pure)
    (hPure : ∀ p ∈ pure, score ≤ p 0 * r ^ 2 + p 1 * r + p 2 + C / r)
    (h₀ : mixed 0 = 0) (h₁ : mixed 1 = 0) : score ≤ mixed 2 + C / r := by
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    r ^ 2 • (LinearMap.proj (0 : Fin 3)) + r • (LinearMap.proj (1 : Fin 3)) + LinearMap.proj (2 : Fin 3)
  have hf (p : Fin 3 → ℝ) : f p = p 0 * r ^ 2 + p 1 * r + p 2 := by
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    ring
  have h : pure ⊆ {p | score - C / r ≤ f p} := by
    intro p hp
    change score - C / r ≤ f p
    rw [hf]
    exact sub_le_iff_le_add.mpr (hPure p hp)
  have hm := convexHull_min h (convex_halfSpace_ge f.isLinear _) hMix
  change score - C / r ≤ f mixed at hm
  rw [hf, h₀, h₁, zero_mul, zero_mul, add_zero, zero_add] at hm
  exact sub_le_iff_le_add.mp hm

end Isomerization
