import Isomerization.PhysicalVaryingOverlapClosedGraph

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-- The spin-weighted mean of the actual averaged overlap multiplier is
bounded by the number of shifts when the closed state has mass one. -/
theorem abs_mean_physicalOverlapAverage_le (u : sobolevGraphClosure n) (hu : closedMass u = 1)
    (T : Finset (Positions n)) (hT : T.Nonempty) (σ : Positions n → ℝ) (hσ : ∀ s ∈ T, |σ s| ≤ 1)
    (θ : Positions n → ℝ) (hθ : Measurable θ) (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    let d := finiteTranslateOverlap T hT (fun x => θ x * b x)
    let g := permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ b d ε)
    |∫ x, g x * b x ^ 2| ≤ T.card := by
  intro b d g
  let C : ℝ := T.card
  have hb : Measurable b := measurable_closed_spinMassAmplitude u
  have hd : Measurable d := measurable_finiteTranslateOverlap T hT _ (hθ.mul hb)
  have hb₀ (x : Positions n) : 0 ≤ b x := Real.sqrt_nonneg _
  have hd₀ (x : Positions n) : 0 ≤ d x := by
    apply (Finset.le_inf'_iff hT _).2
    exact fun s _ => mul_nonneg (hθ₀ _) (hb₀ _)
  have hdb (s : Positions n) (hs : s ∈ T) (x : Positions n) : d (x - s) ≤ b x := by
    have hLe := Finset.inf'_le (f := fun q => θ (x - s + q) * b (x - s + q)) hs
    exact (by simpa only [sub_add_cancel] using hLe : d (x - s) ≤ θ x * b x).trans
      (mul_le_of_le_one_left (hb₀ x) (hθ₁ x))
  have hgA (x : Positions n) : ‖g x‖ ≤ C := (norm_physicalOverlapAverage_le T σ hd₀ hdb hε x).trans (calc
    _ ≤ ∑ _s ∈ T, (1 : ℝ) := Finset.sum_le_sum hσ
    _ = C := by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
  have hgLab : Measurable (labelledRegularizedOverlapMultiplier T σ b d ε) := by
    unfold labelledRegularizedOverlapMultiplier
    exact Finset.measurable_fun_sum _ fun s _ => measurable_const.mul
      (((hd.comp (measurable_id.sub measurable_const)).pow_const 2).div
        ((hb.pow_const 2).add measurable_const))
  have hg : Measurable g := by
    unfold g permutationAverageMultiplier
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun q _ => hgLab.comp
      (measurePreserving_spatialPermutation q).measurable)
  have hBint : Integrable (fun x => b x ^ 2) := integrable_closed_spinMassAmplitude_sq u
  have hOne : (∫ x, b x ^ 2) = 1 := by
    simp only [b, spinMassAmplitude, spinMassDensity, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [integral_finset_sum _ (fun s _ => spinorL2_integrable_norm_sq (u.val (s, none)))]
    exact (closedMass_eq_integral u).symm.trans hu
  have hPoint (x : Positions n) : |g x * b x ^ 2| ≤ C * b x ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (b x))]
    exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hgA x) (sq_nonneg _)
  have hGi : Integrable (fun x => g x * b x ^ 2) :=
    (hBint.const_mul C).mono' (hg.mul (hb.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hPoint x)
  calc
    _ ≤ ∫ x, |g x * b x ^ 2| := abs_integral_le_integral_abs
    _ ≤ ∫ x, C * b x ^ 2 := integral_mono hGi.abs (hBint.const_mul C) hPoint
    _ = C := by rw [integral_const_mul, hOne, mul_one]

private theorem ae_closedGraph_sub_real_smul {v w : sobolevGraphClosure n} (a : ℝ) (s : Spins n) :
    ((v - (a : ℂ) • w).val (s, none) : Positions n → ℂ) =ᵐ[volume]
      fun x => v.val (s, none) x - a • w.val (s, none) x := by
  filter_upwards [Lp.coeFn_sub (v.val (s, none)) ((a : ℂ) • w.val (s, none)),
    Lp.coeFn_smul (a : ℂ) (w.val (s, none))] with x h₁ h₂
  change ((v.val (s, none) - (a : ℂ) • w.val (s, none) : SpinorL2 n) : Positions n → ℂ) x = _
  rw [h₁]
  change v.val (s, none) x - ((a : ℂ) • w.val (s, none) : SpinorL2 n) x = _
  rw [h₂, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem ae_closedGraph_add_real_smul {v w : sobolevGraphClosure n} (a : ℝ) (s : Spins n) :
    ((v + (a : ℂ) • w).val (s, none) : Positions n → ℂ) =ᵐ[volume]
      fun x => v.val (s, none) x + a • w.val (s, none) x := by
  filter_upwards [Lp.coeFn_add (v.val (s, none)) ((a : ℂ) • w.val (s, none)),
    Lp.coeFn_smul (a : ℂ) (w.val (s, none))] with x h₁ h₂
  change ((v.val (s, none) + (a : ℂ) • w.val (s, none) : SpinorL2 n) : Positions n → ℂ) x = _
  rw [h₁]
  change v.val (s, none) x + ((a : ℂ) • w.val (s, none) : SpinorL2 n) x = _
  rw [h₂, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

/-- A common graph bound for the centered multiplier and its square, for
normalized states and any varying family of labelled cutoff locations,
finite shifts, sign weights and positive regularization parameters. -/
theorem exists_varyingCenteredPhysicalOverlap_uniformGraph {I : Type*} {L : ℝ} (hL : 0 < L)
    (T : I → Finset (Positions n)) (hT : ∀ k, (T k).Nonempty) (N : ℕ) (hN : ∀ k, (T k).card ≤ N)
    (σ : I → Positions n → ℝ) (hσ : ∀ k s, |σ k s| ≤ 1) (c : I → Positions n)
    (u : I → sobolevGraphClosure n) {G : ℝ} (hG : ∀ k, ‖u k‖ ≤ G) (hu : ∀ k, closedMass (u k) = 1) :
    let ψ (k : I) : Spinor n := fun t x => (u k).val (t, none) x
    let b (k : I) := spinMassAmplitude (ψ k)
    let d (k : I) := finiteTranslateOverlap (T k) (hT k) (fun x => labelledPhysicalOverlapCutoff L (c k) x * b k x)
    let g (k : I) (ε : ℝ) := permutationAverageMultiplier (labelledRegularizedOverlapMultiplier (T k) (σ k) (b k) (d k) ε)
    let μ (k : I) (ε : ℝ) := ∫ x, g k ε x * b k x ^ 2
    ∃ D : ℝ, ∀ k ε, 0 < ε → ∃ w₁ w₂ : sobolevGraphClosure n,
      ‖w₁‖ ≤ D ∧ ‖w₂‖ ≤ D ∧
      (∀ s : Spins n, w₁.val (s, none) =ᵐ[volume] fun x => (g k ε x - μ k ε) • ψ k s x) ∧
      (∀ s : Spins n, w₂.val (s, none) =ᵐ[volume] fun x => (g k ε x - μ k ε) ^ 2 • ψ k s x) := by
  intro ψ b d g μ
  obtain ⟨D₁, h₁⟩ := exists_varyingPhysicalOverlapAveragePower_closedDirichletFormDomain hL
    (fun _ => Set.univ) T hT N hN σ hσ c (fun _ _ _ _ => trivial) u hG 1 one_ne_zero
  obtain ⟨D₂, h₂⟩ := exists_varyingPhysicalOverlapAveragePower_closedDirichletFormDomain hL
    (fun _ => Set.univ) T hT N hN σ hσ c (fun _ _ _ _ => trivial) u hG 2 (by norm_num)
  let C : ℝ := N
  refine ⟨max (D₁ + C * G) (D₂ + 2 * C * D₁ + C ^ 2 * G), fun k ε hε => ?_⟩
  obtain ⟨v₁, _, hD₁, hM₁⟩ := h₁ k ε hε
  obtain ⟨v₂, _, hD₂, hM₂⟩ := h₂ k ε hε
  let a := μ k ε
  have ha : |a| ≤ C := (abs_mean_physicalOverlapAverage_le (u k) (hu k) (T k) (hT k) (σ k)
    (fun s _ => hσ k s) _ (contDiff_labelledPhysicalOverlapCutoff L (c k)).continuous.measurable
    (fun x => (labelledPhysicalOverlapCutoff_unit_interval L (c k) x).1)
    (fun x => (labelledPhysicalOverlapCutoff_unit_interval L (c k) x).2) hε).trans (Nat.cast_le.mpr (hN k))
  let w₁ := v₁ - (a : ℂ) • u k
  let w₂ := v₂ - ((2 * a : ℝ) : ℂ) • v₁ + ((a ^ 2 : ℝ) : ℂ) • u k
  refine ⟨w₁, w₂, ?_, ?_, fun s => ?_, fun s => ?_⟩
  · apply le_max_of_le_left
    refine (norm_sub_le _ _).trans (add_le_add hD₁ ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ha (hG k) (norm_nonneg _) (Nat.cast_nonneg _)
  · apply le_max_of_le_right
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hD₂ ?_)) ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hD₁ (norm_nonneg _) (by positivity)
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg a), ← sq_abs a]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) (hG k) (norm_nonneg _) (sq_nonneg _)
  · filter_upwards [ae_closedGraph_sub_real_smul (v := v₁) (w := u k) a s, hM₁ s] with x hx hV
    rw [hx, hV, pow_one, sub_smul]
  · filter_upwards [ae_closedGraph_add_real_smul (v := v₂ - ((2 * a : ℝ) : ℂ) • v₁) (w := u k) (a ^ 2) s,
      ae_closedGraph_sub_real_smul (v := v₂) (w := v₁) (2 * a) s, hM₁ s, hM₂ s] with x hAdd hSub hV₁ hV₂
    rw [hAdd, hSub, hV₁, hV₂, pow_one]
    change g k ε x ^ 2 • ψ k s x - (2 * a) • (g k ε x • ψ k s x) + a ^ 2 • ψ k s x =
      (g k ε x - a) ^ 2 • ψ k s x
    module

end Isomerization
