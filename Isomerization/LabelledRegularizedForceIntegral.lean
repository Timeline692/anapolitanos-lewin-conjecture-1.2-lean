import Isomerization.FiniteTranslateForcePairing
import Isomerization.PhysicalMultiplierAveraging

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-- The actual signed multiplier integral is the sum of the regularized
overlap integrals from the force-pairing limit. -/
theorem integral_labelledRegularizedOverlapMultiplier_mul_sq (T : Finset (Positions n))
    (σ b d K : Positions n → ℝ) (hb : Measurable b) (hd : Measurable d) (hK : Measurable K)
    (hInt : ∀ s ∈ T, Integrable (fun x => |K x| * d (x - s) ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => labelledRegularizedOverlapMultiplier T σ b d ε x * K x * b x ^ 2) ∧
    (∫ x, labelledRegularizedOverlapMultiplier T σ b d ε x * K x * b x ^ 2) =
      ∑ s ∈ T, σ s * ∫ x, K x * d (x - s) ^ 2 * (b x ^ 2 / (b x ^ 2 + ε)) := by
  let F (s x : Positions n) := K x * d (x - s) ^ 2 * (b x ^ 2 / (b x ^ 2 + ε))
  have hTerm (s : Positions n) (hs : s ∈ T) : Integrable (F s) := by
    have hd' := (hd.comp (measurable_id.sub measurable_const : Measurable (fun x => x - s))).pow_const 2
    have hDen := (hb.pow_const 2).add (measurable_const : Measurable (fun _ : Positions n => ε))
    refine (hInt s hs).mono' (((hK.mul hd').mul ((hb.pow_const 2).div hDen)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      have hB : 0 < b x ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
      have hNonneg := div_nonneg (sq_nonneg (b x)) hB.le
      have hLe := (div_le_one hB).2 (le_add_of_nonneg_right hε.le)
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (d (x - s))), abs_of_nonneg hNonneg]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (sq_nonneg _)) hLe
  have hEq : (fun x => labelledRegularizedOverlapMultiplier T σ b d ε x * K x * b x ^ 2) =
      fun x => ∑ s ∈ T, σ s * F s x := by
    funext x
    simp only [labelledRegularizedOverlapMultiplier, Finset.sum_mul, F]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hEq]
  refine ⟨integrable_finset_sum _ (fun s hs => (hTerm s hs).const_mul _), ?_⟩
  rw [integral_finset_sum _ (fun s hs => (hTerm s hs).const_mul _)]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

/-- The centered force integral of the actual signed multiplier converges
to the finite difference of the force weighted by the common overlap. -/
theorem tendsto_labelledRegularizedOverlapMultiplier_centered_force
    (T : Finset (Positions n)) (σ b d K : Positions n → ℝ)
    (hb : Measurable b) (hd : Measurable d) (hK : Measurable K)
    (hSupport : ∀ s ∈ T, ∀ᵐ x ∂volume, b x = 0 → d (x - s) = 0)
    (hInt : ∀ s ∈ T, Integrable (fun x => |K x| * d (x - s) ^ 2))
    (hMass : ∀ s ∈ T, Integrable (fun x => d (x - s) ^ 2)) (hCancel : ∑ s ∈ T, σ s = 0)
    (center : ℝ) :
    Tendsto (fun ε : ℝ =>
      (∫ x, labelledRegularizedOverlapMultiplier T σ b d ε x * K x * b x ^ 2) -
        center * (∫ x, labelledRegularizedOverlapMultiplier T σ b d ε x * b x ^ 2))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (∫ x, d x ^ 2 * ∑ s ∈ T, σ s * K (x + s))) := by
  have hLim := tendsto_finiteTranslate_centered_force_pairing T σ b d K hb hd hK hSupport hInt hMass hCancel center
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Set.Ioi 0)] with ε hε
  have hε' : 0 < ε := hε
  have hForce := (integral_labelledRegularizedOverlapMultiplier_mul_sq T σ b d K hb hd hK hInt hε').2
  have hm (s : Positions n) (hs : s ∈ T) : Integrable (fun x => |(1 : ℝ)| * d (x - s) ^ 2) := by
    simpa only [abs_one, one_mul] using hMass s hs
  have hMean := (integral_labelledRegularizedOverlapMultiplier_mul_sq T σ b d (fun _ => 1)
    hb hd measurable_const hm hε').2
  simp only [mul_one, one_mul] at hMean
  rw [hForce, hMean]

end Isomerization
