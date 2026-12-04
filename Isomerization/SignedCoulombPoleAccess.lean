import Isomerization.CoulombExteriorPoleAverage
import Isomerization.ExteriorBallMeanComponent

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- A potential from distinct finite nonzero signed poles has no bounded
negative sublevel component separated from all its attractive poles. -/
theorem exists_attractive_pole_in_signedCoulomb_component_closure
    {ι : Type*} [Fintype ι] (c : ι → Spatial) (b : ι → ℝ)
    (hc : Function.Injective c) (hb : ∀ i, b i ≠ 0)
    {x : Spatial} {θ : ℝ} (hx : x ∉ range c) (hθ : θ < 0)
    (hE : (∑ i, b i * invDistance x (c i)) < θ) :
    ∃ i, b i < 0 ∧ c i ∈ closure (pathComponentIn
      ((range c)ᶜ ∩ {y | (∑ j, b j * invDistance y (c j)) < θ}) x) := by
  classical
  let Ω := (range c)ᶜ
  let f (y : Spatial) := ∑ i, b i * invDistance y (c i)
  let U := Ω ∩ {y | f y < θ}
  let C := pathComponentIn U x
  have hΩ : IsOpen Ω := (finite_range c).isClosed.isOpen_compl
  have hΩsub (i : ι) : Ω ⊆ ({c i}ᶜ : Set Spatial) := fun y hy he =>
    hy ⟨i, (mem_singleton_iff.mp he).symm⟩
  have hf : ContinuousOn f Ω := by
    apply continuousOn_finset_sum
    intro i _
    exact continuousOn_const.mul ((contDiffOn_invDistance_pole (c i)).continuousOn.mono (hΩsub i))
  have hMean (p : Spatial) (hp : p ∈ Ω) : ∃ η > 0, ∀ R > 0, R < η →
      (∫ y in ball p R, f y) = (volume : Measure Spatial).real (ball p R) * f p := by
    obtain ⟨η, hη, hB⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hp)
    have hsep (i : ι) : η ≤ dist p (c i) := by
      by_contra! h
      exact (hB (mem_ball.mpr (by simpa only [dist_comm] using h))) (mem_range_self i)
    refine ⟨η, hη, ?_⟩
    intro R hR hRη
    have hInt (i : ι) : IntegrableOn (fun y => b i * invDistance y (c i)) (ball p R) := by
      have hd : closedBall p R ⊆ ({c i}ᶜ : Set Spatial) :=
        (closedBall_subset_ball hRη).trans (hB.trans (hΩsub i))
      have hCont : ContinuousOn (fun y => b i * invDistance y (c i)) (closedBall p R) :=
        continuousOn_const.mul ((contDiffOn_invDistance_pole (c i)).continuousOn.mono hd)
      exact (hCont.integrableOn_compact (isCompact_closedBall p R)).mono_set ball_subset_closedBall
    unfold f
    rw [integral_finset_sum _ (fun i _ => hInt i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_ball_invDistance_eq (c i) p hR (hRη.trans_le (hsep i))]
    ring
  obtain hFar | ⟨p, hp, hpΩ⟩ :=
    strict_component_unbounded_or_boundary_of_ballMean hΩ hf hMean hx hE
  · let K := ∑ i, |b i|
    let T := K / (-θ) + 1
    have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hT : 0 < T :=
      add_pos_of_nonneg_of_pos (div_nonneg hK (neg_nonneg.mpr hθ.le)) zero_lt_one
    let M := ∑ i, ‖c i‖
    obtain ⟨y, hy, hyr⟩ := hFar (M + T)
    have hyE : f y < θ := (pathComponentIn_subset hy : y ∈ U).2
    have hbound (i : ι) : T ≤ dist y (c i) := by
      have hM : ‖c i‖ ≤ M := Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_univ i)
      have hTri := dist_triangle y (c i) 0
      rw [dist_zero_right, dist_zero_right] at hTri
      linarith only [hyr, hM, hTri]
    have hLower : -K / T ≤ f y := by
      change -(∑ i, |b i|) / T ≤ ∑ i, b i * invDistance y (c i)
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      have hd : 0 < dist y (c i) := hT.trans_le (hbound i)
      rw [invDistance, ← div_eq_mul_inv]
      calc
        -|b i| / T ≤ -|b i| / dist y (c i) := by
          rw [neg_div, neg_div]
          exact neg_le_neg (div_le_div_of_nonneg_left (abs_nonneg _) hT (hbound i))
        _ ≤ _ := div_le_div_of_nonneg_right (neg_abs_le _) hd.le
    have hTheta : θ < -K / T := by
      rw [lt_div_iff₀ hT]
      have hMul : K / (-θ) * (-θ) = K := div_mul_cancel₀ _ (neg_ne_zero.mpr hθ.ne)
      dsimp [T]
      nlinarith only [hMul, hθ]
    linarith only [hyE, hLower, hTheta]
  · have hpRange : p ∈ range c := by simpa only [Ω, mem_compl_iff, not_not] using hpΩ
    obtain ⟨i, rfl⟩ := hpRange
    refine ⟨i, ?_, hp⟩
    by_contra! hbi
    have hbiPos := lt_of_le_of_ne hbi (hb i).symm
    let g (y : Spatial) := ∑ j ∈ (Finset.univ : Finset ι).erase i, b j * invDistance y (c j)
    have hgEq (y : Spatial) : g y + b i * invDistance y (c i) = f y :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    have hg : ContinuousAt g (c i) := by
      let V := (c '' ↑((Finset.univ : Finset ι).erase i))ᶜ
      have hV : IsOpen V := ((Finset.finite_toSet _).image c).isClosed.isOpen_compl
      have hiV : c i ∈ V := fun ⟨j, hj, hEq⟩ => Finset.ne_of_mem_erase hj (hc hEq)
      apply ContinuousOn.continuousAt _ (hV.mem_nhds hiV)
      apply continuousOn_finset_sum
      intro j hj
      exact continuousOn_const.mul ((contDiffOn_invDistance_pole (c j)).continuousOn.mono
        fun y hy he => hy ⟨j, hj, (mem_singleton_iff.mp he).symm⟩)
    obtain ⟨r, hr, hG⟩ := Metric.mem_nhds_iff.mp
      (hg.eventually (Ioi_mem_nhds (sub_lt_self (g (c i)) zero_lt_one)))
    let S := |θ - (g (c i) - 1)| + 1
    let ρ := min r (b i / S)
    have hS : 0 < S := by dsimp [S]; positivity
    have hρ : 0 < ρ := lt_min hr (div_pos hbiPos hS)
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff.mp hp (ball (c i) ρ) isOpen_ball (mem_ball_self hρ)
    have hyU : y ∈ U := pathComponentIn_subset hyC
    have hyd : 0 < dist y (c i) := dist_pos.mpr (by
      intro h
      exact hyU.1 ⟨i, h.symm⟩)
    have hyR : dist y (c i) < ρ := mem_ball.mp hy
    have hyG : g (c i) - 1 < g y := hG (mem_ball.mpr (hyR.trans_le (min_le_left _ _)))
    have hyS : S < b i / dist y (c i) := by
      rw [lt_div_iff₀ hyd]
      calc
        S * dist y (c i) < S * (b i / S) :=
          mul_lt_mul_of_pos_left (hyR.trans_le (min_le_right _ _)) hS
        _ = b i := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hS.ne']
    have hAbs := le_abs_self (θ - (g (c i) - 1))
    have hyE : f y < θ := hyU.2
    rw [← hgEq y, invDistance, ← div_eq_mul_inv] at hyE
    dsimp [S] at hyS
    linarith only [hyE, hyG, hyS, hAbs]

end Isomerization
