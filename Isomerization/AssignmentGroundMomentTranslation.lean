import Isomerization.AssignmentGroundDipoleSource

open Filter MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {n : ℕ}

private theorem farthestClusterDistance_sub_centers_le (σ : Fin n → Bool) (c : Bool → Spatial)
    (hn : 0 < n) (x : Positions n) :
    farthestClusterDistance c x hn ≤
      farthestClusterDistance (fun _ : Bool => (0 : Spatial)) (x - fun i => c (σ i)) hn := by
  let y : Positions n := x - fun i => c (σ i)
  refine Finset.sup'_le _ _ fun i _ => ?_
  have h := Finset.inf'_le (fun a => dist (x i) (c a)) (Finset.mem_univ (σ i))
  have h' : nearestClusterDistance (fun _ : Bool => (0 : Spatial)) (y i) =
      dist (x i) (c (σ i)) := by
    unfold nearestClusterDistance
    have hh : dist (y i) 0 = dist (x i) (c (σ i)) := by
      simp only [dist_eq_norm, y, Pi.sub_apply, sub_zero]
    simp only [hh, Finset.inf'_const]
  exact h.trans (h'.symm.le.trans (Finset.le_sup'
    (fun j => nearestClusterDistance (fun _ : Bool => (0 : Spatial)) (y j)) (Finset.mem_univ i)))

private theorem assignmentGroundProductSum_shift0_ae {ι : Type*} (σ : Fin n → Bool)
    (c : Bool → Spatial) (I : Finset ι) (z : ι → ℂ)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (s : Spins n) :
    (assignmentGroundProductSum σ c I z u v s : Positions n → ℂ) =ᵐ[volume]
      fun x => assignmentGroundProductSum σ (fun _ => 0) I z u v s (x - fun i => c (σ i)) := by
  let d : Positions n := fun i => c (σ i)
  have hm : MeasurePreserving (fun x : Positions n => x + -d) := measurePreserving_add_right volume (-d)
  have h₀ := hm.quasiMeasurePreserving.ae (assignmentGroundProductSum_ae σ (fun _ => 0) I z u v s)
  filter_upwards [assignmentGroundProductSum_ae σ c I z u v s, h₀] with x hc h0
  dsimp only [Function.comp_apply] at h0
  rw [hc]
  change _ = assignmentGroundProductSum σ (fun _ => 0) I z u v s (x - d)
  rw [sub_eq_add_neg, h0]
  simp only [sub_eq_add_neg, neg_zero, ← Pi.zero_def, add_zero, d]

set_option maxHeartbeats 1800000 in
/-- Relative to the centered finite product, the physical sixth moment
cannot grow under independent translations of the two fixed fragments. -/
theorem assignmentPhysicalSixthMoment_productSum_le_centered {ι : Type*}
    (σ : Fin n → Bool) (c : Bool → Spatial) (I : Finset ι) (z : ι → ℂ)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hn : 0 < n) (B : ℝ) :
    let U := assignmentGroundProductSum σ c I z u v
    let U₀ := assignmentGroundProductSum σ (fun _ => 0) I z u v
    (∀ s, Integrable fun x => farthestClusterDistance c x hn ^ 6 * ‖U s x‖ ^ 2) →
    (∀ s, Integrable fun x => farthestClusterDistance (fun _ : Bool => 0) x hn ^ 6 * ‖U₀ s x‖ ^ 2) →
    assignmentPhysicalSixthMoment hn c B U ≤ assignmentPhysicalSixthMoment hn (fun _ => 0) B U₀ := by
  intro U U₀ hU hU₀
  let d : Positions n := fun i => c (σ i)
  have hm : MeasurePreserving (fun x : Positions n => x + -d) := measurePreserving_add_right volume (-d)
  have hae (s : Spins n) : (U s : Positions n → ℂ) =ᵐ[volume] fun x => U₀ s (x + -d) := by
    simpa only [sub_eq_add_neg, d] using assignmentGroundProductSum_shift0_ae σ c I z u v s
  have hsq : ‖U‖ ^ 2 = ‖U₀‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro s _
    rw [spinorL2_norm_sq_eq_integral, spinorL2_norm_sq_eq_integral]
    calc
      _ = ∫ x : Positions n, ‖U₀ s (x + -d)‖ ^ 2 :=
        integral_congr_ae ((hae s).mono fun x h => by rw [h])
      _ = _ := integral_add_right_eq_self (fun x : Positions n => ‖U₀ s x‖ ^ 2) (-d)
  unfold assignmentPhysicalSixthMoment
  rw [hsq]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro s _
  let f (x : Positions n) := farthestClusterDistance (fun _ : Bool => 0) x hn ^ 6 * ‖U₀ s x‖ ^ 2
  have hF : Integrable (fun x => f (x + -d)) := hm.integrable_comp_of_integrable (hU₀ s)
  refine (integral_mono_ae (hU s) hF ?_).trans (integral_add_right_eq_self f (-d)).le
  filter_upwards [hae s] with x h
  have hg : farthestClusterDistance c x hn ≤
      farthestClusterDistance (fun _ : Bool => 0) (x + -d) hn := by
    simpa only [sub_eq_add_neg, d] using farthestClusterDistance_sub_centers_le σ c hn x
  dsimp only [f]
  rw [h]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (farthestClusterDistance_nonneg c x hn) hg 6) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
/-- A fixed finite family has a common physical sixth-moment bound, uniform
over relative translations and coefficient vectors in the unit ball. -/
theorem exists_assignmentPhysicalSixthMoment_productSum_uniform {ι : Type*} [Fintype ι]
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (σ : Fin n → Bool) (B : ℝ)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hn : 0 < n) (h₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (h₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ m₁.electrons)
    (hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ m₂.electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v i)) :
    ∃ N ≥ (0 : ℝ), ∀ (c : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 →
      Real.sqrt (assignmentPhysicalSixthMoment hn c B
        (assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v)) ≤ N := by
  classical
  let c₀ : Bool → Spatial := fun _ => 0
  let V (i : ι) := assignmentGroundProduct σ c₀ (u i) (v i)
  let W (x : Positions n) := farthestClusterDistance c₀ x hn ^ 6
  let F (s : Spins n) (x : Positions n) := (Fintype.card ι : ℝ) * ∑ i, W x * ‖V i s x‖ ^ 2
  let M : ℝ := B ^ 6 * (∑ i, ‖V i‖) ^ 2 + ∑ s, ∫ x, F s x
  have hW (x : Positions n) : 0 ≤ W x := pow_nonneg (farthestClusterDistance_nonneg c₀ x hn) _
  have hF (s : Spins n) : Integrable (F s) := by
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro i _
    have h := integrable_assignmentGroundProductSum_sixthMoment m₁ Z₁ m₂ Z₂ σ c₀
      {i} (fun _ => (1 : ℂ)) u v hn h₁ h₂ hZ₁ hZ₂ (fun j _ => hu j) (fun j _ => hv j) s
    simpa only [W, V, assignmentGroundProductSum, Finset.sum_singleton, one_smul] using h
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, ?_⟩
  intro c z hz
  have hz' (i : ι) : ‖z i‖ ≤ 1 := (PiLp.norm_apply_le z i).trans hz
  let U₀ := assignmentGroundProductSum σ c₀ Finset.univ (fun i => z i) u v
  have hMom (d : Bool → Spatial) (s : Spins n) := integrable_assignmentGroundProductSum_sixthMoment
    m₁ Z₁ m₂ Z₂ σ d Finset.univ (fun i => z i) u v hn h₁ h₂ hZ₁ hZ₂
      (fun j _ => hu j) (fun j _ => hv j) s
  have hMass : ‖U₀‖ ≤ ∑ i, ‖V i‖ := calc
    _ ≤ ∑ i, ‖z i • V i‖ := norm_sum_le Finset.univ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz' i)
  have hPoint (s : Spins n) : ∀ᵐ x : Positions n ∂volume, W x * ‖U₀ s x‖ ^ 2 ≤ F s x := by
    filter_upwards [assignmentGroundProductSum_ae σ c₀ Finset.univ (fun i => z i) u v s,
      ae_all_iff.mpr (fun i : ι => assignmentGroundProduct_ae σ c₀ (u i) (v i) s)] with x hx hVi
    have hEq : U₀ s x = ∑ i, z i * V i s x := by
      rw [hx]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℂ => z i * t) (hVi i).symm
    have hp : ‖U₀ s x‖ ≤ ∑ i, ‖V i s x‖ := by
      rw [hEq]
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hz' i)
    have hsquare : (∑ i, ‖V i s x‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖V i s x‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => ‖V i s x‖))
    calc
      _ ≤ W x * ((Fintype.card ι : ℝ) * ∑ i, ‖V i s x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hp 2).trans hsquare) (hW x)
      _ = _ := by simp only [F, ← Finset.mul_sum]; ring
  have hBound : assignmentPhysicalSixthMoment hn c₀ B U₀ ≤ M := by
    unfold assignmentPhysicalSixthMoment
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hMass 2) (by positivity))
      (Finset.sum_le_sum fun s _ => integral_mono_ae (hMom c₀ s) (hF s) (hPoint s))
  have hTranslate := assignmentPhysicalSixthMoment_productSum_le_centered σ c Finset.univ
    (fun i => z i) u v hn B (hMom c) (hMom c₀)
  exact Real.sqrt_le_sqrt (hTranslate.trans hBound)

end Isomerization

