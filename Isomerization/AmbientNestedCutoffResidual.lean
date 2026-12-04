import Isomerization.ScaledProductBallCutoff

open MeasureTheory Filter Set
open scoped ContDiff BigOperators Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem scalarMultiplierL2_apply_apply_eq_zero (f g : Positions n → ℝ)
    (hf : Continuous f) (hg : Continuous g) {A B : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖g x‖ ≤ B)
    (hprod : ∀ x, f x * g x = 0) (u : SpinorL2 n) :
    scalarMultiplierL2 f hf hA (scalarMultiplierL2 g hg hB u) = 0 := by
  apply Lp.ext
  filter_upwards [scalarMultiplierL2_ae f hf hA (scalarMultiplierL2 g hg hB u),
    scalarMultiplierL2_ae g hg hB u, Lp.coeFn_zero ℂ 2 (volume : Measure (Positions n))]
    with x h₁ h₂ hz
  rw [h₁, h₂, smul_smul, hprod, zero_smul]
  exact hz.symm

private theorem ambientCutoffResidual_spin_apply (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    {D L : ℝ} (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
    (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L) (u : SobolevJet n) (s : Spins n) :
    ambientCutoffResidual f hf hD hL u s = ∑ i : Fin n, ∑ j : Fin 3,
      (-(2 : ℂ) • scalarMultiplierL2 (cutoffSlope f i j) (cutoffSlope_contDiff hf i j).continuous
        (fun x => hD x i j) (u (s, some (i, j))) -
        scalarMultiplierL2 (cutoffCurvature f i j) (cutoffCurvature_continuous hf i j)
          (fun x => hL x i j) (u (s, none))) := by
  simp only [ambientCutoffResidual, ContinuousLinearMap.comp_apply]
  change ((∑ i : Fin n, ∑ j : Fin 3, _) : SobolevJet n →L[ℂ] SpinorL2 n) u = _
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rfl

/-- An outer cutoff commutator vanishes on jets clipped by an inner cutoff
whose value and first derivatives miss the outer derivative supports. -/
theorem ambientCutoffResidual_cutoffJet_eq_zero_of_separated_derivatives
    (f g : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A D L K : ℝ} (hA : ∀ x, ‖g x‖ ≤ A)
    (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D) (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L)
    (hK : ∀ x i j, ‖cutoffSlope g i j x‖ ≤ K)
    (hsep : ∀ x i j, (g x = 0 ∧ cutoffSlope g i j x = 0) ∨
      (cutoffSlope f i j x = 0 ∧ cutoffCurvature f i j x = 0)) (u : SobolevJet n) :
    ambientCutoffResidual f hf hD hL (ambientCutoffJet g hg hA hK u) = 0 := by
  apply PiLp.ext
  intro s
  rw [ambientCutoffResidual_spin_apply]
  change (∑ i : Fin n, ∑ j : Fin 3, _) = 0
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  let M := scalarMultiplierL2 (cutoffSlope f i j) (cutoffSlope_contDiff hf i j).continuous (fun x => hD x i j)
  let N := scalarMultiplierL2 (cutoffCurvature f i j) (cutoffCurvature_continuous hf i j) (fun x => hL x i j)
  have h₁ (x : Positions n) : cutoffSlope f i j x * g x = 0 := by
    rcases hsep x i j with h | h <;> simp [h.1]
  have h₂ (x : Positions n) : cutoffSlope f i j x * cutoffSlope g i j x = 0 := by
    rcases hsep x i j with h | h
    · rw [h.2, mul_zero]
    · rw [h.1, zero_mul]
  have h₃ (x : Positions n) : cutoffCurvature f i j x * g x = 0 := by
    rcases hsep x i j with h | h
    · rw [h.1, mul_zero]
    · rw [h.2, zero_mul]
  have hM₁ : M (scalarMultiplierL2 g hg.continuous hA (u (s, some (i, j)))) = 0 :=
    scalarMultiplierL2_apply_apply_eq_zero _ _ _ _ _ _ h₁ _
  have hM₂ : M (scalarMultiplierL2 (cutoffSlope g i j) (cutoffSlope_contDiff hg i j).continuous
      (fun x => hK x i j) (u (s, none))) = 0 :=
    scalarMultiplierL2_apply_apply_eq_zero _ _ _ _ _ _ h₂ _
  have hN : N (scalarMultiplierL2 g hg.continuous hA (u (s, none))) = 0 :=
    scalarMultiplierL2_apply_apply_eq_zero _ _ _ _ _ _ h₃ _
  change (-(2 : ℂ)) • M (ambientCutoffJet g hg hA hK u (s, some (i, j))) -
    N (ambientCutoffJet g hg hA hK u (s, none)) = 0
  rw [ambientCutoffJet_deriv, ambientCutoffJet_mass, map_add, hM₁, hM₂, hN, add_zero, smul_zero, sub_zero]

private theorem scaledProductBallCutoff_nested_derivatives (c : Positions n) {R : ℝ} (hR : 0 < R)
    (x : Positions n) (i : Fin n) (j : Fin 3) :
    (scaledProductBallCutoff c (R / 4) x = 0 ∧ cutoffSlope (scaledProductBallCutoff c (R / 4)) i j x = 0) ∨
      (cutoffSlope (scaledProductBallCutoff c R) i j x = 0 ∧ cutoffCurvature (scaledProductBallCutoff c R) i j x = 0) := by
  let f := scaledProductBallCutoff c R
  let g := scaledProductBallCutoff c (R / 4)
  let U : Set (Positions n) := ⋂ k : Fin n, {y | dist (y k) (c k) < R / 16}
  have hU : IsOpen U := isOpen_iInter_of_finite fun k =>
    isOpen_lt ((continuous_apply k).dist continuous_const) continuous_const
  have hOne (y : Positions n) (hy : y ∈ U) : f y = 1 :=
    scaledProductBallCutoff_one _ _ hR fun k => ((mem_iInter.mp hy) k).le
  have hSlope (y : Positions n) (hy : y ∈ U) : cutoffSlope f i j y = 0 := by
    have hLoc : f =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [hU.mem_nhds hy] with z hz using hOne z hz
    unfold cutoffSlope
    have h0 : fderiv ℝ (fun _ : Positions n => (1 : ℝ)) y = 0 :=
      congrFun (fderiv_const (𝕜 := ℝ) (E := Positions n) (1 : ℝ)) y
    rw [hLoc.fderiv_eq, h0, ContinuousLinearMap.zero_apply]
  by_cases hx : x ∈ U
  · refine Or.inr ⟨hSlope x hx, ?_⟩
    have hLoc : cutoffSlope f i j =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy using hSlope y hy
    unfold cutoffCurvature
    have h0 : fderiv ℝ (fun _ : Positions n => (0 : ℝ)) x = 0 :=
      congrFun (fderiv_const (𝕜 := ℝ) (E := Positions n) (0 : ℝ)) x
    rw [hLoc.fderiv_eq, h0, ContinuousLinearMap.zero_apply]
  · have hh : ¬∀ k : Fin n, dist (x k) (c k) < R / 16 := fun hk => hx (mem_iInter.mpr hk)
    push_neg at hh
    obtain ⟨k, hk⟩ := hh
    let W : Set (Positions n) := {y | R / 32 < dist (y k) (c k)}
    have hW : IsOpen W := isOpen_lt continuous_const ((continuous_apply k).dist continuous_const)
    have hxW : x ∈ W := by change R / 32 < dist (x k) (c k); linarith only [hR, hk]
    have hZero (y : Positions n) (hy : y ∈ W) : g y = 0 := by
      by_contra hz
      have hz' := scaledProductBallCutoff_nonzero c y (by positivity : 0 < R / 4) hz k
      change R / 32 < dist (y k) (c k) at hy
      linarith only [hy, hz']
    refine Or.inl ⟨hZero x hxW, ?_⟩
    have hLoc : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hW.mem_nhds hxW] with y hy using hZero y hy
    unfold cutoffSlope
    have h0 : fderiv ℝ (fun _ : Positions n => (0 : ℝ)) x = 0 :=
      congrFun (fderiv_const (𝕜 := ℝ) (E := Positions n) (0 : ℝ)) x
    rw [hLoc.fderiv_eq, h0, ContinuousLinearMap.zero_apply]

/-- The kinetic residual of the radius-R cutoff is exactly zero on a jet
already localized by the concentric radius-R/4 cutoff. -/
theorem ambientCutoffResidual_scaledProductBallCutoff_skinny_eq_zero (c : Positions n) {R : ℝ} (hR : 0 < R)
    {D L K : ℝ} (hD : ∀ x i j, ‖cutoffSlope (scaledProductBallCutoff c R) i j x‖ ≤ D)
    (hL : ∀ x i j, ‖cutoffCurvature (scaledProductBallCutoff c R) i j x‖ ≤ L)
    (hK : ∀ x i j, ‖cutoffSlope (scaledProductBallCutoff c (R / 4)) i j x‖ ≤ K) (u : SobolevJet n) :
    ambientCutoffResidual (scaledProductBallCutoff c R) (scaledProductBallCutoff_contDiff c R) hD hL
      (ambientCutoffJet (scaledProductBallCutoff c (R / 4)) (scaledProductBallCutoff_contDiff c (R / 4))
        (scaledProductBallCutoff_norm_le_one c (R / 4)) hK u) = 0 :=
  ambientCutoffResidual_cutoffJet_eq_zero_of_separated_derivatives _ _ _ _ _ hD hL hK
    (scaledProductBallCutoff_nested_derivatives c hR) u

end Isomerization
