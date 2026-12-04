import Isomerization.AmbientProductBallCutoff
import Isomerization.FragmentRigidCutoff

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

private def scaledGroundCutoffSlopeConstant (n : ℕ) : ℝ :=
  (scaledProductBallCutoff_derivative_bounds n).choose

private theorem scaledGroundCutoffSlopeConstant_nonneg (n : ℕ) :
    0 ≤ scaledGroundCutoffSlopeConstant n :=
  (scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.1

private theorem scaledGroundCutoffSlopeBound (c : Positions n) {R : ℝ} (hR : 0 < R) (x : Positions n)
    (i : Fin n) (j : Fin 3) :
    ‖fderiv ℝ (scaledProductBallCutoff c R) x (coordinateDirection i j)‖ ≤
      scaledGroundCutoffSlopeConstant n / R :=
  ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 c hR).1 x i j

/-- The scaled product of balls applied on the isolated fermionic graph. -/
def scaledGroundBallFormCutoff (c : Spatial) {R : ℝ} (hR : 0 < R) :
    sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n :=
  scalarMultiplier (scaledProductBallCutoff (fun _ : Fin n => c) R) (scaledProductBallCutoff_contDiff _ R)
    (scaledProductBallCutoff_norm_le_one _ R) (scaledGroundCutoffSlopeBound _ hR)
    (fun p x => scaledProductBallCutoff_perm _ R p (fun _ => rfl) x)

theorem scaledGroundBallFormCutoff_ambient (c : Spatial) {R : ℝ} (hR : 0 < R) (u : sobolevGraphClosure n) :
    (formEmbedding n (scaledGroundBallFormCutoff c hR u)).val =
      ambientScaledProductBallCutoff (fun _ => c) R (formEmbedding n u).val := by
  apply PiLp.ext
  intro s
  apply Lp.ext
  have h := scalarMultiplier_mass_ae (scaledProductBallCutoff (fun _ : Fin n => c) R)
    (scaledProductBallCutoff_contDiff _ R) (scaledProductBallCutoff_norm_le_one _ R)
    (scaledGroundCutoffSlopeBound _ hR)
    (fun p x => scaledProductBallCutoff_perm _ R p (fun _ => rfl) x) u s
  exact h.trans (ambientScaledProductBallCutoff_ae (fun _ => c) R (formEmbedding n u).val s).symm

theorem closedMass_scaledGroundBallFormCutoff_le (c : Spatial) {R : ℝ} (hR : 0 < R)
    (u : sobolevGraphClosure n) : closedMass (scaledGroundBallFormCutoff c hR u) ≤ closedMass u := by
  rw [closedMass_eq_norm_sq_formEmbedding, closedMass_eq_norm_sq_formEmbedding]
  change ‖(formEmbedding n (scaledGroundBallFormCutoff c hR u)).val‖ ^ 2 ≤ ‖(formEmbedding n u).val‖ ^ 2
  rw [scaledGroundBallFormCutoff_ambient]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_ambientScaledProductBallCutoff_apply_le _ _ _) 2

private theorem fderiv_scaledGroundBallFormCutoff_zero (c : Spatial) {R : ℝ} (hR : 0 < R)
    (x : Positions n) (hx : x ∉ multiClusterExteriorRegion (R / 16 / 2) (fun _ : Unit => c)) :
    fderiv ℝ (scaledProductBallCutoff (fun _ : Fin n => c) R) x = 0 := by
  have hx' : ∀ i, dist (x i) c < R / 16 := by
    intro i
    by_contra! h
    apply hx
    exact ⟨i, fun _ => by linarith only [h]⟩
  let U : Set (Positions n) := ⋂ i : Fin n, {y | dist (y i) c < R / 16}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const
  have hxe : x ∈ U := mem_iInter.mpr hx'
  have heq : scaledProductBallCutoff (fun _ : Fin n => c) R =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hU.mem_nhds hxe] with y hy
    exact scaledProductBallCutoff_one _ _ hR fun i => ((mem_iInter.mp hy) i).le
  rw [heq.fderiv_eq]
  exact congrFun (fderiv_const (𝕜 := ℝ) (E := Positions n) (1 : ℝ)) x

/-- The exact isolated scaled-cutoff energy excess, with exponential tails in
the physical mass and two inverse powers from the cutoff derivatives. -/
theorem exists_closedFragmentEnergy_scaledGroundBallCutoff_excess_le
    (m : Molecule) (Z : Configuration m) (hn : 0 < n) (hnZ : n ≤ m.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (c : Spatial) {R : ℝ} (hR : 0 < R)
      (u : sobolevGraphClosure n), IsClosedFragmentGroundMinimizer m (translate m c Z) n u →
      let v := scaledGroundBallFormCutoff c hR u
      closedFragmentEnergyForm m (translate m c Z) n v -
        fragmentGroundEnergy m (translate m c Z) n * closedMass v ≤ M / R ^ 2 * Real.exp (-a * R) := by
  obtain ⟨a, M, ha, hM, hTail⟩ := exists_singleClusterGround_exponential_tail_on_compact m hn hnZ
    (K := {Z}) isCompact_singleton (singleton_nonempty _)
  let K := scaledGroundCutoffSlopeConstant n
  have hK : 0 ≤ K := scaledGroundCutoffSlopeConstant_nonneg n
  let C : ℝ := (n : ℝ) * 3 * K ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨a / 8, C * M, by positivity, mul_nonneg hC hM, fun c R hR u hu => ?_⟩
  let A := multiClusterExteriorRegion (n := n) (R / 16 / 2) (fun _ : Unit => c)
  let f := scaledProductBallCutoff (fun _ : Fin n => c) R
  have hWhere (x : Positions n) (hx : x ∉ A) (i : Fin n) (j : Fin 3) :
      fderiv ℝ f x (coordinateDirection i j) = 0 := by
    rw [fderiv_scaledGroundBallFormCutoff_zero c hR x hx, ContinuousLinearMap.zero_apply]
  have hSum (x : Positions n) :
      (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤ C / R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin 3, (K / R) ^ 2 := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            simpa only [Real.norm_eq_abs] using scaledGroundCutoffSlopeBound (fun _ : Fin n => c) hR x i j) 2
      _ = _ := by simp [C, div_pow]; ring
  have hCut := closedFragmentEnergyForm_scalarMultiplier_sub_le_massOn (m := m) (Y := translate m c Z)
    u hu A (measurableSet_multiClusterExteriorRegion _ _) f (scaledProductBallCutoff_contDiff _ R)
    (div_nonneg hC (sq_nonneg R)) (scaledProductBallCutoff_norm_le_one _ R)
    (scaledGroundCutoffSlopeBound _ hR) (fun p x => scaledProductBallCutoff_perm _ R p (fun _ => rfl) x) hWhere hSum
  have hT : closedMassOn A u ≤ Real.exp (-2 * a * (R / 16)) * M :=
    hTail Z (mem_singleton _) c u hu (R / 16)
  refine hCut.trans ((mul_le_mul_of_nonneg_left hT (div_nonneg hC (sq_nonneg R))).trans_eq ?_)
  rw [show -2 * a * (R / 16) = -(a / 8) * R by ring]
  ring

end Isomerization
