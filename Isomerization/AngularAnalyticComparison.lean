import Isomerization.QuadrupoleAngularZeroExit

open Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem analyticAt_planeMatrix_entry (i j a b : Fin 3) (t : ℝ) :
    AnalyticAt ℝ (fun s => planeMatrix i j s a b) t := by
  unfold planeMatrix
  split_ifs
  · exact Real.analyticAt_cos
  · exact analyticAt_const
  · exact Real.analyticAt_sin
  · exact Real.analyticAt_sin.neg
  · exact analyticAt_const

theorem analyticAt_mul_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → M} {t : E}
    (hA : ∀ i j, AnalyticAt ℝ (fun s => A s i j) t)
    (hB : ∀ i j, AnalyticAt ℝ (fun s => B s i j) t) (i j : Fin 3) :
    AnalyticAt ℝ (fun s => (A s * B s) i j) t := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum Finset.univ (fun k _ => (hA i k).mul (hB k j))

private def connectingRotation (S U : SpatialSO3) (angle t : ℝ) : SpatialSO3 :=
  S * planeRotation 0 1 (by decide) (angle * t) * S⁻¹ * U

private theorem analyticAt_connectingRotation (S U : SpatialSO3) (angle t : ℝ) :
    AnalyticAt ℝ (fun s => (connectingRotation S U angle s).val) t := by
  apply AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
  change AnalyticAt ℝ (fun s => (S.val *
    planeMatrix 0 1 (angle * s) * (S⁻¹).val * U.val) i j) t
  refine analyticAt_mul_entries (B := fun _ => U.val)
    (fun a b => ?_) (fun _ _ => analyticAt_const) i j
  refine analyticAt_mul_entries (B := fun _ => (S⁻¹).val)
    (fun a b => ?_) (fun _ _ => analyticAt_const) a b
  exact analyticAt_mul_entries (A := fun _ => S.val) (fun _ _ => analyticAt_const)
    (fun p q => (analyticAt_planeMatrix_entry 0 1 p q (angle * t)).comp
      (analyticAt_const.mul analyticAt_id)) a b

/-- Real-analytic functions in the matrix entries which agree near a proper
frame pair agree at every proper frame pair. Conjugate plane rotations give
one real-analytic curve joining any two pairs. -/
theorem eq_on_frames_of_eventuallyEq (F G : M × M → ℝ)
    (hF : AnalyticOnNhd ℝ F univ) (hG : AnalyticOnNhd ℝ G univ)
    (U : Frames)
    (hLocal : (fun W : Frames => F (W.1.val, W.2.val)) =ᶠ[𝓝 U]
      fun W : Frames => G (W.1.val, W.2.val)) :
    ∀ W : Frames, F (W.1.val, W.2.val) = G (W.1.val, W.2.val) := by
  intro W
  obtain ⟨S, a, ha⟩ := exists_conj_planeRotation (W.1 * U.1⁻¹)
  obtain ⟨T, b, hb⟩ := exists_conj_planeRotation (W.2 * U.2⁻¹)
  let γ (t : ℝ) : Frames := (connectingRotation S U.1 a t, connectingRotation T U.2 b t)
  have hγ₀ : γ 0 = U := by simp [γ, connectingRotation]
  have hγ₁ : γ 1 = W := by simp [γ, connectingRotation, ha, hb]
  have hCont (Q R : SpatialSO3) (angle : ℝ) : Continuous (connectingRotation Q R angle) :=
    ((continuous_const.mul ((continuous_planeRotation 0 1 (by decide)).comp
      (continuous_const.mul continuous_id))).mul continuous_const).mul continuous_const
  have hγ : Continuous γ := (hCont S U.1 a).prodMk (hCont T U.2 b)
  have hγt : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 U) := by
    rw [← hγ₀]
    exact hγ.continuousAt
  let Γ (t : ℝ) : M × M := ((γ t).1.val, (γ t).2.val)
  have hΓ (t : ℝ) : AnalyticAt ℝ Γ t :=
    (analyticAt_connectingRotation S U.1 a t).prod (analyticAt_connectingRotation T U.2 b t)
  have hFΓ : AnalyticOnNhd ℝ (F ∘ Γ) univ :=
    fun t _ => (hF (Γ t) (mem_univ _)).comp (hΓ t)
  have hGΓ : AnalyticOnNhd ℝ (G ∘ Γ) univ :=
    fun t _ => (hG (Γ t) (mem_univ _)).comp (hΓ t)
  have hEqΓ : F ∘ Γ =ᶠ[𝓝 (0 : ℝ)] G ∘ Γ := hLocal.comp_tendsto hγt
  have hEnd := congrFun (hFΓ.eq_of_eventuallyEq hGΓ hEqΓ) 1
  simpa only [Function.comp_apply, Γ, hγ₁] using hEnd

/-- The sign of a locally constant ratio on the negative component fixes
the sign of the globally continued proportionality. -/
theorem negativeProportional_on_frames_of_locallyConstant_ratio (H P : M × M → ℝ)
    (hH : AnalyticOnNhd ℝ H univ) (hP : AnalyticOnNhd ℝ P univ)
    (U : Frames) (hHU : H (U.1.val, U.2.val) < 0) (hPU : 0 < P (U.1.val, U.2.val))
    (hRatio : ∀ᶠ W : Frames in 𝓝 U,
      H (W.1.val, W.2.val) / P (W.1.val, W.2.val) =
        H (U.1.val, U.2.val) / P (U.1.val, U.2.val)) :
    ∃ c : ℝ, c < 0 ∧ ∀ W : Frames, H (W.1.val, W.2.val) = c * P (W.1.val, W.2.val) := by
  let c := H (U.1.val, U.2.val) / P (U.1.val, U.2.val)
  have hPCont : Continuous (fun W : Frames => P (W.1.val, W.2.val)) :=
    (continuousOn_univ.mp (fun W hW => (hP W hW).continuousAt.continuousWithinAt)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hPos : ∀ᶠ W : Frames in 𝓝 U, 0 < P (W.1.val, W.2.val) :=
    hPCont.continuousAt.eventually (lt_mem_nhds hPU)
  have hEq : (fun W : Frames => H (W.1.val, W.2.val)) =ᶠ[𝓝 U]
      fun W : Frames => c * P (W.1.val, W.2.val) := by
    filter_upwards [hRatio, hPos] with W hW hWP
    exact (div_eq_iff hWP.ne').mp hW
  refine ⟨c, div_neg_of_neg_of_pos hHU hPU, ?_⟩
  exact eq_on_frames_of_eventuallyEq H (fun W => c * P W) hH
    (fun W hW => analyticAt_const.mul (hP W hW)) U hEq

/-- A joint quadrupole coefficient is the restriction of a real-analytic
function of all entries of the two ambient matrices. -/
theorem jointQuadrupoleAngular_has_analytic_extension
    {ι : Type*} [Fintype ι] (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M) :
    ∃ H : M × M → ℝ, AnalyticOnNhd ℝ H univ ∧
      ∀ W : Frames, jointQuadrupoleAngular F A B W = H (W.1.val, W.2.val) := by
  let H (W : M × M) := ∑ i, F (W.1 * A i * W.1ᵀ) (W.2 * B i * W.2ᵀ)
  refine ⟨H, ?_, fun _ => rfl⟩
  intro W _
  apply Finset.analyticAt_fun_sum
  intro i _
  have hEntry (X : M × M → M) (hX : AnalyticAt ℝ X W) (a b : Fin 3) :
      AnalyticAt ℝ (fun w => X w a b) W := by
    let row : M →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) a
    let P : M →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).comp row
    exact (P.analyticAt (x := X W)).comp hX
  have hConj (X : M × M → M) (hX : AnalyticAt ℝ X W) (Q : M) :
      AnalyticAt ℝ (fun w => X w * Q * (X w)ᵀ) W := by
    apply AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    exact analyticAt_mul_entries (B := fun w => (X w)ᵀ)
      (fun p q => analyticAt_mul_entries (B := fun _ => Q) (hEntry X hX)
        (fun _ _ => analyticAt_const) p q) (fun p q => hEntry X hX q p) a b
  exact (F.analyticAt_bilinear _).comp
    ((hConj Prod.fst analyticAt_fst (A i)).prod (hConj Prod.snd analyticAt_snd (B i)))

/-- A nontrivial joint quadrupole eigenfunction which is nonnegative on an
open set is strictly positive there. At an interior zero the averaged
rotations give an immediately negative value within the open set. -/
theorem jointQuadrupoleAngular_pos_of_nonneg_on_open
    {ι : Type*} [Fintype ι] (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M)
    (hA : ∀ i, (A i)ᵀ = A i) (hTraceA : ∀ i, (A i).trace = 0)
    (hB : ∀ i, (B i)ᵀ = B i) (hTraceB : ∀ i, (B i).trace = 0)
    (hNonzero : ∃ W, jointQuadrupoleAngular F A B W ≠ 0)
    {s : Set Frames} (hs : IsOpen s) (hSign : ∀ W ∈ s, 0 ≤ jointQuadrupoleAngular F A B W) :
    ∀ U ∈ s, 0 < jointQuadrupoleAngular F A B U := by
  intro U hU
  by_contra! hNot
  have hZero := le_antisymm hNot (hSign U hU)
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hs U hU
  let margin (W : Frames) := dist W U - δ
  have hMargin : Continuous margin := (continuous_id.dist continuous_const).sub continuous_const
  have hMargin₀ : margin U < 0 := by simpa [margin] using neg_lt_zero.mpr hδ
  obtain ⟨W, p, _, hNegative, hBuffer⟩ := exists_negativeArc_of_jointQuadrupoleAngular_zero
    F A B hA hTraceA hB hTraceB U margin hMargin hMargin₀ hZero hNonzero
  have hNear : dist W U < δ := by
    have h := hBuffer 1
    rw [Path.target] at h
    exact sub_neg.mp h
  exact hNegative.not_ge (hSign W (hBall hNear))

end Isomerization.SpatialSO3
