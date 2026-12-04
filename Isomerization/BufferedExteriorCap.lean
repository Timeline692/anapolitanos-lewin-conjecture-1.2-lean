import Isomerization.AngularFlowHaar
import Isomerization.BufferedCapSubmean
import Isomerization.CapLeadingSelection
import Isomerization.ExteriorSixthCap

open Set Metric MeasureTheory
open scoped Matrix

noncomputable section
namespace Isomerization

/-- A physical component with a sixth-order margin on every sufficiently
large sphere contains a whole exterior cylinder for the frozen realization.
For earlier leading orders the leading profile has a null zero set. -/
theorem exists_capCylinder_of_bufferedExteriorTrial
    {X H : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (realize : Spatial → X) {E : X → ℝ} (hE : Continuous E) (D : ℝ) (anchor : X)
    (P : Spatial → ℝ) (Z : Spatial → H) (C α R : ℝ) (hα : 0 < α) (hR : 0 ≤ R)
    (hP : ContDiffOn ℝ 2 P {x | x ≠ 0}) (hZ : ContDiffOn ℝ 2 Z {x | x ≠ 0})
    (hTrace : ∀ x, R < ‖x‖ →
      (spatialHessianMatrix (bufferedExteriorTrial P Z C α) x).trace ≤ 0)
    (hRealize : ContinuousOn realize {y | R < ‖y‖})
    (hEnergy : ∀ y, R < ‖y‖ →
      E (realize y) - D ≤ bufferedExteriorTrial P Z C 0 y)
    {F : UnitSpatialSphere → ℝ} (hF : Continuous F) (C₁ : ℝ) (k : ℕ) (hk : k ≤ 6)
    (hKind : k = 6 ∨ (volume : Measure Spatial).toSphere {e | F e = 0} = 0)
    (hApprox : ∀ r, R + 1 ≤ r → ∀ e : UnitSpatialSphere,
      |r ^ k * bufferedExteriorTrial P Z C 0 (r • e.val) - F e| ≤ C₁ / r)
    (hShell : ∀ r, R + 1 ≤ r → ∃ e : UnitSpatialSphere,
      bufferedExteriorTrial P Z C 0 (r • e.val) ≤ -(2 * α / r ^ 6) ∧
      JoinedIn {q | E q < D} anchor (realize (r • e.val))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, max (R + 1) 1 ≤ T ∧ ∃ V : Set UnitSpatialSphere,
      IsOpen V ∧ IsPathConnected V ∧ ∀ r > T, ∀ e ∈ V,
        bufferedExteriorTrial P Z C 0 (r • e.val) ≤ -(δ / r ^ 6) ∧
        JoinedIn {q | E q < D} anchor (realize (r • e.val)) := by
  classical
  let S := R + 1
  let O : Set Spatial := {y | R < ‖y‖}
  let U : Set X := {q | E q < D}
  let J (r : ℝ) (e : UnitSpatialSphere) := bufferedExteriorTrial P Z C 0 (r • e.val)
  let g (y : Spatial) := -bufferedExteriorTrial P Z C α y
  let u := capComponentCutoff O realize U anchor (fun t => max t 0) g
  let rayPoint (q : Ici S × UnitSpatialSphere) : Spatial := q.1.val • q.2.val
  let realizeDir (q : Ici S × UnitSpatialSphere) : X := realize (rayPoint q)
  have hRS : R < S := lt_add_one R
  have hS₁ : 1 ≤ S := by dsimp [S]; linarith only [hR]
  have hS : 0 < S := zero_lt_one.trans_le hS₁
  have hNorm (r : ℝ) (hr : 0 ≤ r) (e : UnitSpatialSphere) : ‖r • e.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
      mem_sphere_zero_iff_norm.mp e.property, mul_one]
  have hRay (q : Ici S × UnitSpatialSphere) : rayPoint q ∈ O := by
    change R < ‖q.1.val • q.2.val‖
    rw [hNorm q.1.val (hS.le.trans q.1.property)]
    exact hRS.trans_le q.1.property
  have hRayCont : Continuous rayPoint :=
    (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)
  have hRealizeDir : Continuous realizeDir := hRealize.comp_continuous hRayCont hRay
  have hEnergyDir (r : Ici S) (e : UnitSpatialSphere) (_ : 1 ≤ r.val) :
      E (realizeDir (r, e)) - D ≤ J r.val e := hEnergy _ (hRay (r, e))
  suffices ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, max S 1 ≤ T ∧ ∃ V : Set UnitSpatialSphere,
      IsOpen V ∧ IsPathConnected V ∧ ∀ r : Ici S, T < r.val → ∀ e ∈ V,
        J r.val e ≤ -(δ / r.val ^ 6) ∧ JoinedIn U anchor (realizeDir (r, e)) by
    obtain ⟨δ, hδ, T, hT, V, hV, hConn, hCylinder⟩ := this
    exact ⟨δ, hδ, T, hT, V, hV, hConn, fun r hr =>
      hCylinder ⟨r, (le_max_left S 1).trans (hT.trans hr.le)⟩ hr⟩
  rcases hKind with hSix | hNull
  · letI : Fact (Module.finrank ℝ Spatial = 2 + 1) := ⟨by simp [Spatial]⟩
    letI : LocPathConnectedSpace UnitSpatialSphere :=
      ChartedSpace.locPathConnectedSpace (H := EuclideanSpace ℝ (Fin 2)) (M := UnitSpatialSphere)
    refine exists_exteriorCapCylinder_of_sixthOrder_margin hS (mul_pos two_pos hα)
      realizeDir hRealizeDir E D anchor J hF C₁
      (fun r e => by simpa only [hSix] using hApprox r.val r.property e) hEnergyDir ?_
    intro r
    obtain ⟨e, he, hPath⟩ := hShell r.val r.property
    have hr : 0 < r.val := hS.trans_le r.property
    refine ⟨e, ?_, hPath⟩
    calc
      r.val ^ 6 * J r.val e ≤ r.val ^ 6 * -(2 * α / r.val ^ 6) :=
        mul_le_mul_of_nonneg_left he (pow_nonneg hr.le _)
      _ = -(2 * α) := by field_simp
  · have hg (x : Spatial) :
        g x = -bufferedExteriorTrial P Z C 0 x - α / ‖x‖ ^ (6 : ℕ) := by
      change -bufferedExteriorTrial P Z C α x =
        -bufferedExteriorTrial P Z C 0 x - α / ‖x‖ ^ (6 : ℕ)
      simp only [bufferedExteriorTrial_apply, zero_div, add_zero, neg_add_rev, sub_eq_add_neg]
      ring
    have hO : IsOpen O := isOpen_lt continuous_const continuous_norm
    have hU : IsOpen U := isOpen_lt hE continuous_const
    let A := O ∩ realize ⁻¹' pathComponentIn U anchor
    have hA : IsOpen A := hRealize.isOpen_inter_preimage hO (hU.pathComponentIn anchor)
    have hgCont : ContinuousOn g O :=
      ((contDiffOn_bufferedExteriorTrial P Z C α hP hZ).continuousOn.neg).mono
        (fun x (hx : R < ‖x‖) => norm_pos_iff.mp (hR.trans_lt hx))
    have hu : Measurable u := by
      have hPart : ContinuousOn ((fun t : ℝ => max t 0) ∘ g) A :=
        (continuous_id.max continuous_const).comp_continuousOn (hgCont.mono inter_subset_left)
      change Measurable (A.indicator ((fun t : ℝ => max t 0) ∘ g))
      rw [← Set.piecewise_eq_indicator]
      exact
        hPart.measurable_piecewise (continuousOn_const (c := (0 : ℝ))) hA.measurableSet
    have hBound : BddAbove (u '' {x | S ≤ ‖x‖}) := by
      obtain ⟨M, hM⟩ := exists_abs_bound_of_continuous_on_compact hF
      let N : ℝ := (M : ℝ) + |C₁|
      have hN : 0 ≤ N := add_nonneg M.coe_nonneg (abs_nonneg _)
      refine ⟨N, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      let r := ‖x‖
      have hr₁ : 1 ≤ r := hS₁.trans hx
      have hr : 0 < r := zero_lt_one.trans_le hr₁
      let e : UnitSpatialSphere := ⟨r⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hr, inv_mul_cancel₀ hr.ne']⟩
      have hRec : r • e.val = x := smul_inv_smul₀ hr.ne' x
      have hErr : C₁ / r ≤ |C₁| := calc
        _ ≤ |C₁| / r := div_le_div_of_nonneg_right (le_abs_self _) hr.le
        _ ≤ _ := (div_le_iff₀ hr).2 (by nlinarith only [abs_nonneg C₁, hr₁])
      have hScaled : -N ≤ r ^ k * bufferedExteriorTrial P Z C 0 x := by
        have hLower := (abs_le.mp (hApprox r hx e)).1
        rw [hRec] at hLower
        dsimp only [N]
        linarith only [hLower, hErr, (abs_le.mp (hM e)).1]
      have hJ : -N ≤ bufferedExteriorTrial P Z C 0 x := by
        by_contra! hBad
        have hLe : bufferedExteriorTrial P Z C 0 x ≤ 0 := by linarith only [hBad, hN]
        have hMul : r ^ k * bufferedExteriorTrial P Z C 0 x ≤
            bufferedExteriorTrial P Z C 0 x := by
          simpa only [one_mul] using mul_le_mul_of_nonpos_right (one_le_pow₀ hr₁) hLe
        exact hBad.not_ge (hScaled.trans hMul)
      have hgLe : g x ≤ N := by
        rw [hg]
        linarith only [hJ, div_nonneg hα.le (pow_nonneg (norm_nonneg x) 6)]
      change A.indicator ((fun t : ℝ => max t 0) ∘ g) x ≤ N
      by_cases hMem : x ∈ A
      · rw [indicator_of_mem hMem]
        exact max_le hgLe hN
      · rw [indicator_of_notMem hMem]
        exact hN
    have hBall (x : Spatial) (hx : 2 * S ≤ ‖x‖) :
        IntegrableOn u (ball x (‖x‖ / 2)) ∧
          (volume : Measure Spatial).real (ball x (‖x‖ / 2)) * u x ≤
            ∫ y in ball x (‖x‖ / 2), u y :=
      bufferedExteriorTrial_component_ball_submean realize hE D anchor P Z C α R hα hR hP hZ
        hTrace (by linarith only [hS, hx]) hRealize hEnergy
        (closedBall_halfNorm_subset_exterior hRS hx)
    have hSupport (r : Ici S) (e : UnitSpatialSphere) (he : 0 < u (r.val • e.val)) :
        J r.val e < 0 ∧ JoinedIn U anchor (realizeDir (r, e)) := by
      obtain ⟨hMem, hPos⟩ :=
        (capComponentPositivePart_pos_iff O realize U anchor g (r.val • e.val)).mp he
      refine ⟨?_, hMem.2⟩
      rw [hg] at hPos
      have hBuf := div_nonneg hα.le (pow_nonneg (norm_nonneg (r.val • e.val)) 6)
      change bufferedExteriorTrial P Z C 0 (r.val • e.val) < 0
      linarith only [hPos, hBuf]
    have hWitness (r : ℝ) (hrS : S ≤ r) : ∃ x, ‖x‖ = r ∧ α / r ^ 6 ≤ u x := by
      obtain ⟨e, he, hPath⟩ := hShell r hrS
      have hr := hS.trans_le hrS
      have hx := hNorm r hr.le e
      have hMem : r • e.val ∈ A := ⟨hRay (⟨r, hrS⟩, e), hPath⟩
      refine ⟨r • e.val, hx, ?_⟩
      change α / r ^ 6 ≤ A.indicator ((fun t : ℝ => max t 0) ∘ g) (r • e.val)
      rw [indicator_of_mem hMem]
      refine le_trans ?_ (le_max_left _ _)
      change α / r ^ 6 ≤ g (r • e.val)
      rw [hg, hx]
      linarith only [he, mul_div_assoc (2 : ℝ) α (r ^ (6 : ℕ))]
    exact exists_exteriorCapCylinder_of_shellWitness_and_leadingProfile E D anchor
      volume u hu hS hα realizeDir hRealizeDir hBound (fun x hx => (hBall x hx).1)
      (fun x hx => (hBall x hx).2) hF hNull J C₁ k hk hApprox hEnergyDir hSupport hWitness

end Isomerization
