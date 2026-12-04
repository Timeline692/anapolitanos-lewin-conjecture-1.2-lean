import Isomerization.AngularPolynomialZeroMeasure
import Isomerization.BufferedExteriorCap
import Isomerization.ExteriorQuadraticDispersionField

open Set MeasureTheory
open scoped Matrix

noncomputable section
namespace Isomerization

/-- A lower bound on the unit-sphere quadratic source is a uniform
lower bound on the radius-normalized exterior field. -/
theorem scaled_exteriorQuadraticDispersionField_lower_of_unit_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (Q : Spatial → H)
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → Q (t • x) = t ^ (2 : ℕ) • Q x)
    {b : ℝ} (hB : ∀ e : UnitSpatialSphere, b ≤ ‖Q e.val‖ ^ (2 : ℕ))
    {x : Spatial} (hx : x ≠ 0) :
    b ≤ ‖x‖ ^ (6 : ℕ) * ‖exteriorQuadraticDispersionField Q x‖ ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e : UnitSpatialSphere := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr, inv_mul_cancel₀ hr.ne']⟩
  rw [exteriorQuadraticDispersionField_scaled_norm_sq Q hHom hx]
  have he : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  change b ≤ ‖exteriorQuadraticDispersionField Q e.val‖ ^ 2
  simpa only [exteriorQuadraticDispersionField, he, one_zpow, one_smul] using hB e

/-- A harmonic permanent field and a harmonic quadratic dispersion source
give the buffered exterior cap. On the lower-order branch the nullity
required for shell selection follows from a nonzero homogeneous polynomial. -/
theorem exists_capCylinder_of_harmonicBufferedExteriorTrial
    {X H : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (realize : Spatial → X) {E : X → ℝ} (hE : Continuous E) (D : ℝ) (anchor : X)
    (P : Spatial → ℝ) (Q : Spatial → H) (C α b R₀ : ℝ)
    (hα : 0 < α) (hMargin : 30 * α < 18 * b)
    (hP : ContDiffOn ℝ 2 P {x | x ≠ 0})
    (hPTrace : ∀ x, x ≠ 0 → (spatialHessianMatrix P x).trace = 0)
    (hQ : ContDiffOn ℝ 2 Q {x | x ≠ 0})
    (hHom : ∀ (x : Spatial) (t : ℝ), 0 < t → Q (t • x) = t ^ (2 : ℕ) • Q x)
    (hH : ∀ x, x ≠ 0 → ∑ i, fderiv ℝ (fderiv ℝ Q) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    (hB : ∀ e : UnitSpatialSphere, b ≤ ‖Q e.val‖ ^ (2 : ℕ))
    (hRealize : ContinuousOn realize {y | R₀ < ‖y‖})
    (hEnergy : ∀ y, R₀ < ‖y‖ →
      E (realize y) - D ≤ bufferedExteriorTrial P (exteriorQuadraticDispersionField Q) C 0 y)
    {F : UnitSpatialSphere → ℝ} (hF : Continuous F) (C₁ : ℝ) (k : ℕ) (hk : k ≤ 6)
    (hKind : k = 6 ∨ ∃ (p : MvPolynomial (Fin 3) ℝ) (n : ℕ), p ≠ 0 ∧ p.IsHomogeneous n ∧
      ∀ e : UnitSpatialSphere, F e = p.eval (fun i => e.val i))
    (hApprox : ∀ r, R₀ + 1 ≤ r → ∀ e : UnitSpatialSphere,
      |r ^ k * bufferedExteriorTrial P (exteriorQuadraticDispersionField Q) C 0 (r • e.val) - F e|
        ≤ C₁ / r)
    (hShell : ∀ r, R₀ + 1 ≤ r → ∃ e : UnitSpatialSphere,
      bufferedExteriorTrial P (exteriorQuadraticDispersionField Q) C 0 (r • e.val) ≤
        -(2 * α / r ^ 6) ∧ JoinedIn {q | E q < D} anchor (realize (r • e.val))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, max (R₀ + 1) 1 ≤ T ∧ ∃ V : Set UnitSpatialSphere,
      IsOpen V ∧ IsPathConnected V ∧ ∀ r > T, ∀ e ∈ V,
        bufferedExteriorTrial P (exteriorQuadraticDispersionField Q) C 0 (r • e.val) ≤
          -(δ / r ^ 6) ∧ JoinedIn {q | E q < D} anchor (realize (r • e.val)) := by
  let R := bufferedExteriorTrialTraceRadius C α b (max R₀ 1)
  have hStart : max R₀ 1 ≤ R :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans hStart
  have hR : 0 ≤ R := zero_le_one.trans ((le_max_right _ _).trans hStart)
  let Z := exteriorQuadraticDispersionField Q
  have hZ := contDiffOn_exteriorQuadraticDispersionField Q hQ
  have hScaled (x : Spatial) (hx : max R₀ 1 ≤ ‖x‖) : b ≤ ‖x‖ ^ (6 : ℕ) * ‖Z x‖ ^ 2 := by
    have hr : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_right R₀ 1).trans hx)
    exact scaled_exteriorQuadraticDispersionField_lower_of_unit_bound Q hHom hB (norm_pos_iff.mp hr)
  have hTrace (x : Spatial) (hx : R < ‖x‖) :
      (spatialHessianMatrix (bufferedExteriorTrial P Z C α) x).trace ≤ 0 :=
    (bufferedExteriorTrial_negative_trace_of_radius_le P Z C α b (max R₀ 1) hMargin hZ
      (fun _ hx₀ => hP.contDiffAt (isOpen_ne.mem_nhds hx₀)) hPTrace
      (fun x hx₀ => exteriorQuadraticDispersionField_harmonic Q hQ hHom hx₀ (hH x hx₀))
      (fun _ hx₀ => exteriorQuadraticDispersionField_euler Q hQ hHom hx₀) hScaled hx.le).le
  have hProfile : k = 6 ∨ (volume : Measure Spatial).toSphere {e | F e = 0} = 0 := by
    rcases hKind with hSix | ⟨p, n, hp, hn, hEval⟩
    · exact Or.inl hSix
    · exact Or.inr (by simpa only [hEval] using toSphere_mvPolynomial_zeroSet volume p hp hn)
  have hApproxRadius : R₀ + 1 ≤ R + 1 := add_le_add_right hR₀R 1
  obtain ⟨δ, hδ, T, hT, V, hV, hConn, hCylinder⟩ :=
    exists_capCylinder_of_bufferedExteriorTrial realize hE D anchor P Z C α R hα hR hP hZ hTrace
      (hRealize.mono (fun _ hx => hR₀R.trans_lt hx)) (fun y hy => hEnergy y (hR₀R.trans_lt hy))
      hF C₁ k hk hProfile (fun r hr => hApprox r (hApproxRadius.trans hr))
      (fun r hr => hShell r (hApproxRadius.trans hr))
  exact ⟨δ, hδ, T, (max_le_max_right _ hApproxRadius).trans hT, V, hV, hConn, hCylinder⟩

end Isomerization
