import Isomerization.QuadrupoleAngularZeroExit
import Isomerization.CoulombQuadrupoleAngular
import Isomerization.CoulombQuadrupoleFrames

open Set
open scoped Matrix BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

/-- The short joint quadrupole arc lifts at a fixed sufficiently large
radius to the strict energy sublevel. The fifth-order coefficient becomes
strictly negative at the exit, while the sixth-order margin protects the
entire path. -/
theorem exists_joinedIn_lift_of_jointQuadrupoleAngular_zero
    {κ X : Type*} [Fintype κ] [TopologicalSpace X] {L : ℝ}
    (F : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ)
    (A B : κ → Matrix (Fin 3) (Fin 3) ℝ)
    (hA : ∀ l, (A l)ᵀ = A l) (hTraceA : ∀ l, (A l).trace = 0)
    (hB : ∀ l, (B l)ᵀ = B l) (hTraceB : ∀ l, (B l).trace = 0)
    (realize : Ici L × (SpatialSO3 × SpatialSO3) → X) (hRealize : Continuous realize)
    (E : X → ℝ) (D C : ℝ) (margin : SpatialSO3 × SpatialSO3 → ℝ)
    (hMargin : Continuous margin) (x : SpatialSO3 × SpatialSO3)
    (hMargin₀ : margin x < 0) (hH₀ : jointQuadrupoleAngular F A B x = 0)
    (hNonzero : ∃ y, jointQuadrupoleAngular F A B y ≠ 0)
    (hBound : ∀ r : Ici L, 1 ≤ r.val → ∀ u,
      r.val ^ 6 * (E (realize (r, u)) - D) ≤
        r.val * jointQuadrupoleAngular F A B u + margin u + C / r.val) :
    ∃ y R, jointQuadrupoleAngular F A B y < 0 ∧ max L 1 ≤ R ∧
      ∀ r : Ici L, R ≤ r.val → JoinedIn {z | E z < D} (realize (r, x)) (realize (r, y)) := by
  obtain ⟨y, p, hLead, hExit, hBuffer⟩ := exists_negativeArc_of_jointQuadrupoleAngular_zero
    F A B hA hTraceA hB hTraceB x margin hMargin hMargin₀ hH₀ hNonzero
  obtain ⟨R, hR, hJoined⟩ := exists_joinedIn_lift_of_bufferedLeadingZeroExit
    realize hRealize E D C 6 1 hMargin p hLead hBuffer
    (fun r hr u => by simpa only [pow_one] using hBound r hr u)
  exact ⟨y, R, hExit, hR, hJoined⟩

/-- Specialize the buffered exit to the exact finite-charge inverse-fifth
coefficient and use genuine strict attraction to witness nontriviality. -/
theorem exists_joinedIn_lift_of_chargeQuarticOrientation_zero
    {ι κ X : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace X] {L : ℝ}
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (axis₀ : UnitSpatialSphere) (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0)
    (hSource : chargeQuadrupoleTensor q x ≠ 0) (hTarget : chargeQuadrupoleTensor r y ≠ 0)
    (realize : Ici L × (SpatialSO3 × SpatialSO3) → X) (hRealize : Continuous realize)
    (E : X → ℝ) (D C : ℝ) (margin : SpatialSO3 × SpatialSO3 → ℝ)
    (hMargin : Continuous margin) (U : SpatialSO3 × SpatialSO3)
    (hMargin₀ : margin U < 0) (hH₀ : chargeQuarticOrientation q r x y axis₀.val U = 0)
    (hBound : ∀ s : Ici L, 1 ≤ s.val → ∀ V,
      s.val ^ 6 * (E (realize (s, V)) - D) ≤
        s.val * chargeQuarticOrientation q r x y axis₀.val V + margin V + C / s.val) :
    ∃ V R, chargeQuarticOrientation q r x y axis₀.val V < 0 ∧ max L 1 ≤ R ∧
      ∀ s : Ici L, R ≤ s.val → JoinedIn {z | E z < D} (realize (s, U)) (realize (s, V)) := by
  let H := chargeQuarticOrientation q r x y axis₀.val
  have hNorm : ‖axis₀.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  have hAttractive : IsPathConnected {W : SpatialSO3 × SpatialSO3 | H W < 0} :=
    isPathConnected_chargeCrossSum_quadrupoleQuadrupole q r x y axis₀ hq hr hx hy hSource hTarget
  obtain ⟨W, hW, _⟩ := hAttractive
  have hW' : H W < 0 := hW
  obtain ⟨V, p, hLead, hExit, hBuffer⟩ := exists_negativeArc_of_chargeQuarticOrientation_zero
    q r x y axis₀.val hNorm hq hr hx hy U margin hMargin hMargin₀ hH₀ ⟨W, hW'.ne⟩
  obtain ⟨R, hR, hJoined⟩ := exists_joinedIn_lift_of_bufferedLeadingZeroExit
    realize hRealize E D C 6 1 hMargin p hLead hBuffer
    (fun s hs V => by simpa only [pow_one] using hBound s hs V)
  exact ⟨V, R, hExit, hR, hJoined⟩

end Isomerization.SpatialSO3
