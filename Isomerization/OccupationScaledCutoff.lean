import Isomerization.ScaledProductBallCutoff
import Isomerization.ClusterOccupationGeometry

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem scaledProductBallCutoff_nonzero_mem_assignment
    (c : Bool → Spatial) (σ : Fin n → Bool) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false) {R ρ : ℝ} (hR : 0 < R) (hρ : R / 8 ≤ ρ)
    (x : Positions n) (hx : scaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R x ≠ 0) :
    x ∈ clusterAssignmentCell ρ c σ := by
  intro i
  have hc : (if i ∈ S then c false else c true) = c (σ i) := by
    cases h : σ i <;> simp [hS, Function.comp_def, h]
  rw [← hc]
  exact (scaledProductBallCutoff_nonzero _ x hR hx i).trans_le hρ

/-- At radius at least one, both derivative terms of the concrete occupation
cutoff satisfy uniform inverse-radius bounds. -/
theorem exists_scaledProductBallCutoff_derivative_inv_radius (n : ℕ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ (c : Positions n) {R : ℝ}, 1 ≤ R →
      (∀ x i j, ‖cutoffSlope (scaledProductBallCutoff c R) i j x‖ ≤ K / R) ∧
      (∀ x i j, ‖cutoffCurvature (scaledProductBallCutoff c R) i j x‖ ≤ L / R) := by
  obtain ⟨K, L, hK, hL, hBounds⟩ := scaledProductBallCutoff_derivative_bounds n
  refine ⟨K, L, hK, hL, fun c R hR => ?_⟩
  have hPos : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hSlope, hCurvature⟩ := hBounds c hPos
  have hSq : R ≤ R ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hR hPos.le]
  exact ⟨hSlope, fun x i j => (hCurvature x i j).trans (div_le_div_of_nonneg_left hL hPos hSq)⟩

end Isomerization
