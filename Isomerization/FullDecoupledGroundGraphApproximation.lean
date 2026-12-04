import Isomerization.FullDecoupledForm

open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 2000000 in
/-- Relative to a true null state, the shifted graph coercivity bounds the
approximation error by its physical distance and its decoupled form excess. -/
theorem norm_fullDecoupledGraph_sub_ground_sq_le
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (E : ℝ) (u v : fullProductFormDomain S)
    (hGround : ∀ w, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w u = 0) :
    ‖v - u‖ ^ 2 ≤ 2 * ((fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v v).re +
      max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0 *
        ‖fullProductAmbientEmbedding S v - fullProductAmbientEmbedding S u‖ ^ 2) := by
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let β := E + (fullDecoupledFormShift m₁ m₂ n + 1)
  have hLeft (w : fullProductFormDomain S) : B u w = 0 := by
    have h := fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E w u
    rw [hGround w, star_zero] at h
    exact h.symm
  have hB : B (v - u) (v - u) = B v v := by
    simp only [map_sub, ContinuousLinearMap.sub_apply, hLeft, show B v u = 0 from hGround v, sub_zero]
  have h := fullDecoupledAtEnergyPair_coercive m₁ Y₁ m₂ Y₂ S (v - u)
  rw [fullDecoupledAtEnergyPair_shift_diag m₁ Y₁ m₂ Y₂ S E] at h
  change (1 / 2 : ℝ) * ‖v - u‖ ^ 2 ≤ (B (v - u) (v - u)).re + β * fullProductFormMass S (v - u) at h
  rw [hB, fullProductFormMass_eq_norm_sq_ambientEmbedding, map_sub] at h
  have hβ := mul_le_mul_of_nonneg_right (le_max_left β 0)
    (sq_nonneg ‖fullProductAmbientEmbedding S v - fullProductAmbientEmbedding S u‖)
  change ‖v - u‖ ^ 2 ≤ 2 * ((B v v).re + max β 0 * _)
  linarith only [h, hβ]

end Isomerization
