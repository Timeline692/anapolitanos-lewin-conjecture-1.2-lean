import Isomerization.GroundCapDipoleSeparation
import Isomerization.CapCubicMomentFaithfulness

open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

set_option maxHeartbeats 5500000 in
/-- Exact changes of physical ground family act on each Cartesian STF
cubic component by congruence. Axial congruence and null-cone faithfulness
determine all components. -/
theorem bodyFrameSTFCubicGroundMatrix_basisCombination
    {k : ℕ} {a b : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hV : ∀ j, v j = ∑ i, V i j • u i)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (v j))
    (i j l : Fin 3) :
    bodyFrameSTFCubicGroundMatrix m ν side Z U v i j l =
      Vᴴ * bodyFrameSTFCubicGroundMatrix m ν side Z U u i j l * V := by
  let C (i j l : Fin 3) := bodyFrameSTFCubicGroundMatrix m ν side Z U v i j l -
    Vᴴ * bodyFrameSTFCubicGroundMatrix m ν side Z U u i j l * V
  have hSwap₁ (i j l : Fin 3) : C i j l = C j i l := by
    dsimp only [C]
    rw [bodyFrameSTFCubicGroundMatrix_swapFirst m ν side Z U v i j l,
      bodyFrameSTFCubicGroundMatrix_swapFirst m ν side Z U u i j l]
  have hSwap₂ (i j l : Fin 3) : C i j l = C i l j := by
    dsimp only [C]
    rw [bodyFrameSTFCubicGroundMatrix_swapLast m ν side Z U v i j l,
      bodyFrameSTFCubicGroundMatrix_swapLast m ν side Z U u i j l]
  have hTrace (i : Fin 3) : (∑ j, C i j j) = 0 := by
    simp only [C, Finset.sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum,
      bodyFrameSTFCubicGroundMatrix_trace m ν side Z U hk hNe u hu,
      bodyFrameSTFCubicGroundMatrix_trace m ν side Z U hk hNe v hv, Matrix.mul_zero,
      Matrix.zero_mul, sub_self]
  have hZero (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      (∑ i, ∑ j, ∑ l, (e i * e j * e l) • C i j l) = 0 := by
    have h := bodyFrameComplexAxialGroundMatrix_basisCombination m ν side Z U u v V hV hk hNe hu e 3
    rw [bodyFrameComplexAxialGroundMatrix_three_eq_stfCubic_on_cone m ν side Z U hk hNe v hv e he,
      bodyFrameComplexAxialGroundMatrix_three_eq_stfCubic_on_cone m ν side Z U hk hNe u hu e he] at h
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul] at h
    simpa only [C, smul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr h
  apply Matrix.ext
  intro p q
  apply sub_eq_zero.mp
  change C i j l p q = 0
  refine cubicMoment_coeff_eq_zero_of_complexNullCone (fun r s t => C r s t p q)
    (fun r s t => congrArg (fun M => M p q) (hSwap₁ r s t))
    (fun r s t => congrArg (fun M => M p q) (hSwap₂ r s t)) ?_ ?_ i j l
  · intro r
    simpa only [Matrix.sum_apply, Matrix.zero_apply] using congrArg (fun M => M p q) (hTrace r)
  · intro e he
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] using
      congrArg (fun M => M p q) (hZero e he)

end Isomerization
