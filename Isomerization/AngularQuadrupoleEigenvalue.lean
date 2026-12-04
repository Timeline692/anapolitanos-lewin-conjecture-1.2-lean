import Isomerization.AngularAnalyticComparison
import Isomerization.QuadrupoleTraceConnectivity

open scoped Matrix Matrix.Norms.Elementwise BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Axes" => (Fin 3 ⊕ Fin 4) × Bool

private def quadrupoleAverageFactor (t : ℝ) : ℝ :=
  (1 + 2 * Real.cos t + 2 * Real.cos (2 * t)) / 5

private theorem quadrupoleAverageFactor_eq (t : ℝ) :
    Real.cos t ^ 2 + (2 / 3) * Real.cos t * (1 - Real.cos t) +
      (2 / 15) * (1 - Real.cos t) ^ 2 - Real.sin t ^ 2 / 3 = quadrupoleAverageFactor t := by
  unfold quadrupoleAverageFactor
  rw [Real.cos_two_mul]
  nlinarith only [Real.sin_sq_add_cos_sq t]

private theorem deriv_deriv_quadrupoleAverageFactor_mul (a : ℝ) :
    deriv (deriv (fun t => quadrupoleAverageFactor t * a)) 0 = -2 * a := by
  have hLinear (t : ℝ) : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa only [id, mul_one] using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h₁ : deriv (fun t => quadrupoleAverageFactor t * a) = fun t =>
      ((-2 * Real.sin t - 4 * Real.sin (2 * t)) / 5) * a := by
    funext t
    have hCos₂ := (Real.hasDerivAt_cos (2 * t)).comp t (hLinear t)
    have hCos := ((Real.hasDerivAt_cos t).const_mul 2).const_add 1
    convert (((hCos.add (hCos₂.const_mul 2)).div_const 5).mul_const a).deriv using 1
    ring
  rw [h₁]
  have hSin₂ := (Real.hasDerivAt_sin (2 * (0 : ℝ))).comp 0 (hLinear 0)
  have hSin := (Real.hasDerivAt_sin (0 : ℝ)).const_mul (-2)
  convert (((hSin.sub (hSin₂.const_mul 4)).div_const 5).mul_const a).deriv using 1
  norm_num

private theorem jointQuadrupoleAngular_average_target
    {ι : Type*} [Fintype ι] (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M)
    (hB : ∀ i, (B i)ᵀ = B i) (hTrace : ∀ i, (B i).trace = 0)
    (U V : SpatialSO3) (t : ℝ) :
    (∑ k : Axes, quadrupoleAverageWeight k *
      jointQuadrupoleAngular F A B (U, quadrupoleAverageRotation k t * V)) =
        quadrupoleAverageFactor t * jointQuadrupoleAngular F A B (U, V) := by
  unfold jointQuadrupoleAngular
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let L := F (U.val * A i * U.valᵀ)
  let Q := V.val * B i * V.valᵀ
  have h := congrArg L (quadrupoleAverageRotation_conj Q
    (transpose_orbit (B i) (hB i) V) ((trace_orbit_tensor (B i) V).trans (hTrace i)) t)
  rw [quadrupoleAverageFactor_eq] at h
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ k : Axes, quadrupoleAverageWeight k *
    L (((quadrupoleAverageRotation k t).val * V.val) * B i *
      ((quadrupoleAverageRotation k t).val * V.val)ᵀ)) = quadrupoleAverageFactor t * L Q
  simpa only [Q, Matrix.transpose_mul, mul_assoc] using h

private theorem analyticAt_jointQuadrupoleAngular_target
    {ι : Type*} [Fintype ι] (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M)
    (U V : SpatialSO3) (k : Axes) (t : ℝ) :
    AnalyticAt ℝ (fun s => jointQuadrupoleAngular F A B (U, quadrupoleAverageRotation k s * V)) t := by
  unfold jointQuadrupoleAngular
  apply Finset.analyticAt_fun_sum
  intro i _
  let R (s : ℝ) : M := (quadrupoleAverageRotation k s).val
  let Q := V.val * B i * V.valᵀ
  let L := F (U.val * A i * U.valᵀ)
  have hEntries (a b : Fin 3) : AnalyticAt ℝ (fun s => R s a b) t :=
    analyticAt_quadrupoleAverageRotation_entry k a b t
  have hMatrix : AnalyticAt ℝ (fun s => R s * Q * (R s)ᵀ) t := by
    apply AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
    exact analyticAt_mul_entries (B := fun s => (R s)ᵀ)
      (fun p q => analyticAt_mul_entries (B := fun _ => Q) hEntries (fun _ _ => analyticAt_const) p q)
      (fun p q => hEntries q p) a b
  change AnalyticAt ℝ (fun s => L ((R s * V.val) * B i * (R s * V.val)ᵀ)) t
  simpa only [Matrix.transpose_mul, mul_assoc, Q, Function.comp_apply] using
    (L.analyticAt (x := R t * Q * (R t)ᵀ)).comp (f := fun s => R s * Q * (R s)ᵀ) hMatrix

/-- The weighted sum of the actual target-rotation second derivatives is
minus twice the joint quadrupole coefficient. This is the eigenvalue
identity for one frame with isotropically averaged unit rotation axes. -/
theorem jointQuadrupoleAngular_target_weighted_second
    {ι : Type*} [Fintype ι] (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M)
    (hB : ∀ i, (B i)ᵀ = B i) (hTrace : ∀ i, (B i).trace = 0)
    (U V : SpatialSO3) :
    (∑ k : Axes, quadrupoleAverageWeight k *
      deriv (deriv (fun t =>
        jointQuadrupoleAngular F A B (U, quadrupoleAverageRotation k t * V))) 0) =
          -2 * jointQuadrupoleAngular F A B (U, V) := by
  let f (k : Axes) (t : ℝ) :=
    jointQuadrupoleAngular F A B (U, quadrupoleAverageRotation k t * V)
  let w := quadrupoleAverageWeight
  have hAnalytic (k : Axes) (t : ℝ) : AnalyticAt ℝ (f k) t :=
    analyticAt_jointQuadrupoleAngular_target F A B U V k t
  have hFirst : deriv (fun t => ∑ k, w k * f k t) =
      fun t => ∑ k, w k * deriv (f k) t := by
    funext t
    rw [deriv_fun_sum]
    · simp only [deriv_const_mul_field]
    · intro k _
      exact ((hAnalytic k t).differentiableAt).const_mul (w k)
  have hSecond : deriv (deriv (fun t => ∑ k, w k * f k t)) 0 =
      ∑ k, w k * deriv (deriv (f k)) 0 := by
    rw [hFirst, deriv_fun_sum]
    · simp only [deriv_const_mul_field]
    · intro k _
      exact ((hAnalytic k 0).deriv.differentiableAt).const_mul (w k)
  change (∑ k, w k * deriv (deriv (f k)) 0) = _
  rw [← hSecond, show (fun t => ∑ k, w k * f k t) = fun t =>
      quadrupoleAverageFactor t * jointQuadrupoleAngular F A B (U, V) from
    funext (jointQuadrupoleAngular_average_target F A B hB hTrace U V)]
  exact deriv_deriv_quadrupoleAverageFactor_mul _

/-- The orientation eigenvalue identity for the source frame is the same
weighted identity applied to the flipped bilinear map. -/
theorem jointQuadrupoleAngular_source_weighted_second
    {ι : Type*} [Fintype ι] (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M)
    (hA : ∀ i, (A i)ᵀ = A i) (hTrace : ∀ i, (A i).trace = 0)
    (U V : SpatialSO3) :
    (∑ k : Axes, quadrupoleAverageWeight k *
      deriv (deriv (fun t =>
        jointQuadrupoleAngular F A B (quadrupoleAverageRotation k t * U, V))) 0) =
          -2 * jointQuadrupoleAngular F A B (U, V) := by
  simpa only [jointQuadrupoleAngular, ContinuousLinearMap.flip_apply] using
    jointQuadrupoleAngular_target_weighted_second F.flip B A hA hTrace V U

end Isomerization.SpatialSO3
