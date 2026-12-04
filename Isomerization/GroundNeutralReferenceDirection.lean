import Isomerization.GroundNeutralExteriorPermanent
import Isomerization.ExteriorSuperharmonicDescent
import Isomerization.QuadrupoleExactDegreeTwo

open Filter Metric Set
open scoped BigOperators Matrix

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem exists_unit_nonpos_of_harmonic_at_zero {f : Spatial → ℝ}
    (hf : ContDiff ℝ 2 f) (hf₀ : f 0 = 0)
    (hTrace : ∀ x, (spatialHessianMatrix f x).trace = 0) :
    ∃ e : {e : Spatial // ‖e‖ = 1}, f e.val ≤ 0 := by
  by_contra! hPos
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hSphere : (sphere (0 : Spatial) 1).Nonempty :=
    ⟨b 0, mem_sphere_zero_iff_norm.mpr (b.orthonormal.norm_eq_one 0)⟩
  obtain ⟨p, hp, hMin⟩ := (isCompact_sphere (0 : Spatial) 1).exists_isMinOn hSphere hf.continuous.continuousOn
  have hpPos : 0 < f p := hPos ⟨p, mem_sphere_zero_iff_norm.mp hp⟩
  let q := spatialQuadratic 1 1 1 0 0 0
  have hq (x : Spatial) : q x = ‖x‖ ^ (2 : ℕ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [q, spatialQuadratic, Real.norm_eq_abs]
  let g (x : Spatial) := f x + (-(f p / 2)) * q x
  have hg : ContDiff ℝ 2 g := hf.add (contDiff_const.mul (contDiff_spatialQuadratic 1 1 1 0 0 0))
  have hg₀ : g 0 = 0 := by simp [g, hf₀, hq]
  have hClosed : (closedBall (0 : Spatial) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨x, hx, hgMin⟩ := (isCompact_closedBall (0 : Spatial) 1).exists_isMinOn hClosed hg.continuous.continuousOn
  have hgx : g x ≤ 0 := (hgMin (mem_closedBall_self zero_le_one)).trans_eq hg₀
  have hxSmall : x ∈ ball (0 : Spatial) 1 := by
    have hxLe : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hxNe : ‖x‖ ≠ 1 := by
      intro h
      have hb : f p ≤ f x := hMin (mem_sphere_zero_iff_norm.mpr h)
      simp only [g, hq, h, one_pow, mul_one] at hgx
      linarith only [hpPos, hb, hgx]
    simpa only [mem_ball, dist_zero_right] using lt_of_le_of_ne hxLe hxNe
  have hxLocal : IsLocalMin g x := by
    filter_upwards [isOpen_ball.mem_nhds hxSmall] with y hy
    exact hgMin (ball_subset_closedBall hy)
  have hxTrace := trace_spatialHessian_nonneg_of_isLocalMin hg.contDiffAt hxLocal
  have hqSmooth : ContDiffAt ℝ 2 q x := (contDiff_spatialQuadratic 1 1 1 0 0 0).contDiffAt
  dsimp only [g] at hxTrace
  rw [trace_spatialHessianMatrix_add hf.contDiffAt (contDiffAt_const.mul hqSmooth),
    trace_spatialHessianMatrix_const_mul hqSmooth, hTrace, zero_add] at hxTrace
  rw [show (spatialHessianMatrix q x).trace = 6 by
    norm_num [q, trace_spatialHessianMatrix_spatialQuadratic]] at hxTrace
  linarith only [hpPos, hxTrace]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6500000 in
/-- For every positive radius the complete permanent part of a fixed
ground-product trial is nonpositive in some unit direction. The direction is
chosen for the sum of the four actual coefficients. -/
theorem exists_nonpos_bodyFrameGroundExteriorPermanent
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : PiLp 2 (fun _ : ι => ℂ)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (r : ℝ) (hr : 0 < r) :
    ∃ e : {e : Spatial // ‖e‖ = 1},
      bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S A B u v z (r • e.val) ≤ 0 := by
  let P (j : Fin 4) := bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v
    (fun k => z k) (fun k => z k) j.succ.succ
  let a (j : Fin 4) := r ^ (-((j.succ.succ.val : ℤ) + 1))
  let F (x : Spatial) := ∑ j, a j * P j x
  have hSmooth (j : Fin 4) : ContDiff ℝ 2 (fun x => a j * P j x) :=
    contDiff_const.mul (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v
      (fun k => z k) (fun k => z k) j.succ.succ)
  have hP₀ (j : Fin 4) : P j 0 = 0 := by
    have h := bodyFrameGroundCoulombDirection_smul m ν Z₁ Z₂ S A B u v
      (fun k => z k) (fun k => z k) j.succ.succ 0 0
    have hPos : j.succ.succ.val ≠ 0 := by simp [Fin.val_succ]
    simpa only [P, zero_smul, zero_pow hPos, zero_mul] using h
  have hF₀ : F 0 = 0 := by simp [F, hP₀]
  have hTrace (x : Spatial) (s : Finset (Fin 4)) :
      (spatialHessianMatrix (fun y => ∑ j ∈ s, a j * P j y) x).trace = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [spatialHessianMatrix, Matrix.trace]
    | insert j s hj hi =>
      simp only [Finset.sum_insert hj]
      rw [trace_spatialHessianMatrix_add (hSmooth j).contDiffAt
          (ContDiffAt.sum fun i _ => (hSmooth i).contDiffAt),
        trace_spatialHessianMatrix_const_mul
          (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v
            (fun k => z k) (fun k => z k) j.succ.succ).contDiffAt,
        show (spatialHessianMatrix (P j) x).trace = 0 from
          trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v
            (fun k => z k) (fun k => z k) hn₁ hn₂ h₁ h₂ hu hv j.succ.succ x,
        mul_zero, hi, add_zero]
  obtain ⟨e, he⟩ := exists_unit_nonpos_of_harmonic_at_zero
    (show ContDiff ℝ 2 F from ContDiff.sum fun j _ => hSmooth j) hF₀ (fun x => hTrace x Finset.univ)
  refine ⟨e, ?_⟩
  have hE : bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S A B u v z (r • e.val) = F e.val := by
    unfold bodyFrameGroundExteriorPermanent F
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bodyFrameGroundExteriorCoulombMultipole_smul m ν Z₁ Z₂ S A B u v
      (fun k => z k) (fun k => z k) j.succ.succ e.val hr]
    simp [a, P, bodyFrameGroundExteriorCoulombMultipole, exteriorHomogeneousPotential, e.property]
  exact hE.trans_le he

end Isomerization
