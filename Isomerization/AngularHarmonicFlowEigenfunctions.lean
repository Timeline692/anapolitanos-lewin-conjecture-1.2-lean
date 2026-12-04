import Isomerization.AngularHarmonicEigenvalue
import Isomerization.AngularFlowEigenfunctions
import Isomerization.SpatialSO3AttractiveFrames

open scoped BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

local notation "Axes" => (Fin 3 ⊕ Fin 4) × Bool
local notation "Frames" => SpatialSO3 × SpatialSO3
local notation "Pair" => Spatial × Spatial

private theorem contDiff_rotate_spatial (k : Axes) :
    ContDiff ℝ 2 (fun z : ℝ × Spatial => toIsometry (quadrupoleAverageRotation k z.1) z.2) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hCoord (j : Fin 3) : ContDiff ℝ 2 (fun z : ℝ × Spatial => z.2 j) :=
    contDiff_pi.mp (e.contDiff.comp contDiff_snd) j
  have hRot (i j : Fin 3) : ContDiff ℝ 2 (fun t : ℝ => (quadrupoleAverageRotation k t).val i j) := by
    rw [← contDiffOn_univ]
    exact AnalyticOnNhd.contDiffOn
      (fun t _ => analyticAt_quadrupoleAverageRotation_entry k i j t) uniqueDiffOn_univ
  have hMul (i j : Fin 3) : ContDiff ℝ 2
      (fun z : ℝ × Spatial => (quadrupoleAverageRotation k z.1).val i j * z.2 j) :=
    ((hRot i j).comp contDiff_fst).mul (hCoord j)
  have h : ContDiff ℝ 2 (fun z : ℝ × Spatial =>
      (quadrupoleAverageRotation k z.1).val.mulVec (WithLp.ofLp z.2)) := by
    apply contDiff_pi.mpr
    intro i
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      ((hMul i 0).add (hMul i 1)).add (hMul i 2)
  exact e.symm.contDiff.comp h

private def movedPair (k : QuadrupoleAngularDirection) (z : ℝ × Pair) : Pair :=
  if k.1 then (z.2.1, toIsometry (quadrupoleAverageRotation k.2 z.1) z.2.2)
  else (toIsometry (quadrupoleAverageRotation k.2 z.1) z.2.1, z.2.2)

set_option maxHeartbeats 1200000 in
private theorem contDiff_movedPair (k : QuadrupoleAngularDirection) : ContDiff ℝ 2 (movedPair k) := by
  have ht : ContDiff ℝ 2 (Prod.fst : ℝ × Pair → ℝ) := contDiff_fst
  have h₁ : ContDiff ℝ 2 (fun z : ℝ × Pair => z.2.1) := contDiff_fst.comp contDiff_snd
  have h₂ : ContDiff ℝ 2 (fun z : ℝ × Pair => z.2.2) := contDiff_snd.comp contDiff_snd
  rcases k with ⟨b, k⟩
  cases b
  · simpa only [movedPair, Bool.false_eq_true, if_false] using
      ((contDiff_rotate_spatial k).comp (ht.prodMk h₁)).prodMk h₂
  · simpa only [movedPair, if_true] using h₁.prodMk ((contDiff_rotate_spatial k).comp (ht.prodMk h₂))

private def timeDeriv (V : ℝ × Pair → ℝ) (z : ℝ × Pair) : ℝ := fderiv ℝ V z (1, 0)

private theorem toIsometry_mul_apply (U W : SpatialSO3) (x : Spatial) :
    toIsometry (U * W) x = toIsometry U (toIsometry W x) :=
  congrArg (fun A : Spatial ≃ₗᵢ[ℝ] Spatial => A x) (toIsometry_mul U W)

private theorem hasDerivAt_timeDeriv {V : ℝ × Pair → ℝ} {t : ℝ} {p : Pair}
    (hV : DifferentiableAt ℝ V (t, p)) : HasDerivAt (fun s => V (s, p)) (timeDeriv V (t, p)) t :=
  hV.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))

private theorem contDiff_timeDeriv {V : ℝ × Pair → ℝ} {q : WithTop ℕ∞}
    (hV : ContDiff ℝ (q + 1) V) : ContDiff ℝ q (timeDeriv V) :=
  (hV.fderiv_right le_rfl).clm_apply contDiff_const

set_option maxHeartbeats 1400000 in
/-- Evaluating a smooth separately harmonic bihomogeneous function on two
rotating directions gives a joint angular eigenfunction for the Haar test. -/
def biharmonicDirectional_flowEigenfunction {n m : ℕ} (F : Pair → ℝ) (hF : ContDiff ℝ 2 F)
    (hHom₁ : ∀ a b : Spatial, ∀ t : ℝ, 0 < t → F (t • a, b) = t ^ n * F (a, b))
    (hHom₂ : ∀ a b : Spatial, ∀ t : ℝ, 0 < t → F (a, t • b) = t ^ m * F (a, b))
    (hHarm₁ : ∀ a b : Spatial, (spatialHessianMatrix (fun v => F (v, b)) a).trace = 0)
    (hHarm₂ : ∀ a b : Spatial, (spatialHessianMatrix (fun v => F (a, v)) b).trace = 0)
    (x y : Spatial) (hx : x ≠ 0) (hy : y ≠ 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight
      ((n : ℝ) * ((n : ℝ) + 1) / 3 + (m : ℝ) * ((m : ℝ) + 1) / 3)
      (fun U : Frames => F (toIsometry U.1 x, toIsometry U.2 y)) := by
  let c (U : Frames) : Pair := (toIsometry U.1 x, toIsometry U.2 y)
  let f (U : Frames) : ℝ := F (c U)
  let V (k : QuadrupoleAngularDirection) := F ∘ movedPair k
  have hc₁ : Continuous (fun U : Frames => toIsometry U.1 x) := by
    change Continuous ((fun q : SpatialSO3 × Spatial => toIsometry q.1 q.2) ∘ (fun U : Frames => (U.1, x)))
    exact continuous_action.comp (continuous_fst.prodMk continuous_const)
  have hc₂ : Continuous (fun U : Frames => toIsometry U.2 y) := by
    change Continuous ((fun q : SpatialSO3 × Spatial => toIsometry q.1 q.2) ∘ (fun U : Frames => (U.2, y)))
    exact continuous_action.comp (continuous_snd.prodMk continuous_const)
  have hc : Continuous c := hc₁.prodMk hc₂
  have hV (k : QuadrupoleAngularDirection) : ContDiff ℝ 2 (V k) := hF.comp (contDiff_movedPair k)
  have hValue (k : QuadrupoleAngularDirection) (t : ℝ) (U : Frames) :
      V k (t, c U) = f (quadrupoleAngularFlow k t * U) := by
    rcases k with ⟨b, k⟩
    cases b <;> simp only [V, c, f, Function.comp_apply, movedPair, quadrupoleAngularFlow,
      Bool.false_eq_true, if_false, if_true, Prod.fst_mul, Prod.snd_mul, one_mul, toIsometry_mul_apply]
  have hV₁ (k : QuadrupoleAngularDirection) : ContDiff ℝ 1 (timeDeriv (V k)) := contDiff_timeDeriv (hV k)
  have hV₂ (k : QuadrupoleAngularDirection) : ContDiff ℝ 0 (timeDeriv (timeDeriv (V k))) :=
    contDiff_timeDeriv (hV₁ k)
  let d₁ (k : QuadrupoleAngularDirection) (U : Frames) := timeDeriv (V k) (0, c U)
  let d₂ (k : QuadrupoleAngularDirection) (U : Frames) := timeDeriv (timeDeriv (V k)) (0, c U)
  have hFirst (k : QuadrupoleAngularDirection) (U : Frames) (t : ℝ) :
      HasDerivAt (fun s => f (quadrupoleAngularFlow k s * U)) (timeDeriv (V k) (t, c U)) t := by
    simp_rw [← hValue]
    exact hasDerivAt_timeDeriv ((hV k).differentiable (by norm_num) _)
  have hFirstEq (k : QuadrupoleAngularDirection) (U : Frames) :
      deriv (fun t => f (quadrupoleAngularFlow k t * U)) = fun t => timeDeriv (V k) (t, c U) :=
    funext fun t => (hFirst k U t).deriv
  have hSecond (k : QuadrupoleAngularDirection) (U : Frames) :
      HasDerivAt (deriv (fun t => f (quadrupoleAngularFlow k t * U))) (d₂ k U) 0 := by
    rw [hFirstEq]
    exact hasDerivAt_timeDeriv ((hV₁ k).differentiable (by norm_num) _)
  refine ⟨d₁, d₂, hF.continuous.comp hc, fun k => (hV₁ k).continuous.comp (continuous_const.prodMk hc),
    fun k => (hV₂ k).continuous.comp (continuous_const.prodMk hc), fun k U => hFirst k U 0, ?_, ?_⟩
  · intro k U
    have hShift : (fun t => d₁ k (quadrupoleAngularFlow k t * U)) =
        deriv (fun t => f (quadrupoleAngularFlow k t * U)) :=
      funext fun t => (hasDerivAt_leftAngularOrbit_of_origin (quadrupoleAngularFlow k)
        (quadrupoleAngularFlow_add k) f (d₁ k) (fun W => hFirst k W 0) U t).deriv.symm
    rw [hShift]
    exact hSecond k U
  · intro U
    let a := toIsometry U.1 x
    let b := toIsometry U.2 y
    have ha : a ≠ 0 := fun hz => hx ((toIsometry U.1).injective (hz.trans (map_zero _).symm))
    have hb : b ≠ 0 := fun hz => hy ((toIsometry U.2).injective (hz.trans (map_zero _).symm))
    have h₁ := quadrupoleAverage_eigenvalue_of_homogeneous_harmonic (n := n) (fun z => F (z, b))
      (hF.comp (contDiff_id.prodMk contDiff_const)) (fun z => hHom₁ z b) (fun z => hHarm₁ z b) a ha
    have h₂ := quadrupoleAverage_eigenvalue_of_homogeneous_harmonic (n := m) (fun z => F (a, z))
      (hF.comp (contDiff_const.prodMk contDiff_id)) (fun z => hHom₂ a z) (hHarm₂ a) b hb
    change (∑ k, quadrupoleAngularWeight k * d₂ k U) =
      -((n : ℝ) * ((n : ℝ) + 1) / 3 + (m : ℝ) * ((m : ℝ) + 1) / 3) * F (a, b)
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [quadrupoleAngularWeight, ← (hSecond _ _).deriv, f, c, quadrupoleAngularFlow,
      Bool.false_eq_true, if_false, if_true, Prod.fst_mul, Prod.snd_mul, one_mul, toIsometry_mul_apply]
    change (∑ k, quadrupoleAverageWeight k * deriv (deriv (fun t =>
      F (a, toIsometry (quadrupoleAverageRotation k t) b))) 0) +
      (∑ k, quadrupoleAverageWeight k * deriv (deriv (fun t =>
      F (toIsometry (quadrupoleAverageRotation k t) a, b))) 0) = _
    rw [h₁, h₂]
    ring

end Isomerization.SpatialSO3
