import Isomerization.AngularQuadrupoleEigenvalue
import Isomerization.AngularRotationFlow
import Mathlib.Analysis.Calculus.MeanValue

open Filter Set
open scoped Matrix Matrix.Norms.Elementwise BigOperators NNReal Topology

noncomputable section
namespace Isomerization

/-- An angular eigenfunction and its first two derivatives along the
specified one-parameter rotations. -/
structure AngularFlowEigenfunction {G ι : Type*} [Group G] [TopologicalSpace G] [Fintype ι]
    (flow : ι → ℝ → G) (w : ι → ℝ) (eigenvalue : ℝ) (f : G → ℝ) where
  d₁ : ι → G → ℝ
  d₂ : ι → G → ℝ
  continuous_f : Continuous f
  continuous_d₁ : ∀ k, Continuous (d₁ k)
  continuous_d₂ : ∀ k, Continuous (d₂ k)
  first : ∀ k x, HasDerivAt (fun t => f (flow k t * x)) (d₁ k x) 0
  second : ∀ k x, HasDerivAt (fun t => d₁ k (flow k t * x)) (d₂ k x) 0
  eigen : ∀ x, (∑ k, w k * d₂ k x) = -eigenvalue * f x

/-- Compactness bounds every derivative along a smooth left orbit, so
each orbit has a Lipschitz constant independent of its starting point. -/
theorem exists_lipschitzWith_leftAngularOrbit
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (flow : ℝ → G) (hAdd : ∀ s t, flow (s + t) = flow s * flow t)
    (f df : G → ℝ) (hdf : Continuous df)
    (hOrigin : ∀ x, HasDerivAt (fun t => f (flow t * x)) (df x) 0) :
    ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun t => f (flow t * x)) := by
  have hBound := (isCompact_univ.image hdf.nnnorm).bddAbove
  obtain ⟨K, hK⟩ := hBound
  refine ⟨K, fun x => lipschitzWith_of_nnnorm_deriv_le ?_ ?_⟩
  · intro t
    exact (hasDerivAt_leftAngularOrbit_of_origin flow hAdd f df hOrigin x t).differentiableAt
  · intro t
    rw [(hasDerivAt_leftAngularOrbit_of_origin flow hAdd f df hOrigin x t).deriv]
    exact hK ⟨_, mem_univ _, rfl⟩

private theorem hasDerivAt_timeSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × E → ℝ} {t : ℝ} {x : E} (h : DifferentiableAt ℝ H (t, x)) :
    HasDerivAt (fun s => H (s, x)) (fderiv ℝ H (t, x) (1, 0)) t := by
  have hu : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact h.hasFDerivAt.comp_hasDerivAt t hu

private def partialTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ × E → ℝ) (p : ℝ × E) : ℝ := fderiv ℝ H p (1, 0)

private theorem contDiff_partialTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × E → ℝ} {n : WithTop ℕ∞} (h : ContDiff ℝ (n + 1) H) :
    ContDiff ℝ n (partialTimeDeriv H) :=
  (h.fderiv_right le_rfl).clm_apply contDiff_const

namespace SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

abbrev QuadrupoleAngularDirection := Bool × ((Fin 3 ⊕ Fin 4) × Bool)

/-- Left angular rotations move either the source or target frame. -/
def quadrupoleAngularFlow (k : QuadrupoleAngularDirection) (t : ℝ) : Frames :=
  if k.1 then (1, quadrupoleAverageRotation k.2 t) else (quadrupoleAverageRotation k.2 t, 1)

@[simp] theorem quadrupoleAngularFlow_zero (k : QuadrupoleAngularDirection) :
    quadrupoleAngularFlow k 0 = 1 := by
  rcases k with ⟨b, k⟩
  cases b <;> simp [quadrupoleAngularFlow]

theorem quadrupoleAngularFlow_add (k : QuadrupoleAngularDirection) (s t : ℝ) :
    quadrupoleAngularFlow k (s + t) = quadrupoleAngularFlow k s * quadrupoleAngularFlow k t := by
  rcases k with ⟨b, k⟩
  cases b <;>
    simp only [quadrupoleAngularFlow, Bool.false_eq_true, if_false, if_true, quadrupoleAverageRotation_add,
      Prod.mk_mul_mk, one_mul]

theorem continuous_quadrupoleAngularFlow (k : QuadrupoleAngularDirection) :
    Continuous (quadrupoleAngularFlow k) := by
  rcases k with ⟨b, k⟩
  cases b
  · exact (continuous_quadrupoleAverageRotation k).prodMk continuous_const
  · exact continuous_const.prodMk (continuous_quadrupoleAverageRotation k)

def quadrupoleAngularWeight (k : QuadrupoleAngularDirection) : ℝ := quadrupoleAverageWeight k.2

theorem quadrupoleAngularWeight_pos (k : QuadrupoleAngularDirection) :
    0 < quadrupoleAngularWeight k := quadrupoleAverageWeight_pos k.2

private def orbitInMatrices (k : QuadrupoleAngularDirection) (x : ℝ × (M × M)) : M × M :=
  if k.1 then (x.2.1, (quadrupoleAverageRotation k.2 x.1).val * x.2.2)
  else ((quadrupoleAverageRotation k.2 x.1).val * x.2.1, x.2.2)

private theorem contDiff_orbitInMatrices (k : QuadrupoleAngularDirection) :
    ContDiff ℝ 2 (orbitInMatrices k) := by
  have hEntry (i j : Fin 3) :
      ContDiff ℝ 2 (fun t : ℝ => (quadrupoleAverageRotation k.2 t).val i j) := by
    rw [← contDiffOn_univ]
    exact AnalyticOnNhd.contDiffOn
      (fun t _ => analyticAt_quadrupoleAverageRotation_entry k.2 i j t) uniqueDiffOn_univ
  have hR : ContDiff ℝ 2 (fun x : ℝ × (M × M) => (quadrupoleAverageRotation k.2 x.1).val) :=
    (contDiff_pi.mpr (fun i => contDiff_pi.mpr (fun j => hEntry i j))).comp contDiff_fst
  have hA : ContDiff ℝ 2 (fun x : ℝ × (M × M) => x.2.1) := contDiff_fst.comp contDiff_snd
  have hB : ContDiff ℝ 2 (fun x : ℝ × (M × M) => x.2.2) := contDiff_snd.comp contDiff_snd
  have hMul₁ : ContDiff ℝ 2 (fun x : ℝ × (M × M) => (quadrupoleAverageRotation k.2 x.1).val * x.2.1) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    have hTerm (l : Fin 3) : ContDiff ℝ 2
        (fun x : ℝ × (M × M) => (quadrupoleAverageRotation k.2 x.1).val i l * x.2.1 l j) :=
      ((contDiff_pi.mp (contDiff_pi.mp hR i)) l).mul
        ((contDiff_pi.mp (contDiff_pi.mp hA l)) j)
    exact ((hTerm 0).add (hTerm 1)).add (hTerm 2)
  have hMul₂ : ContDiff ℝ 2 (fun x : ℝ × (M × M) => (quadrupoleAverageRotation k.2 x.1).val * x.2.2) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    have hTerm (l : Fin 3) : ContDiff ℝ 2
        (fun x : ℝ × (M × M) => (quadrupoleAverageRotation k.2 x.1).val i l * x.2.2 l j) :=
      ((contDiff_pi.mp (contDiff_pi.mp hR i)) l).mul
        ((contDiff_pi.mp (contDiff_pi.mp hB l)) j)
    exact ((hTerm 0).add (hTerm 1)).add (hTerm 2)
  rcases k with ⟨b, k⟩
  cases b
  · exact hMul₁.prodMk hB
  · exact hA.prodMk hMul₂

private theorem orbitInMatrices_flow (k : QuadrupoleAngularDirection) (t : ℝ) (x : Frames) :
    orbitInMatrices k (t, x.1.val, x.2.val) =
      ((quadrupoleAngularFlow k t * x).1.val, (quadrupoleAngularFlow k t * x).2.val) := by
  rcases k with ⟨b, k⟩
  cases b <;>
    simp [orbitInMatrices, quadrupoleAngularFlow]

/-- The joint quadrupole coefficient has two continuous orbit derivatives.
The weighted eigenvalue is two per frame, hence four on the product. -/
def jointQuadrupoleAngular_flowEigenfunction
    {ι : Type*} [Fintype ι] (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M)
    (hA : ∀ i, (A i)ᵀ = A i) (hTA : ∀ i, (A i).trace = 0)
    (hB : ∀ i, (B i)ᵀ = B i) (hTB : ∀ i, (B i).trace = 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight 4 (jointQuadrupoleAngular F A B) := by
  classical
  let f := jointQuadrupoleAngular F A B
  let h := jointQuadrupoleAngular_has_analytic_extension F A B
  let H := Classical.choose h
  have hH : ContDiff ℝ 2 H := by
    rw [← contDiffOn_univ]
    exact (Classical.choose_spec h).1.contDiffOn uniqueDiffOn_univ
  let c (x : Frames) : M × M := (x.1.val, x.2.val)
  have hc : Continuous c := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  let V (k : QuadrupoleAngularDirection) := H ∘ orbitInMatrices k
  have hV (k) : ContDiff ℝ 2 (V k) := hH.comp (contDiff_orbitInMatrices k)
  have hValue (k) (t : ℝ) (x : Frames) : V k (t, c x) = f (quadrupoleAngularFlow k t * x) := by
    change H (orbitInMatrices k (t, x.1.val, x.2.val)) = f (quadrupoleAngularFlow k t * x)
    rw [orbitInMatrices_flow]
    exact ((Classical.choose_spec h).2 _).symm
  let d₁ (k : QuadrupoleAngularDirection) (x : Frames) := deriv (fun t => f (quadrupoleAngularFlow k t * x)) 0
  let d₂ (k : QuadrupoleAngularDirection) (x : Frames) :=
    deriv (deriv (fun t => f (quadrupoleAngularFlow k t * x))) 0
  have hV₁ (k) : ContDiff ℝ 1 (partialTimeDeriv (V k)) :=
    contDiff_partialTimeDeriv (hV k)
  have hV₂ (k) : ContDiff ℝ 0 (partialTimeDeriv (partialTimeDeriv (V k))) :=
    contDiff_partialTimeDeriv (hV₁ k)
  have hFirst (k) (x : Frames) (t : ℝ) : HasDerivAt
      (fun s => f (quadrupoleAngularFlow k s * x)) (partialTimeDeriv (V k) (t, c x)) t := by
    simp_rw [← hValue]
    exact hasDerivAt_timeSection ((hV k).differentiable (by norm_num) _)
  have hFirstEq (k) (x : Frames) : deriv (fun t => f (quadrupoleAngularFlow k t * x)) =
      fun t => partialTimeDeriv (V k) (t, c x) := funext fun t => (hFirst k x t).deriv
  have hSecond (k) (x : Frames) : HasDerivAt
      (deriv (fun t => f (quadrupoleAngularFlow k t * x)))
      (partialTimeDeriv (partialTimeDeriv (V k)) (0, c x)) 0 := by
    rw [hFirstEq k x]
    exact hasDerivAt_timeSection ((hV₁ k).differentiable (by norm_num) _)
  refine ⟨d₁, d₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Continuous f
    have hf : f = H ∘ c := funext (Classical.choose_spec h).2
    rw [hf]
    exact hH.continuous.comp hc
  · intro k
    have hEq : d₁ k = fun x => partialTimeDeriv (V k) (0, c x) :=
      funext fun x => (hFirst k x 0).deriv
    rw [hEq]
    exact (hV₁ k).continuous.comp (continuous_const.prodMk hc)
  · intro k
    have hEq : d₂ k = fun x => partialTimeDeriv (partialTimeDeriv (V k)) (0, c x) :=
      funext fun x => (hSecond k x).deriv
    rw [hEq]
    exact (hV₂ k).continuous.comp (continuous_const.prodMk hc)
  · intro k x
    simpa only [d₁, (hFirst k x 0).deriv] using hFirst k x 0
  · intro k x
    have hOrigin (y : Frames) : HasDerivAt (fun t => f (quadrupoleAngularFlow k t * y)) (d₁ k y) 0 := by
      simpa only [d₁, (hFirst k y 0).deriv] using hFirst k y 0
    have hShift : (fun t => d₁ k (quadrupoleAngularFlow k t * x)) =
        deriv (fun t => f (quadrupoleAngularFlow k t * x)) :=
      funext fun t => (hasDerivAt_leftAngularOrbit_of_origin (quadrupoleAngularFlow k)
        (quadrupoleAngularFlow_add k) f (d₁ k) hOrigin x t).deriv.symm
    rw [hShift]
    simpa only [d₂, (hSecond k x).deriv] using hSecond k x
  · rintro ⟨U, V'⟩
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [quadrupoleAngularWeight, d₂, f, quadrupoleAngularFlow, Bool.false_eq_true,
      if_false, if_true, Prod.mk_mul_mk, one_mul]
    rw [jointQuadrupoleAngular_source_weighted_second F A B hA hTA,
      jointQuadrupoleAngular_target_weighted_second F A B hB hTB]
    ring

end SpatialSO3
end Isomerization
