import Isomerization.PointChargeDilatedPath
import Isomerization.MultiClusterFixedShapeBinding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped Topology

noncomputable section
set_option warningAsError true
namespace Isomerization

open private subcriticalNuclearIndex from Isomerization.CoulombSubcriticalBoundaryPatch in
/-- At uniformly separated centres the labelled installation of fixed
shapes is continuous and uniquely determined by its fragment projections. -/
theorem exists_continuous_labelled_fixedShape_centreLayout {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    ∃ L : ℝ, 0 < L ∧
      let Centres := {c : ι → Spatial // Pairwise fun a b => L ≤ dist (c a) (c b)}
      ∃ F : Centres → Configuration m, Continuous F ∧
        (∀ c, (F c, c.val) ∈ fixedShapeCentreLayouts m ν Q) ∧
        ∀ c Y, (Y, c.val) ∈ fixedShapeCentreLayouts m ν Q → F c = Y := by
  obtain ⟨L, hL, hLayout⟩ := exists_labelled_fixedShape_layout m ν Q
  let Centres := {c : ι → Spatial // Pairwise fun a b => L ≤ dist (c a) (c b)}
  choose F hF using fun c : Centres => hLayout c.val c.property
  let e := subcriticalNuclearIndex m ν
  have hPos (c : Centres) (Y : Configuration m) (hY : (Y, c.val) ∈ fixedShapeCentreLayouts m ν Q)
      (j : Fin m.nuclei) : Y.val j = (Q (e.symm j).1).val (e.symm j).2 + c.val (e.symm j).1 := by
    obtain ⟨⟨a, l⟩, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply]
    exact congrArg (fun Z : Configuration (nuclearFragment m ν a) => Z.val l) (hY a)
  refine ⟨L, hL, F, ?_, hF, ?_⟩
  · apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro j
    change Continuous (fun c : Centres => (F c).val j)
    simp_rw [hPos _ _ (hF _) j]
    exact continuous_const.add ((continuous_apply (e.symm j).1).comp continuous_subtype_val)
  · intro c Y hY
    apply Subtype.ext
    funext j
    exact (hPos c (F c) (hF c) j).trans (hPos c Y hY j).symm

set_option maxHeartbeats 3600000 in
/-- A negative electrostatic path lifts to the genuine strict Coulomb
sublevel after a common dilation, given a uniform physical upper bound
whose scaled remainder tends to zero. -/
theorem exists_fixedShape_connection_of_pointChargePath_and_scaled_upper
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (q : ι → ℝ) (E : ℝ)
    {x y : ι → Spatial} (hPath : JoinedIn (negativePointChargeSector q) x y)
    (r₀ : ℝ) (err : ℝ → ℝ) (hErr : Tendsto (fun r => r * err r) atTop (𝓝 0))
    (hUpper : ∀ r ≥ r₀, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      (Pairwise fun i j => r ≤ dist (c i) (c j)) →
      groundEnergy m Y ≤ E + pointChargeEnergy q c + err r) :
    ∃ R : ℝ, 0 < R ∧ ∀ scale ≥ R, ∀ Y W : Configuration m,
      (Y, scale • x) ∈ fixedShapeCentreLayouts m ν Q →
      (W, scale • y) ∈ fixedShapeCentreLayouts m ν Q →
      JoinedIn {Z | groundEnergy m Z < E} Y W := by
  obtain ⟨s, ε, hs, hε, hDilate⟩ := exists_dilated_negativePointChargePath_with_margin q hPath
  obtain ⟨L, _, F, hF, hLayout, hUnique⟩ := exists_continuous_labelled_fixedShape_centreLayout m ν Q
  have hη : 0 < ε * s / 2 := by positivity
  have hEventually : ∀ᶠ r in atTop, r * err r < ε * s / 2 :=
    (tendsto_order.mp hErr).2 _ hη
  obtain ⟨M, hM⟩ := eventually_atTop.1 hEventually
  let R := max 1 (max L (max r₀ M) / s)
  refine ⟨R, zero_lt_one.trans_le (le_max_left _ _), fun scale hScale Y W hY hW => ?_⟩
  have hPos : 0 < scale := zero_lt_one.trans_le ((le_max_left _ _).trans hScale)
  have hLarge : max L (max r₀ M) ≤ scale * s :=
    (div_le_iff₀ hs).1 ((le_max_right _ _).trans hScale)
  obtain ⟨p, hp⟩ := hDilate scale hPos
  let C (t : unitInterval) : {c : ι → Spatial // Pairwise fun i j => L ≤ dist (c i) (c j)} :=
    ⟨p t, fun _ _ hij => ((le_max_left _ _).trans hLarge).trans ((hp t).1 hij)⟩
  have hC : Continuous C := p.continuous.subtype_mk _
  have hSource : F (C 0) = Y := hUnique (C 0) Y (by simpa only [C, p.source] using hY)
  have hTarget : F (C 1) = W := hUnique (C 1) W (by simpa only [C, p.target] using hW)
  let P : Path Y W := ⟨⟨F ∘ C, hF.comp hC⟩, hSource, hTarget⟩
  refine ⟨P, fun t => ?_⟩
  have hBelow := hUpper (scale * s) ((le_max_left _ _).trans ((le_max_right _ _).trans hLarge))
    (F (C t)) (p t) (hLayout (C t)) (hp t).1
  have hSmall := hM (scale * s) ((le_max_right _ _).trans ((le_max_right _ _).trans hLarge))
  have hSmall' : err (scale * s) < ε / (2 * scale) := by
    refine (lt_div_iff₀ (by positivity : 0 < 2 * scale)).2 ?_
    apply (lt_of_mul_lt_mul_right ?_ hs.le)
    calc
      err (scale * s) * (2 * scale) * s = 2 * ((scale * s) * err (scale * s)) := by ring
      _ < ε * s := by linarith only [hSmall]
  have hMargin := (hp t).2
  have hHalf : 0 < ε / (2 * scale) := by positivity
  have hEq : -ε / scale = -(2 * (ε / (2 * scale))) := by ring
  rw [hEq] at hMargin
  change groundEnergy m (F (C t)) < E
  linarith only [hBelow, hMargin, hSmall', hHalf]

/-- Cutoff error at a square-root support radius and the corresponding
monopole remainder are both smaller than an inverse-distance margin. -/
theorem tendsto_scaled_sqrtSupport_monopoleError {a : ℝ} (ha : 0 < a) (C D : ℝ) :
    Tendsto (fun r : ℝ => r * (C * Real.exp (-a * Real.sqrt r) + D * Real.sqrt r / r ^ (2 : ℕ)))
      atTop (𝓝 0) := by
  have hSqrt : Tendsto Real.sqrt atTop atTop := by
    rw [show Real.sqrt = (fun r : ℝ => r ^ (1 / 2 : ℝ)) from funext Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have hExp : Tendsto (fun r : ℝ => (Real.sqrt r) ^ (2 : ℕ) * Real.exp (-a * Real.sqrt r) * C)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl,
      Real.rpow_natCast, zero_mul] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha).comp hSqrt).mul_const C
  have hInv : Tendsto (fun r : ℝ => (Real.sqrt r)⁻¹ * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using hSqrt.inv_tendsto_atTop.mul_const D
  rw [← add_zero (0 : ℝ)]
  refine (hExp.add hInv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hr' : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hSquare := Real.sq_sqrt hr.le
  change (Real.sqrt r) ^ (2 : ℕ) * Real.exp (-a * Real.sqrt r) * C + (Real.sqrt r)⁻¹ * D = _
  rw [hSquare, mul_add]
  congr 1
  · ring
  · calc
      (Real.sqrt r)⁻¹ * D = D * Real.sqrt r / (Real.sqrt r) ^ (2 : ℕ) := by
        field_simp [hr'.ne']
      _ = D * Real.sqrt r / r := congrArg (fun z => D * Real.sqrt r / z) hSquare
      _ = r * (D * Real.sqrt r / r ^ (2 : ℕ)) := by
        field_simp [hr.ne']

end Isomerization
