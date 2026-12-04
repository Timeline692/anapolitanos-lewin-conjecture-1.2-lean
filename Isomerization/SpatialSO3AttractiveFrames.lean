import Isomerization.SpatialSO3Topology
import Isomerization.NeutralChargeMultipoles
import Isomerization.Spectral

open Set
open scoped InnerProductSpace Matrix

noncomputable section
namespace Isomerization.SpatialSO3

private def inversionHomeomorph : SpatialSO3 ≃ₜ SpatialSO3 where
  toFun U := U⁻¹
  invFun U := U⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  continuous_toFun := continuous_inverse
  continuous_invFun := continuous_inverse

theorem continuous_action : Continuous (fun p : SpatialSO3 × Spatial => toIsometry p.1 p.2) := by
  have hA : Continuous (fun p : SpatialSO3 × Spatial => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun p : SpatialSO3 × Spatial => WithLp.ofLp p.2) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp continuous_snd
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (hA.matrix_mulVec hx)

private def bodyAxis (e : UnitSpatialSphere) (U : SpatialSO3) : UnitSpatialSphere := axis e U⁻¹

private def labGradient (e : UnitSpatialSphere) (g : UnitSpatialSphere → Spatial) (U : SpatialSO3) : Spatial :=
  toIsometry U (g (bodyAxis e U))

private def pairAxes (ν : UnitSpatialSphere) (p : SpatialSO3 × SpatialSO3) : SpatialSO3 × UnitSpatialSphere :=
  (p.1, axis ν p.2)

private theorem continuous_bodyAxis (e : UnitSpatialSphere) : Continuous (bodyAxis e) :=
  (continuous_axis e).comp continuous_inverse

private theorem isOpenMap_bodyAxis (e : UnitSpatialSphere) : IsOpenMap (bodyAxis e) :=
  (isOpenMap_axis e).comp inversionHomeomorph.isOpenMap

private theorem isConnected_bodyAxis_fibre (e b : UnitSpatialSphere) : IsConnected (bodyAxis e ⁻¹' {b}) :=
  (inversionHomeomorph.isPathConnected_preimage.mpr (isPathConnected_axis_fibre e b)).isConnected

set_option maxHeartbeats 1000000 in
private theorem continuous_labGradient (e : UnitSpatialSphere) {g : UnitSpatialSphere → Spatial}
    (hg : Continuous g) : Continuous (labGradient e g) := by
  have hPair : Continuous (fun U : SpatialSO3 => (U, g (bodyAxis e U))) :=
    continuous_id.prodMk (hg.comp (continuous_bodyAxis e))
  change Continuous ((fun p : SpatialSO3 × Spatial => toIsometry p.1 p.2) ∘
    (fun U : SpatialSO3 => (U, g (bodyAxis e U))))
  exact continuous_action.comp hPair

private theorem labGradient_eq_zero_iff (e : UnitSpatialSphere) (g : UnitSpatialSphere → Spatial) (U : SpatialSO3) :
    labGradient e g U = 0 ↔ g (bodyAxis e U) = 0 := by
  change toIsometry U (g (bodyAxis e U)) = 0 ↔ g (bodyAxis e U) = 0
  exact ⟨fun h => (toIsometry U).injective (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

private theorem continuous_pairAxes (ν : UnitSpatialSphere) : Continuous (pairAxes ν) :=
  continuous_fst.prodMk ((continuous_axis ν).comp continuous_snd)

private theorem isOpenMap_pairAxes (ν : UnitSpatialSphere) : IsOpenMap (pairAxes ν) :=
  (show IsOpenMap (id : SpatialSO3 → SpatialSO3) from IsOpenMap.id).prodMap (isOpenMap_axis ν)

private theorem isConnected_pairAxes_fibre (ν : UnitSpatialSphere) (p : SpatialSO3 × UnitSpatialSphere) :
    IsConnected (pairAxes ν ⁻¹' {p}) := by
  let insert (V : SpatialSO3) := (p.1, V)
  have hEq : insert '' (axis ν ⁻¹' {p.2}) = pairAxes ν ⁻¹' {p} := by
    ext q
    constructor
    · rintro ⟨V, hV, rfl⟩
      change (p.1, axis ν V) = p
      exact Prod.ext rfl hV
    · intro hq
      change (q.1, axis ν q.2) = p at hq
      exact ⟨q.2, congrArg Prod.snd hq, Prod.ext (congrArg Prod.fst hq).symm rfl⟩
  have hPath : IsPathConnected (insert '' (axis ν ⁻¹' {p.2})) :=
    (isPathConnected_axis_fibre ν p.2).image (continuous_const.prodMk continuous_id)
  exact (hEq ▸ hPath : IsPathConnected (pairAxes ν ⁻¹' {p})).isConnected

set_option maxHeartbeats 600000 in
/-- The strict attractive set of pairs of labelled spatial rotations. The
exterior gradient is specified in source-body coordinates, and it need only
vanish on a countable set of directions. -/
theorem isPathConnected_attractiveDipoleFrames (e ν : UnitSpatialSphere)
    {g : UnitSpatialSphere → Spatial} (hg : Continuous g) (hZeros : {z | g z = 0}.Countable) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      ⟪toIsometry p.1 (g (axis e p.1⁻¹)), (axis ν p.2).val⟫_ℝ < 0} := by
  exact @isPathConnected_dipoleFrames_of_countable_gradientZeros SpatialSO3 (SpatialSO3 × SpatialSO3)
    _ _ _ _ (bodyAxis e) (continuous_bodyAxis e) (isOpenMap_bodyAxis e) g hg hZeros
    (fun b _ => isConnected_bodyAxis_fibre e b) (labGradient e g) (continuous_labGradient e hg)
    (labGradient_eq_zero_iff e g) (pairAxes ν) (continuous_pairAxes ν) (isOpenMap_pairAxes ν)
    (fun p _ => isConnected_pairAxes_fibre ν p)

/-- In the dipole–dipole case the body gradient is everywhere nonzero, so the
strict attractive set of pairs of labelled rotations is path connected. -/
theorem isPathConnected_attractiveDipoleDipoleFrames (e ν : UnitSpatialSphere)
    {d : Spatial} (hd : d ≠ 0) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      dipoleDipoleCoefficient e.val (toIsometry p.1 d) (toIsometry p.2 ν.val) < 0} := by
  let g (z : UnitSpatialSphere) := d - (3 * ⟪z.val, d⟫_ℝ) • z.val
  have hInner : Continuous (fun z : UnitSpatialSphere => ⟪z.val, d⟫_ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hg : Continuous g := continuous_const.sub ((continuous_const.mul hInner).smul continuous_subtype_val)
  have hNonzero (z : UnitSpatialSphere) : g z ≠ 0 := by
    intro hZero
    have hz : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
    have hzInner : (innerSL ℝ z.val).toLinearMap z.val = 1 := by simp [real_inner_self_eq_norm_sq, hz]
    have hInv := Spectral.dipole_inverse_left (innerSL ℝ z.val).toLinearMap z.val hzInner d
    change g z - ((3 / 2 : ℝ) * (innerSL ℝ z.val).toLinearMap (g z)) • z.val = d at hInv
    rw [hZero, map_zero, mul_zero, zero_smul, sub_zero] at hInv
    exact hd hInv.symm
  have hZeros : {z | g z = 0}.Countable := by
    rw [show {z | g z = 0} = ∅ from eq_empty_iff_forall_notMem.mpr hNonzero]
    exact countable_empty
  have hPairing (U V : SpatialSO3) :
      ⟪toIsometry U (g (axis e U⁻¹)), (axis ν V).val⟫_ℝ =
        dipoleDipoleCoefficient e.val (toIsometry U d) (toIsometry V ν.val) := by
    have hAxis : toIsometry U (axis e U⁻¹).val = e.val := congrArg Subtype.val <| calc
      axis (axis e U⁻¹) U = axis e (U * U⁻¹) := (axis_mul e U U⁻¹).symm
      _ = e := by rw [mul_inv_cancel, axis_one]
    have hProjection : ⟪(axis e U⁻¹).val, d⟫_ℝ = ⟪e.val, toIsometry U d⟫_ℝ := by
      rw [← (toIsometry U).inner_map_map, hAxis]
    change ⟪toIsometry U (d - (3 * ⟪(axis e U⁻¹).val, d⟫_ℝ) • (axis e U⁻¹).val),
      toIsometry V ν.val⟫_ℝ = _
    rw [map_sub, map_smul, hProjection, hAxis, inner_sub_left, real_inner_smul_left, dipoleDipoleCoefficient]
  simpa only [hPairing] using isPathConnected_attractiveDipoleFrames e ν hg hZeros

end Isomerization.SpatialSO3
