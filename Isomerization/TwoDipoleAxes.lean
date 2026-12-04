import Isomerization.Coulomb
import Isomerization.NegativeAxisFrameLift
import Isomerization.NeutralChargeMultipoles
import Isomerization.Spectral
import Mathlib.Analysis.NormedSpace.Connected

open Set
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

private def dipoleAxisField (e u : Spatial) : Spatial :=
  u - (3 * ⟪e, u⟫_ℝ) • e

private theorem dipoleAxisField_ne_zero (e : Spatial) (he : ‖e‖ = 1)
    {u : Spatial} (hu : u ≠ 0) : dipoleAxisField e u ≠ 0 := by
  intro hZero
  have he₁ : (innerSL ℝ e).toLinearMap e = 1 := by simp [real_inner_self_eq_norm_sq, he]
  have hInv := Spectral.dipole_inverse_left (innerSL ℝ e).toLinearMap e he₁ u
  change dipoleAxisField e u - ((3 / 2 : ℝ) * (innerSL ℝ e).toLinearMap (dipoleAxisField e u)) • e = u at hInv
  rw [hZero, map_zero, mul_zero, zero_smul, sub_zero] at hInv
  exact hu hInv.symm

private theorem continuous_dipoleAxisField (e : Spatial) : Continuous (dipoleAxisField e) :=
  continuous_id.sub ((continuous_const.mul (continuous_const.inner continuous_id)).smul continuous_const)

private theorem dipoleAxisField_pairing (e u v : Spatial) :
    ⟪dipoleAxisField e u, v⟫_ℝ = dipoleDipoleCoefficient e u v := by
  rw [dipoleAxisField, inner_sub_left, real_inner_smul_left, dipoleDipoleCoefficient]

/-- For a fixed line of centres, the strict attractive set of two dipole
axes is path connected. The field `(I - 3 e eᵀ) u` is nonzero for each unit `u`. -/
theorem isPathConnected_twoDipoleAxes (e : Spatial) (he : ‖e‖ = 1) :
    IsPathConnected {p : Metric.sphere (0 : Spatial) 1 × Metric.sphere (0 : Spatial) 1 |
      dipoleDipoleCoefficient e p.1.val p.2.val < 0} := by
  let U := Metric.sphere (0 : Spatial) 1
  have hRank : 1 < Module.rank ℝ Spatial := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ Spatial by simp [Spatial])
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hRank (0 : Spatial) (by norm_num : (0 : ℝ) ≤ 1))
  have hCont : Continuous (fun u : U => dipoleAxisField e u.val) :=
    (continuous_dipoleAxisField e).comp continuous_subtype_val
  have hNonzero (u : U) : dipoleAxisField e u.val ≠ 0 := by
    have hNorm : ‖u.val‖ = 1 := by simpa only [U, Metric.mem_sphere, dist_zero_right] using u.property
    have hU : u.val ≠ 0 := by
      intro h
      rw [h, norm_zero] at hNorm
      exact zero_ne_one hNorm
    exact dipoleAxisField_ne_zero e he hU
  simpa only [negativeDipoleDirectionFamily, mem_univ, true_and, dipoleAxisField_pairing] using
    (isPathConnected_negativeDipoleDirectionFamily (isPathConnected_univ : IsPathConnected (univ : Set U))
      hCont.continuousOn (fun u _ => hNonzero u))

end Isomerization
