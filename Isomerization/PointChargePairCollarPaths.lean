import Isomerization.NeutralPointChargeSector
import Isomerization.InjectiveSpatialLayoutPaths

open Metric Set

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- A punctured open ball in physical space is path connected. -/
theorem isPathConnected_spatial_puncturedBall (x : Spatial) {R : ℝ} (hR : 0 < R) :
    IsPathConnected {y : Spatial | 0 < dist y x ∧ dist y x < R} := by
  let P := Ioo (0 : ℝ) R ×ˢ sphere (0 : Spatial) 1
  let F (p : ℝ × Spatial) := x + p.1 • p.2
  have hF : Continuous F := continuous_const.add (continuous_fst.smul continuous_snd)
  have hI := (convex_Ioo (𝕜 := ℝ) (0 : ℝ) R).isPathConnected (nonempty_Ioo.mpr hR)
  have hRank : 1 < Module.rank ℝ Spatial := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ Spatial by rw [finrank_euclideanSpace_fin]; decide)
  have hS := isPathConnected_sphere hRank (0 : Spatial) (by norm_num : (0 : ℝ) ≤ 1)
  have hP : IsPathConnected P := by
    refine (isPathConnected_iff).mpr ⟨⟨(R / 2, SpatialSO3.thirdAxis.val),
      ⟨⟨by positivity, by linarith⟩, SpatialSO3.thirdAxis.property⟩⟩, ?_⟩
    intro p hp q hq
    obtain ⟨f, hf⟩ := hI.joinedIn p.1 hp.1 q.1 hq.1
    obtain ⟨g, hg⟩ := hS.joinedIn p.2 hp.2 q.2 hq.2
    exact ⟨f.prod g, fun t => ⟨hf t, hg t⟩⟩
  have hImage : F '' P = {y : Spatial | 0 < dist y x ∧ dist y x < R} := by
    ext y
    constructor
    · rintro ⟨⟨r, d⟩, ⟨hr, hd⟩, rfl⟩
      have hd' : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp hd
      have hDist : dist (F (r, d)) x = r := by
        change dist (x + r • d) x = r
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hd', mul_one, Real.norm_of_nonneg hr.1.le]
      change 0 < dist (F (r, d)) x ∧ dist (F (r, d)) x < R
      rw [hDist]
      exact hr
    · rintro ⟨hy, hyR⟩
      let r := dist y x
      let d := r⁻¹ • (y - x)
      have hd : d ∈ sphere (0 : Spatial) 1 := by
        rw [mem_sphere_zero_iff_norm]
        change ‖r⁻¹ • (y - x)‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy.le),
          ← dist_eq_norm, inv_mul_cancel₀ hy.ne']
      refine ⟨(r, d), ⟨⟨hy, hyR⟩, hd⟩, ?_⟩
      change x + r • (r⁻¹ • (y - x)) = y
      rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul]
      abel
  rw [← hImage]
  exact hP.image hF

/-- The configurations obtained by moving one label inside a punctured
ball around its partner while all other labels stay fixed. -/
def pointChargePairCollar {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) (i j : ι) (R : ℝ) : Set (ι → Spatial) :=
  Function.update x i '' {y : Spatial | 0 < dist y (x j) ∧ dist y (x j) < R}

theorem isPathConnected_pointChargePairCollar {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) (i j : ι) {R : ℝ} (hR : 0 < R) :
    IsPathConnected (pointChargePairCollar x i j R) :=
  (isPathConnected_spatial_puncturedBall (x j) hR).image (continuous_update_spatial_layout x i)

/-- At fixed positions of the other labels, a shared attractive pair
has one path-connected collision collar in both negative sectors. -/
theorem exists_pointChargePairCollar_in_common_negativeSector
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q p : ι → ℝ) (x : ι → Spatial) (hx : Function.Injective x)
    {i j : ι} (hq : q i * q j < 0) (hp : p i * p j < 0) :
    ∃ R : ℝ, 0 < R ∧ IsPathConnected (pointChargePairCollar x i j R) ∧
      pointChargePairCollar x i j R ⊆ negativePointChargeSector q ∩ negativePointChargeSector p := by
  obtain ⟨R, hR, hNear⟩ := exists_pointCharge_pair_puncturedBall_negative q x hx hq
  obtain ⟨T, hT, hNear'⟩ := exists_pointCharge_pair_puncturedBall_negative p x hx hp
  have hRT : 0 < min R T := lt_min hR hT
  refine ⟨min R T, hRT, isPathConnected_pointChargePairCollar x i j hRT, ?_⟩
  rintro _ ⟨y, ⟨hy, hyRT⟩, rfl⟩
  exact ⟨hNear y hy (hyRT.trans_le (min_le_left _ _)), hNear' y hy (hyRT.trans_le (min_le_right _ _))⟩

end Isomerization
