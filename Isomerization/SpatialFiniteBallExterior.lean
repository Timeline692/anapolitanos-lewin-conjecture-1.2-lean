import Mathlib.Analysis.NormedSpace.Connected
import Isomerization.Coulomb

open Metric Set

noncomputable section
namespace Isomerization

private def pushOutsideBall (a : Spatial) (r : ℝ) (z : Spatial) : Spatial :=
  a + max 1 (r / ‖z - a‖) • (z - a)

private theorem pushOutsideBall_eq_self {a z : Spatial} {r : ℝ}
    (hza : z ≠ a) (h : r ≤ dist z a) : pushOutsideBall a r z = z := by
  have hd : 0 < ‖z - a‖ := by rw [← dist_eq_norm]; exact dist_pos.mpr hza
  have hle : r / ‖z - a‖ ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    rwa [one_mul, ← dist_eq_norm]
  simp only [pushOutsideBall, max_eq_left hle, one_smul]
  abel

private theorem dist_pushOutsideBall_eq_radius {a z : Spatial} {r : ℝ}
    (hza : z ≠ a) (h : dist z a < r) : dist (pushOutsideBall a r z) a = r := by
  have hd : 0 < ‖z - a‖ := by rw [← dist_eq_norm]; exact dist_pos.mpr hza
  have hr : 0 < r := (dist_pos.mpr hza).trans h
  have hge : 1 ≤ r / ‖z - a‖ := by
    apply (le_div_iff₀ hd).mpr
    rw [one_mul, ← dist_eq_norm]
    exact h.le
  rw [dist_eq_norm, pushOutsideBall, max_eq_right hge, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg hr.le hd.le), div_mul_cancel₀ _ hd.ne']

private theorem continuousOn_pushOutsideBall (a : Spatial) (r : ℝ) :
    ContinuousOn (pushOutsideBall a r) ({a}ᶜ : Set Spatial) := by
  have hNorm : Continuous (fun z : Spatial => ‖z - a‖) :=
    (continuous_id.sub continuous_const).norm
  have hDiv : ContinuousOn (fun z : Spatial => r / ‖z - a‖) ({a}ᶜ : Set Spatial) :=
    continuousOn_const.div hNorm.continuousOn (fun z hz => by simpa [sub_eq_zero] using hz)
  have hFactor : ContinuousOn (fun z : Spatial => max 1 (r / ‖z - a‖)) ({a}ᶜ : Set Spatial) :=
    continuous_max.comp_continuousOn (continuousOn_const.prodMk hDiv)
  exact continuousOn_const.add (hFactor.smul
    (continuous_id.sub continuous_const).continuousOn)

/-- The common exterior of a finite family of pairwise separated open
balls in physical space admits a path between any two of its points.
The path can touch obstacle spheres and never enters an obstacle. -/
theorem joinedIn_spatial_exterior_of_pairwise_separated_balls
    {ι : Type*} [Fintype ι] (c : ι → Spatial) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hsep : Pairwise fun i j => r i + r j ≤ dist (c i) (c j))
    {x y : Spatial} (hx : ∀ i, r i ≤ dist x (c i)) (hy : ∀ i, r i ≤ dist y (c i)) :
    JoinedIn {z | ∀ i, r i ≤ dist z (c i)} x y := by
  classical
  have hRank : 1 < Module.rank ℝ Spatial := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ Spatial by
      rw [finrank_euclideanSpace_fin]
      decide)
  have hOutside {w : Spatial} (hw : ∀ i, r i ≤ dist w (c i)) : w ∉ range c := by
    rintro ⟨i, rfl⟩
    exact (hr i).not_ge ((hw i).trans_eq (dist_self _))
  let D (s : Finset ι) : Set Spatial := {z | z ∉ range c ∧ ∀ j ∈ s, r j ≤ dist z (c j)}
  have hJoin (s : Finset ι) : JoinedIn (D s) x y := by
    induction s using Finset.induction_on with
    | empty =>
      exact (((finite_range c).countable.isPathConnected_compl_of_one_lt_rank hRank).joinedIn
        x (hOutside hx) y (hOutside hy)).mono (fun _ hz => ⟨hz, by simp⟩)
    | @insert i s _ hOld =>
      have hne {z : Spatial} (hz : z ∉ range c) : z ≠ c i :=
        fun he => hz ⟨i, he.symm⟩
      have hCont : ContinuousOn (pushOutsideBall (c i) (r i)) (D s) :=
        (continuousOn_pushOutsideBall _ _).mono (fun _ hz => hne hz.1)
      have hMapped := hOld.map_continuousOn hCont
      rw [pushOutsideBall_eq_self (hne (hOutside hx)) (hx i),
        pushOutsideBall_eq_self (hne (hOutside hy)) (hy i)] at hMapped
      apply hMapped.mono
      rintro _ ⟨z, hz, rfl⟩
      rcases le_or_gt (r i) (dist z (c i)) with hi | hi
      · rw [pushOutsideBall_eq_self (hne hz.1) hi]
        exact ⟨hz.1, fun j hj => (Finset.mem_insert.mp hj).elim
          (fun he => he.symm ▸ hi) (hz.2 j)⟩
      have hSphere := dist_pushOutsideBall_eq_radius (hne hz.1) hi
      have hAll (j : ι) : r j ≤ dist (pushOutsideBall (c i) (r i) z) (c j) := by
        rcases eq_or_ne i j with rfl | hij
        · exact hSphere.ge
        · have hTri := dist_triangle (c i) (pushOutsideBall (c i) (r i) z) (c j)
          rw [dist_comm (c i) (pushOutsideBall (c i) (r i) z), hSphere] at hTri
          linarith only [hsep hij, hTri]
      exact ⟨hOutside hAll, fun j _ => hAll j⟩
  exact (hJoin Finset.univ).mono (fun _ hz i => hz.2 i (Finset.mem_univ i))

end Isomerization
