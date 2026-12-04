import Isomerization.Coulomb
import Isomerization.NegativeAxisFrameLift
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

abbrev UnitSpatialSphere := ↥(Metric.sphere (0 : Spatial) 1)

private theorem spatial_finrank : Module.finrank ℝ Spatial = 3 :=
  finrank_euclideanSpace_fin

private theorem one_lt_spatial_rank : 1 < Module.rank ℝ Spatial := by
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show 1 < Module.finrank ℝ Spatial by rw [spatial_finrank]; decide)

private theorem one_lt_spatial_orthogonal_rank {x : Spatial} (hx : x ≠ 0) :
    1 < Module.rank ℝ (ℝ ∙ x)ᗮ := by
  have hDim := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx, spatial_finrank] at hDim
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show 1 < Module.finrank ℝ (ℝ ∙ x)ᗮ by omega)

/-- The unit sphere in three real dimensions remains path connected after
removing countably many directions. Use any removed point as the pole. -/
theorem isPathConnected_unitSpatialSphere_compl_countable {F : Set UnitSpatialSphere}
    (hF : F.Countable) : IsPathConnected Fᶜ := by
  by_cases hNonempty : F.Nonempty
  · obtain ⟨v, hv⟩ := hNonempty
    have hvNorm : ‖v.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using v.property
    have hvZero : v.val ≠ 0 := by
      intro h
      rw [h, norm_zero] at hvNorm
      exact zero_ne_one hvNorm
    let chart := stereographic hvNorm
    let T := chart '' (F ∩ chart.source)
    have hT : T.Countable := (hF.mono inter_subset_left).image chart
    have hPath : IsPathConnected Tᶜ :=
      hT.isPathConnected_compl_of_one_lt_rank (one_lt_spatial_orthogonal_rank hvZero)
    have hTarget : chart.target = univ := stereographic_target hvNorm
    have hContinuous : ContinuousOn chart.symm Tᶜ :=
      chart.symm.continuousOn.mono (by rw [chart.symm_source, hTarget]; exact subset_univ _)
    have hImage : chart.symm '' Tᶜ = Fᶜ := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩ hy
        have hzTarget : z ∈ chart.target := by rw [hTarget]; exact mem_univ _
        exact hz ⟨chart.symm z, ⟨hy, chart.map_target hzTarget⟩, chart.right_inv hzTarget⟩
      · intro hy
        have hySource : y ∈ chart.source := by
          change y ∉ ({v} : Set UnitSpatialSphere)
          intro h
          exact hy ((mem_singleton_iff.mp h).symm ▸ hv)
        refine ⟨chart y, ?_, chart.left_inv hySource⟩
        rintro ⟨y', hy', hEq⟩
        exact hy (chart.injOn hy'.2 hySource hEq ▸ hy'.1)
    exact hImage ▸ hPath.image' hContinuous
  · rw [not_nonempty_iff_eq_empty.mp hNonempty, compl_empty]
    letI : PathConnectedSpace UnitSpatialSphere := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere one_lt_spatial_rank (0 : Spatial) (by norm_num : (0 : ℝ) ≤ 1))
    exact isPathConnected_univ

/-- If the exterior gradient vanishes in at most countably many directions,
the full strictly attractive dipole-axis set over the sphere is path connected. -/
theorem isPathConnected_dipoleAxes_of_countable_gradientZeros {g : UnitSpatialSphere → Spatial}
    (hCont : Continuous g) (hZeros : {z | g z = 0}.Countable) :
    IsPathConnected {p : UnitSpatialSphere × UnitSpatialSphere | ⟪g p.1, p.2.val⟫_ℝ < 0} := by
  have hBase := isPathConnected_unitSpatialSphere_compl_countable hZeros
  have hPath := isPathConnected_negativeDipoleDirectionFamily hBase hCont.continuousOn (fun _ hz => hz)
  have hSet : negativeDipoleDirectionFamily ({z | g z = 0}ᶜ : Set UnitSpatialSphere) g =
      {p : UnitSpatialSphere × UnitSpatialSphere | ⟪g p.1, p.2.val⟫_ℝ < 0} := by
    ext p
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro heq
    have hNeg : ⟪g p.1, p.2.val⟫_ℝ < 0 := h
    rw [show g p.1 = 0 from heq, inner_zero_left] at hNeg
    exact lt_irrefl _ hNeg
  exact hSet ▸ hPath

/-- Two open axis projections lift punctured-sphere connectivity first to
the source frames and then to the pairs of attractive frames. The laboratory
gradient may depend on the source frame, with zeros read off its body axis. -/
theorem isPathConnected_dipoleFrames_of_countable_gradientZeros
    {R X : Type*} [TopologicalSpace R] [LocPathConnectedSpace R]
    [TopologicalSpace X] [LocPathConnectedSpace X]
    {axis : R → UnitSpatialSphere} (hAxisCont : Continuous axis) (hAxisOpen : IsOpenMap axis)
    {bodyGradient : UnitSpatialSphere → Spatial} (hBodyCont : Continuous bodyGradient)
    (hZeros : {z | bodyGradient z = 0}.Countable)
    (hAxisFibre : ∀ z, bodyGradient z ≠ 0 → IsConnected (axis ⁻¹' {z}))
    {labGradient : R → Spatial} (hLabCont : Continuous labGradient)
    (hSameZeros : ∀ r, labGradient r = 0 ↔ bodyGradient (axis r) = 0)
    {axes : X → R × UnitSpatialSphere} (hAxesCont : Continuous axes) (hAxesOpen : IsOpenMap axes)
    (hAxesFibre : ∀ p : R × UnitSpatialSphere, ⟪labGradient p.1, p.2.val⟫_ℝ < 0 →
      IsConnected (axes ⁻¹' {p})) :
    IsPathConnected {x : X | ⟪labGradient (axes x).1, (axes x).2.val⟫_ℝ < 0} := by
  let B := ({z | bodyGradient z = 0}ᶜ : Set UnitSpatialSphere)
  have hOpenB : IsOpen B := (isClosed_eq hBodyCont continuous_const).isOpen_compl
  have hPathB : IsPathConnected B := isPathConnected_unitSpatialSphere_compl_countable hZeros
  let R₀ := axis ⁻¹' B
  have hPathR : IsPathConnected R₀ :=
    isPathConnected_preimage_of_openProjection hAxisCont hAxisOpen hOpenB hPathB hAxisFibre
  have hNonzero (r : R) (hr : r ∈ R₀) : labGradient r ≠ 0 := fun h => hr ((hSameZeros r).mp h)
  have hPath := isPathConnected_negativeDipoleFrames hAxesCont hAxesOpen (hOpenB.preimage hAxisCont)
    hPathR hLabCont hNonzero (fun p hp => hAxesFibre p hp.2)
  have hSet : axes ⁻¹' negativeDipoleDirectionFamily R₀ labGradient =
      {x : X | ⟪labGradient (axes x).1, (axes x).2.val⟫_ℝ < 0} := by
    ext x
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro hBodyZero
    have hLabZero : labGradient (axes x).1 = 0 := (hSameZeros (axes x).1).mpr hBodyZero
    have hNeg : ⟪labGradient (axes x).1, (axes x).2.val⟫_ℝ < 0 := h
    rw [hLabZero, inner_zero_left] at hNeg
    exact lt_irrefl _ hNeg
  exact hSet ▸ hPath

end Isomerization
