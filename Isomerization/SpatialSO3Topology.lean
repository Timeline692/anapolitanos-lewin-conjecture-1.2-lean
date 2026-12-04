import Isomerization.SpatialSO3Fibres

open Set Filter

noncomputable section
namespace Isomerization.SpatialSO3

private theorem isPathConnected_product {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsPathConnected s) (ht : IsPathConnected t) :
    IsPathConnected (s ×ˢ t) := by
  obtain ⟨x, hx⟩ := (isPathConnected_iff.mp hs).1
  obtain ⟨y, hy⟩ := (isPathConnected_iff.mp ht).1
  refine isPathConnected_iff.mpr ⟨⟨(x, y), hx, hy⟩, ?_⟩
  intro a ha b hb
  obtain ⟨γ, hγ⟩ := hs.joinedIn a.1 ha.1 b.1 hb.1
  obtain ⟨δ, hδ⟩ := ht.joinedIn a.2 ha.2 b.2 hb.2
  let p : Path a b :=
    { toFun := fun i => (γ i, δ i)
      continuous_toFun := γ.continuous.prodMk δ.continuous
      source' := Prod.ext γ.source δ.source
      target' := Prod.ext γ.target δ.target }
  exact ⟨p, fun i => ⟨hγ i, hδ i⟩⟩

private theorem locPathConnectedSpace_product {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocPathConnectedSpace X] [LocPathConnectedSpace Y] : LocPathConnectedSpace (X × Y) := by
  refine LocPathConnectedSpace.of_bases (ι := Set X × Set Y)
    (p := fun x s => (s.1 ∈ nhds x.1 ∧ IsPathConnected s.1) ∧ (s.2 ∈ nhds x.2 ∧ IsPathConnected s.2))
    (s := fun _ s => s.1 ×ˢ s.2) ?_ ?_
  · rintro ⟨x, y⟩
    rw [nhds_prod_eq]
    exact (path_connected_basis x).prod (path_connected_basis y)
  · intro _ _ h
    exact isPathConnected_product h.1.2 h.2.2

/-- A continuous axis section trivializes the standard axis projection over
its domain, in the topology of the rotation matrices. -/
def thirdAxisLocalProduct (D : Set UnitSpatialSphere) (S : D → SpatialSO3)
    (hS : Continuous S) (hAxis : ∀ b, axis thirdAxis (S b) = b.val) :
    ↥(axis thirdAxis ⁻¹' D) ≃ₜ D × ↥(axis thirdAxis ⁻¹' {thirdAxis}) := by
  let Q := axis thirdAxis ⁻¹' D
  let K := axis thirdAxis ⁻¹' {thirdAxis}
  let coord (A : Q) : D := ⟨axis thirdAxis A.val, A.property⟩
  let split (A : Q) : D × K := (coord A, ⟨(S (coord A))⁻¹ * A.val, by
    change axis thirdAxis ((S (coord A))⁻¹ * A.val) = thirdAxis
    rw [axis_mul]
    change axis (coord A).val (S (coord A))⁻¹ = thirdAxis
    rw [← hAxis (coord A), ← axis_mul, inv_mul_cancel, axis_one]⟩)
  let join (p : D × K) : Q := ⟨S p.1 * p.2.val, by
    change axis thirdAxis (S p.1 * p.2.val) ∈ D
    rw [axis_mul, show axis thirdAxis p.2.val = thirdAxis from p.2.property, hAxis]
    exact p.1.property⟩
  have hCoord : Continuous coord := ((continuous_axis thirdAxis).comp continuous_subtype_val).subtype_mk _
  have hSplit : Continuous split := hCoord.prodMk ((continuous_multiplication.comp
    ((continuous_inverse.comp (hS.comp hCoord)).prodMk continuous_subtype_val)).subtype_mk _)
  have hJoin : Continuous join := (continuous_multiplication.comp
    ((hS.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  refine
    { toFun := split
      invFun := join
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := hSplit
      continuous_invFun := hJoin }
  · intro A
    apply Subtype.ext
    change S (coord A) * ((S (coord A))⁻¹ * A.val) = A.val
    group
  · intro p
    have h₁ : coord (join p) = p.1 := by
      apply Subtype.ext
      change axis thirdAxis (S p.1 * p.2.val) = p.1.val
      rw [axis_mul, show axis thirdAxis p.2.val = thirdAxis from p.2.property, hAxis]
    apply Prod.ext h₁
    apply Subtype.ext
    change (S (coord (join p)))⁻¹ * (S p.1 * p.2.val) = p.2.val
    rw [h₁]
    group

private theorem unitSpatialSphere_locPathConnected : LocPathConnectedSpace UnitSpatialSphere := by
  letI : Fact (Module.finrank ℝ Spatial = 2 + 1) := ⟨by simp [Spatial]⟩
  exact ChartedSpace.locPathConnectedSpace (H := EuclideanSpace ℝ (Fin 2)) (M := UnitSpatialSphere)

private theorem circle_locPathConnected : LocPathConnectedSpace Circle := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by rw [Complex.finrank_real_complex]⟩
  change LocPathConnectedSpace (Metric.sphere (0 : ℂ) 1)
  exact ChartedSpace.locPathConnectedSpace (H := EuclideanSpace ℝ (Fin 1)) (M := Metric.sphere (0 : ℂ) 1)

/-- The local product of a spherical patch and a circle supplies the local
path-connectedness of the concrete rotation group. -/
instance : LocPathConnectedSpace SpatialSO3 := by
  apply locPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro A O hO hAO
  obtain ⟨D, hD, hAt, S, hS, _, hAxis⟩ := exists_axisSection thirdAxis A
  let Q := axis thirdAxis ⁻¹' D
  letI : LocPathConnectedSpace UnitSpatialSphere := unitSpatialSphere_locPathConnected
  letI : LocPathConnectedSpace Circle := circle_locPathConnected
  letI : LocPathConnectedSpace D := hD.locPathConnectedSpace
  letI : LocPathConnectedSpace ↥(axis thirdAxis ⁻¹' {thirdAxis}) :=
    thirdAxisFibreHomeomorph.symm.isOpenEmbedding.locPathConnectedSpace
  letI : LocPathConnectedSpace (D × ↥(axis thirdAxis ⁻¹' {thirdAxis})) := locPathConnectedSpace_product
  letI : LocPathConnectedSpace Q := (thirdAxisLocalProduct D S hS hAxis).isOpenEmbedding.locPathConnectedSpace
  have hQ : IsOpen Q := hD.preimage (continuous_axis thirdAxis)
  let A' : Q := ⟨A, hAt⟩
  let O' : Set Q := Subtype.val ⁻¹' O
  have hO' : IsOpen O' := hO.preimage continuous_subtype_val
  have hImage : IsOpen (Subtype.val '' pathComponentIn O' A') :=
    hQ.isOpenMap_subtype_val _ (hO'.pathComponentIn A')
  have hMember : A ∈ Subtype.val '' pathComponentIn O' A' :=
    ⟨A', mem_pathComponentIn_self hAO, rfl⟩
  refine Filter.mem_of_superset (hImage.mem_nhds hMember) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hy.map continuous_subtype_val).mono (image_preimage_subset _ _)

instance : LocPathConnectedSpace (SpatialSO3 × SpatialSO3) := locPathConnectedSpace_product

instance : LocPathConnectedSpace (UnitSpatialSphere × SpatialSO3) := by
  letI : LocPathConnectedSpace UnitSpatialSphere := unitSpatialSphere_locPathConnected
  exact locPathConnectedSpace_product

end Isomerization.SpatialSO3
