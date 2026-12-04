import Isomerization.PointChargePairCollarAccess
import Isomerization.PointChargePairCollarTransport

open Set

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The configurations joined inside the negative sector to a negative
collision collar of the indicated ordered edge. -/
def pointChargeAttractiveEdgeComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i j : ι) : Set (ι → Spatial) :=
  {u | ∃ x R, Function.Injective x ∧ 0 < R ∧
    pointChargePairCollar x i j R ⊆ negativePointChargeSector q ∧
    ∃ z ∈ pointChargePairCollar x i j R, JoinedIn (negativePointChargeSector q) u z}

theorem pointChargeAttractiveEdgeComponent_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (i j : ι) :
    pointChargeAttractiveEdgeComponent q i j ⊆ negativePointChargeSector q := by
  rintro u ⟨_, _, _, _, _, _, _, h⟩
  exact h.source_mem

theorem pointChargeAttractiveEdgeComponent_of_joinedIn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℝ} {i j : ι} {u v : ι → Spatial}
    (huv : JoinedIn (negativePointChargeSector q) u v)
    (hv : v ∈ pointChargeAttractiveEdgeComponent q i j) : u ∈ pointChargeAttractiveEdgeComponent q i j := by
  obtain ⟨x, R, hx, hR, hSub, z, hz, hvz⟩ := hv
  exact ⟨x, R, hx, hR, hSub, z, hz, huv.trans hvz⟩

theorem pointChargeAttractiveEdgeComponent_of_mem_collar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℝ} {x u : ι → Spatial} (hx : Function.Injective x) {i j : ι} {R : ℝ} (hR : 0 < R)
    (hSub : pointChargePairCollar x i j R ⊆ negativePointChargeSector q)
    (hu : u ∈ pointChargePairCollar x i j R) : u ∈ pointChargeAttractiveEdgeComponent q i j :=
  ⟨x, R, hx, hR, hSub, u, hu, JoinedIn.refl (hSub hu)⟩

private theorem pointChargePairCollar_mono {ι : Type*} [DecidableEq ι]
    (x : ι → Spatial) (i j : ι) {R T : ℝ} (h : R ≤ T) :
    pointChargePairCollar x i j R ⊆ pointChargePairCollar x i j T := by
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
  exact ⟨z, ⟨hz, hz'.trans_le h⟩, rfl⟩

/-- Within one attractive edge component, any two layouts are joined
in the full negative sector. -/
theorem joinedIn_of_mem_pointChargeAttractiveEdgeComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℝ} {i j : ι} (hQ : q i * q j < 0) {u v : ι → Spatial}
    (hu : u ∈ pointChargeAttractiveEdgeComponent q i j)
    (hv : v ∈ pointChargeAttractiveEdgeComponent q i j) :
    JoinedIn (negativePointChargeSector q) u v := by
  obtain ⟨x, R, hx, hR, hSub, z, hz, huz⟩ := hu
  obtain ⟨y, S, hy, hS, hSub', w, hw, hvw⟩ := hv
  obtain ⟨A, B, hA, hB, hT⟩ := exists_joinedIn_common_attractivePair_collars q q x y hx hy hQ hQ
  obtain ⟨a, ha⟩ : (pointChargePairCollar x i j (min R A)).Nonempty :=
    (isPathConnected_pointChargePairCollar x i j (lt_min hR hA)).isConnected.nonempty
  obtain ⟨b, hb⟩ : (pointChargePairCollar y i j (min S B)).Nonempty :=
    (isPathConnected_pointChargePairCollar y i j (lt_min hS hB)).isConnected.nonempty
  have hza := (isPathConnected_pointChargePairCollar x i j hR).joinedIn z hz a
    (pointChargePairCollar_mono x i j (min_le_left _ _) ha)
  have hbw := (isPathConnected_pointChargePairCollar y i j hS).joinedIn b
    (pointChargePairCollar_mono y i j (min_le_left _ _) hb) w hw
  have hab := hT a (pointChargePairCollar_mono x i j (min_le_right _ _) ha)
    b (pointChargePairCollar_mono y i j (min_le_right _ _) hb)
  exact huz.trans ((hza.mono hSub).trans ((hab.mono inter_subset_left).trans
    ((hbw.mono hSub').trans hvw.symm)))

/-- Intersecting attractive edge components coincide. -/
theorem pointChargeAttractiveEdgeComponent_eq_of_inter_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℝ} {i j k l : ι} (hQ : q i * q j < 0) (hP : q k * q l < 0)
    (h : (pointChargeAttractiveEdgeComponent q i j ∩ pointChargeAttractiveEdgeComponent q k l).Nonempty) :
    pointChargeAttractiveEdgeComponent q i j = pointChargeAttractiveEdgeComponent q k l := by
  obtain ⟨w, hw, hw'⟩ := h
  apply subset_antisymm
  · intro u hu
    exact pointChargeAttractiveEdgeComponent_of_joinedIn
      (joinedIn_of_mem_pointChargeAttractiveEdgeComponent hQ hu hw) hw'
  · intro u hu
    exact pointChargeAttractiveEdgeComponent_of_joinedIn
      (joinedIn_of_mem_pointChargeAttractiveEdgeComponent hP hu hw') hw

/-- The attractive edge components cover the full strict negative sector. -/
theorem exists_mem_pointChargeAttractiveEdgeComponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) {x : ι → Spatial} (hx : x ∈ negativePointChargeSector q) :
    ∃ i j, q i * q j < 0 ∧ x ∈ pointChargeAttractiveEdgeComponent q i j := by
  obtain ⟨i, j, hij, hAccess⟩ :=
    exists_joinedIn_pointChargePairCollar_of_mem_negativePointChargeSector q x hx
  obtain ⟨R, hR, hNear⟩ := exists_pointCharge_pair_puncturedBall_negative q x hx.1 hij
  obtain ⟨z, hz, hPath⟩ := hAccess R hR
  refine ⟨i, j, hij, x, R, hx.1, hR, ?_, z, hz, hPath⟩
  rintro _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
  exact hNear y hy₁ hy₂

end Isomerization
