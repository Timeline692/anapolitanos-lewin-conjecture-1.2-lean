import Isomerization.Descent
import Isomerization.PointChargePairCollarPaths

open Filter Metric Set

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- Removing a point from an open spatial set preserves the paths between
its surviving endpoints, after replacing any detour through the point. -/
theorem joinedIn_spatial_open_sdiff_singleton {U : Set Spatial} (hU : IsOpen U)
    {a b p : Spatial} (hab : JoinedIn U a b) (ha : a ≠ p) (hb : b ≠ p) :
    JoinedIn (U \ {p}) a b := by
  let V := U \ {p}
  let C := pathComponentIn V a
  let R := closure C ∩ U
  have hV : IsOpen V := hU.sdiff isClosed_singleton
  have haV : a ∈ V := ⟨hab.source_mem, ha⟩
  have haR : a ∈ R := ⟨subset_closure (mem_pathComponentIn_self haV), hab.source_mem⟩
  have hR : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    by_cases hxp : x = p
    · subst x
      obtain ⟨r, hr, hBU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx.2)
      obtain ⟨z, hz, hzC⟩ := mem_closure_iff.mp hx.1 (ball p r) isOpen_ball (mem_ball_self hr)
      have hzV : z ∈ V := pathComponentIn_subset hzC
      have hSub : ball p r \ {p} ⊆ V := fun y hy => ⟨hBU hy.1, hy.2⟩
      refine mem_of_superset (ball_mem_nhds p hr) ?_
      intro y hy
      by_cases hyp : y = p
      · exact hyp ▸ hx
      have hz0 : z ≠ p := hzV.2
      have hLocal : JoinedIn (ball p r \ {p}) z y :=
        ((isPathConnected_spatial_puncturedBall p hr).joinedIn
          z ⟨dist_pos.mpr hz0, mem_ball.mp hz⟩ y ⟨dist_pos.mpr hyp, mem_ball.mp hy⟩).mono
          (fun _ ht => ⟨mem_ball.mpr ht.2, dist_ne_zero.mp ht.1.ne'⟩)
      exact ⟨subset_closure (hzC.trans (hLocal.mono hSub)), hBU hy⟩
    · have hxC : x ∈ C :=
        mem_pathComponentIn_of_mem_closure_of_isOpen hV ⟨hx.2, hxp⟩ hx.1
      exact mem_of_superset ((hV.pathComponentIn a).mem_nhds hxC)
        fun y hy => ⟨subset_closure hy, (pathComponentIn_subset hy : y ∈ V).1⟩
  have hPre : IsPreconnected (pathComponentIn U a) :=
    (isPathConnected_pathComponentIn hab.source_mem).isConnected.isPreconnected
  have hD : pathComponentIn U a ⊆ R :=
    hPre.subset_of_closure_inter_subset hR
      ⟨a, mem_pathComponentIn_self hab.source_mem, haR⟩ fun y hy =>
        ⟨closure_minimal inter_subset_left isClosed_closure hy.1, pathComponentIn_subset hy.2⟩
  exact mem_pathComponentIn_of_mem_closure_of_isOpen hV ⟨hab.target_mem, hb⟩ (hD hab).1

/-- A finite set of removed spatial positions has the same detour property
in an open set. -/
theorem joinedIn_spatial_open_sdiff_finset {U : Set Spatial} (hU : IsOpen U)
    {a b : Spatial} (hab : JoinedIn U a b) (F : Finset Spatial)
    (ha : a ∉ F) (hb : b ∉ F) : JoinedIn (U \ (F : Set Spatial)) a b := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hab
  | @insert p F hp ih =>
    have hA : a ∉ F := fun h => ha (Finset.mem_insert_of_mem h)
    have hB : b ∉ F := fun h => hb (Finset.mem_insert_of_mem h)
    have hAp : a ≠ p := fun h => ha (h ▸ Finset.mem_insert_self p F)
    have hBp : b ≠ p := fun h => hb (h ▸ Finset.mem_insert_self p F)
    have h := joinedIn_spatial_open_sdiff_singleton (hU.sdiff F.finite_toSet.isClosed)
      (ih hA hB) hAp hBp
    apply h.mono
    intro y hy
    exact ⟨hy.1.1, by
      intro hyF
      rcases Finset.mem_insert.mp hyF with rfl | hIn
      · exact hy.2 rfl
      · exact hy.1.2 hIn⟩

end Isomerization
