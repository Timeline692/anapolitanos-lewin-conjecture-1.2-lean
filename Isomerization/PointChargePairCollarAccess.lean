import Isomerization.PointChargeRowEnergy
import Isomerization.SignedCoulombPoleAccess
import Isomerization.SpatialOpenPathFiniteRemoval

open Filter Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- Every negative layout can move one charge arbitrarily near an
attractive partner, remaining in the strict negative sector. -/
theorem exists_joinedIn_pointChargePairCollar_of_mem_negativePointChargeSector
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (hx : x ∈ negativePointChargeSector q) :
    ∃ i j, q i * q j < 0 ∧ ∀ R > 0, ∃ z ∈ pointChargePairCollar x i j R,
      JoinedIn (negativePointChargeSector q) x z := by
  classical
  have hxEnergy : pointChargeEnergy q x < 0 := hx.2
  obtain ⟨i, hi⟩ := exists_neg_pointChargeRow_of_pointChargeEnergy_neg q x hxEnergy
  have hqi : q i ≠ 0 := by
    intro h
    simp [pointChargeRow, h] at hi
  let J := {j : ι // j ≠ i ∧ q j ≠ 0}
  let c (j : J) := x j
  let b (j : J) := q i * q j
  let f (y : Spatial) := ∑ j, b j * invDistance y (c j)
  let θ := min (pointChargeRow q x i (x i) / 2)
    (pointChargeRow q x i (x i) - pointChargeEnergy q x / 2)
  let U := (range c)ᶜ ∩ {y | f y < θ}
  have hF (y : Spatial) : pointChargeRow q x i y = f y :=
    pointChargeRow_eq_nonzero_poles q x i y
  have hC : Function.Injective c := fun a b h => Subtype.ext (hx.1 h)
  have hB (j : J) : b j ≠ 0 := mul_ne_zero hqi j.property.2
  have hXi : x i ∉ range c := fun ⟨j, hj⟩ => j.property.1 (hx.1 hj)
  have hθ : θ < 0 := (min_le_left _ _).trans_lt (by linarith only [hi])
  have hE : f (x i) < θ := by
    rw [← hF]
    exact lt_min (by linarith only [hi]) (by linarith only [hxEnergy])
  obtain ⟨j, hj, hClosure⟩ :=
    exists_attractive_pole_in_signedCoulomb_component_closure c b hC hB hXi hθ hE
  refine ⟨i, j, hj, ?_⟩
  intro R hR
  let F := ((Finset.univ : Finset ι).filter (fun j => j ≠ i ∧ q j = 0)).image x
  have hNotF (k : ι) (hk : k = i ∨ q k ≠ 0) : x k ∉ F := by
    intro h
    obtain ⟨l, hl, hEq⟩ := Finset.mem_image.mp h
    obtain rfl := hx.1 hEq
    have hk' := (Finset.mem_filter.mp hl).2
    exact hk.elim hk'.1 (fun h => h hk'.2)
  have hxiF := hNotF i (Or.inl rfl)
  have hxjF : c j ∉ F := hNotF j (Or.inr j.property.2)
  have hFOpen : IsOpen ((F : Set Spatial)ᶜ) := F.finite_toSet.isClosed.isOpen_compl
  let W := ball (c j) R ∩ (F : Set Spatial)ᶜ
  have hW : IsOpen W := isOpen_ball.inter hFOpen
  obtain ⟨y, hyW, hyC⟩ :=
    mem_closure_iff.mp hClosure W hW ⟨mem_ball_self hR, hxjF⟩
  have hOpen : IsOpen U := by
    have hΩ : IsOpen ((range c)ᶜ) := (finite_range c).isClosed.isOpen_compl
    have hf : ContinuousOn f (range c)ᶜ := by
      apply continuousOn_finset_sum
      intro j _
      exact continuousOn_const.mul ((contDiffOn_invDistance_pole (c j)).continuousOn.mono
        fun y hy he => hy ⟨j, (mem_singleton_iff.mp he).symm⟩)
    exact hf.isOpen_inter_preimage hΩ isOpen_Iio
  have hyP : JoinedIn U (x i) y := hyC
  have hyPath := joinedIn_spatial_open_sdiff_finset hOpen hyP F hxiF hyW.2
  have hyU : y ∈ U := hyP.target_mem
  have hyd : 0 < dist y (c j) := dist_pos.mpr (fun h => hyU.1 ⟨j, h.symm⟩)
  have hMaps : MapsTo (Function.update x i) (U \ (F : Set Spatial)) (negativePointChargeSector q) := by
    intro w hw
    have hwE : f w < θ := hw.1.2
    have hNe (a : ι) (ha : a ≠ i) : w ≠ x a := by
      intro h
      by_cases hqa : q a = 0
      · exact hw.2 (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ha, hqa⟩, h.symm⟩)
      · exact hw.1.1 ⟨⟨a, ha, hqa⟩, h.symm⟩
    refine ⟨?_, ?_⟩
    · intro a d h
      by_cases ha : a = i
      · subst a
        by_contra! hd
        rw [Function.update_self, Function.update_of_ne hd.symm] at h
        exact hNe d hd.symm h
      by_cases hd : d = i
      · subst d
        rw [Function.update_of_ne ha, Function.update_self] at h
        exact (hNe a ha h.symm).elim
      rw [Function.update_of_ne ha, Function.update_of_ne hd] at h
      exact hx.1 h
    · rw [pointChargeEnergy_update_eq, hF w]
      have hwBound : f w < pointChargeRow q x i (x i) - pointChargeEnergy q x / 2 :=
        hwE.trans_le (min_le_right _ _)
      linarith only [hxEnergy, hwBound]
  refine ⟨Function.update x i y, ⟨y, ⟨hyd, mem_ball.mp hyW.1⟩, rfl⟩, ?_⟩
  have hSub : Function.update x i '' (U \ (F : Set Spatial)) ⊆ negativePointChargeSector q :=
    hMaps.image_subset
  have hImage := (hyPath.map_continuousOn (continuous_update_spatial_layout x i).continuousOn).mono hSub
  have hxSelf : Function.update x i (x i) = x := Function.update_eq_self_iff.mpr rfl
  simpa only [hxSelf] using hImage

end Isomerization
