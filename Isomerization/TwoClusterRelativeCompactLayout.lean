import Isomerization.TwoClusterRelativeLayout
import Isomerization.DissociationUpper

open Set

noncomputable section
namespace Isomerization

open private twoClusterNucleusIndex from Isomerization.RigidTwoClusterLayout in
/-- A compact family of internal geometries has a common exterior radius
on which all its fixed-orientation relative-centre charts are defined. -/
theorem exists_uniform_twoClusterRelativeLayout_on_compact
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ Q ∈ K, ∀ _base : Configuration m, ∃ F : Spatial → Configuration m,
      ContinuousOn F {y | L < ‖y‖} ∧
        ∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (F y) ν a =
          translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a) := by
  obtain ⟨B, hB, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let L := 2 * B + 1
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [hB]
  refine ⟨L, hL, ?_⟩
  intro Q hQ base
  let I := twoClusterNucleusIndex m ν
  let label (i : Fin m.nuclei) := (I.symm i).1
  let offset (i : Fin m.nuclei) := (Q (label i)).val (I.symm i).2
  let positions (y : Spatial) (i : Fin m.nuclei) := offset i + twoClusterRelativeCentre y (label i)
  have hOffNorm (i : Fin m.nuclei) : ‖offset i‖ ≤ B := hRadius Q hQ (label i) (I.symm i).2
  have hOffInjective {i j : Fin m.nuclei} (hLabel : label i = label j) (he : offset i = offset j) : i = j := by
    obtain ⟨⟨a, k⟩, rfl⟩ := I.surjective i
    obtain ⟨⟨b, l⟩, rfl⟩ := I.surjective j
    dsimp only [label] at hLabel
    rw [I.symm_apply_apply, I.symm_apply_apply] at hLabel
    change a = b at hLabel
    subst b
    dsimp only [offset, label] at he
    rw [I.symm_apply_apply, I.symm_apply_apply] at he
    exact congrArg (fun u => I ⟨a, u⟩) ((Q a).property he)
  have hInj (y : Spatial) (hy : L < ‖y‖) : Function.Injective (positions y) := by
    intro i j hij
    by_cases hLabel : label i = label j
    · apply hOffInjective hLabel
      exact add_right_cancel (by simpa only [positions, hLabel] using hij)
    · have hDist := dist_twoClusterRelativeCentre y hLabel
      have hDiff : twoClusterRelativeCentre y (label i) - twoClusterRelativeCentre y (label j) =
          positions y i - positions y j + (offset j - offset i) := by dsimp only [positions]; abel
      rw [dist_eq_norm, hDiff, hij, sub_self, zero_add] at hDist
      have hNorm := norm_sub_le (offset j) (offset i)
      dsimp only [L] at hy
      linarith only [hDist, hNorm, hOffNorm i, hOffNorm j, hy]
  let O := {y : Spatial | L < ‖y‖}
  let F (y : Spatial) := if hy : y ∈ O then ⟨positions y, hInj y hy⟩ else base
  have hF (y : O) : F y.val = ⟨positions y.val, hInj y.val y.property⟩ := dif_pos y.property
  refine ⟨F, ?_, ?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    have hCont : Continuous (fun y : O => positions y.val) := by
      apply continuous_pi
      intro i
      cases hLabel : label i
      · simpa only [positions, hLabel, twoClusterRelativeCentre, Bool.false_eq_true, if_false, add_zero]
          using (continuous_const : Continuous fun _ : O => offset i)
      · simpa only [positions, hLabel, twoClusterRelativeCentre, if_true]
          using (continuous_const.add continuous_subtype_val : Continuous fun y : O => offset i + y.val)
    have hEq : O.restrict F = fun y : O => ⟨positions y.val, hInj y.val y.property⟩ := funext hF
    rw [hEq]
    exact hCont.subtype_mk _
  · intro y hy a
    let x : O := ⟨y, hy⟩
    rw [hF x]
    apply Subtype.ext
    funext j
    change positions y (I ⟨a, j⟩) = (Q a).val j + twoClusterRelativeCentre y a
    dsimp only [positions, offset, label]
    rw [I.symm_apply_apply]

end Isomerization
