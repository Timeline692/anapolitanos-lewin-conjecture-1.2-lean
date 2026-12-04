import Isomerization.FragmentRotation
import Isomerization.NuclearReindex
import Isomerization.SpatialSO3AttractiveFrames

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

private def twoClusterNucleusIndex (m : Molecule) (ν : Fin m.nuclei → Bool) :
    (Σ a, Fin (nuclearFragment m ν a).nuclei) ≃ Fin m.nuclei :=
  Equiv.ofBijective (fun x => nuclearFragmentEmbedding m ν x.1 x.2) ⟨by
    rintro ⟨a, j⟩ ⟨b, k⟩ h
    have hab : a = b := (nuclearFragmentEmbedding_label m ν a j).symm.trans
      ((congrArg ν h).trans (nuclearFragmentEmbedding_label m ν b k))
    subst b
    exact congrArg (Sigma.mk a) ((nuclearFragmentEmbedding m ν a).injective h), by
    intro j
    have hj : j ∈ range (nuclearFragmentEmbedding m ν (ν j)) := by
      rw [nuclearFragmentEmbedding_range]
      rfl
    obtain ⟨k, hk⟩ := hj
    exact ⟨⟨ν j, k⟩, hk⟩⟩

/-- The first fragment is centered at the origin and the second at `r • e`. -/
def twoClusterCentre (e : UnitSpatialSphere) (r : ℝ) (a : Bool) : Spatial :=
  if a then r • e.val else 0

/-- The respective labelled orientations of the two fragments. -/
def twoClusterRotation (U : SpatialSO3 × SpatialSO3) (a : Bool) : SpatialSO3 :=
  if a then U.2 else U.1

private def rigidTwoClusterPositions {ι : Type*} (ν : ι → Bool) (d : ι → Spatial)
    (e : UnitSpatialSphere) (r : ℝ) (U : SpatialSO3 × SpatialSO3) (j : ι) : Spatial :=
  twoClusterCentre e r (ν j) + (twoClusterRotation U (ν j)).toIsometry (d j)

private theorem norm_sub_twoClusterCentre (e : UnitSpatialSphere) {r : ℝ} (hr : 0 ≤ r)
    {a b : Bool} (h : a ≠ b) : ‖twoClusterCentre e r a - twoClusterCentre e r b‖ = r := by
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  cases a <;> cases b <;> simp_all [twoClusterCentre, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

set_option maxHeartbeats 500000 in
private theorem injective_rigidTwoClusterPositions {ι : Type*} [Fintype ι]
    (ν : ι → Bool) (d : ι → Spatial) (hOffset : ∀ {j k}, ν j = ν k → d j = d k → j = k)
    (e : UnitSpatialSphere) (r : ℝ) (hr : 2 * (∑ j, ‖d j‖) + 1 ≤ r) (U : SpatialSO3 × SpatialSO3) :
    Function.Injective (rigidTwoClusterPositions ν d e r U) := by
  classical
  let B := ∑ j, ‖d j‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => norm_nonneg (d j)
  have hNorm (j : ι) : ‖d j‖ ≤ B := Finset.single_le_sum (fun k _ => norm_nonneg (d k)) (Finset.mem_univ j)
  let offset (j : ι) := (twoClusterRotation U (ν j)).toIsometry (d j)
  have hOffsetNorm (j : ι) : ‖offset j‖ = ‖d j‖ := (twoClusterRotation U (ν j)).toIsometry.norm_map (d j)
  intro j k h
  by_cases hLabel : ν j = ν k
  · change twoClusterCentre e r (ν j) + (twoClusterRotation U (ν j)).toIsometry (d j) =
      twoClusterCentre e r (ν k) + (twoClusterRotation U (ν k)).toIsometry (d k) at h
    rw [hLabel] at h
    exact hOffset hLabel ((twoClusterRotation U (ν k)).toIsometry.injective (add_left_cancel h))
  · have hDiff : twoClusterCentre e r (ν j) - twoClusterCentre e r (ν k) =
        rigidTwoClusterPositions ν d e r U j - rigidTwoClusterPositions ν d e r U k + (offset k - offset j) := by
      dsimp only [rigidTwoClusterPositions, offset]
      abel
    have hRadius : 2 * B + 1 ≤ r := hr
    have hr₀ : 0 ≤ r := by linarith only [hB, hRadius]
    have hSep := norm_sub_twoClusterCentre e hr₀ hLabel
    rw [hDiff, h, sub_self, zero_add] at hSep
    have hUpper := norm_sub_le (offset k) (offset j)
    rw [hOffsetNorm k, hOffsetNorm j] at hUpper
    linarith only [hRadius, hSep, hUpper, hNorm j, hNorm k]

set_option maxHeartbeats 1000000 in
private theorem continuous_rigidTwoClusterPositions {T ι : Type*} [TopologicalSpace T]
    (ν : ι → Bool) (d : ι → Spatial) {e : T → UnitSpatialSphere} (he : Continuous e)
    {r : T → ℝ} (hr : Continuous r) {U : T → SpatialSO3 × SpatialSO3} (hU : Continuous U) :
    Continuous (fun p => rigidTwoClusterPositions ν d (e p) (r p) (U p)) := by
  apply continuous_pi
  intro j
  have hC : Continuous (fun p : T => twoClusterCentre (e p) (r p) (ν j)) := by
    cases ν j
    · exact continuous_const
    · exact hr.smul (continuous_subtype_val.comp he)
  have hR : Continuous (fun U : SpatialSO3 × SpatialSO3 => twoClusterRotation U (ν j)) := by
    cases ν j
    · exact continuous_fst
    · exact continuous_snd
  have hPair : Continuous (fun p : T => (twoClusterRotation (U p) (ν j), d j)) :=
    (hR.comp hU).prodMk continuous_const
  have hOffset : Continuous (fun p : T => (twoClusterRotation (U p) (ν j)).toIsometry (d j)) := by
    change Continuous ((fun q : SpatialSO3 × Spatial => q.1.toIsometry q.2) ∘
      (fun p : T => (twoClusterRotation (U p) (ν j), d j)))
    exact SpatialSO3.continuous_action.comp hPair
  exact hC.add hOffset

set_option maxHeartbeats 1000000 in
/-- One labelled rigid layout is continuous when the radius, separation
direction and both fragment frames vary. Its collision-free radius threshold
is independent of all three angles. -/
theorem exists_twoClusterDirectionalRigidLayout (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) :
    ∃ L : ℝ, 0 < L ∧ ∃ Y : Ici L × (UnitSpatialSphere × (SpatialSO3 × SpatialSO3)) → Configuration m,
      Continuous Y ∧ ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
        translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
          (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)) := by
  classical
  let I := twoClusterNucleusIndex m ν
  let label (j : Fin m.nuclei) : Bool := (I.symm j).1
  let d (j : Fin m.nuclei) : Spatial := (Z (I.symm j).1).val (I.symm j).2
  have hOffset {j k : Fin m.nuclei} (hLabel : label j = label k) (h : d j = d k) : j = k := by
    obtain ⟨⟨a, j⟩, rfl⟩ := I.surjective j
    obtain ⟨⟨b, k⟩, rfl⟩ := I.surjective k
    change (I.symm (I ⟨a, j⟩)).1 = (I.symm (I ⟨b, k⟩)).1 at hLabel
    rw [I.symm_apply_apply, I.symm_apply_apply] at hLabel
    change a = b at hLabel
    subst b
    change (Z (I.symm (I ⟨a, j⟩)).1).val (I.symm (I ⟨a, j⟩)).2 =
      (Z (I.symm (I ⟨a, k⟩)).1).val (I.symm (I ⟨a, k⟩)).2 at h
    rw [I.symm_apply_apply, I.symm_apply_apply] at h
    exact congrArg (fun u => I ⟨a, u⟩) ((Z a).property h)
  let L := 2 * (∑ j, ‖d j‖) + 1
  have hB : 0 ≤ ∑ j, ‖d j‖ := Finset.sum_nonneg fun j _ => norm_nonneg (d j)
  have hL : 0 < L := by dsimp only [L]; positivity
  let Parameter := Ici L × (UnitSpatialSphere × (SpatialSO3 × SpatialSO3))
  let Y (p : Parameter) : Configuration m :=
    ⟨rigidTwoClusterPositions label d p.2.1 p.1.val p.2.2,
      injective_rigidTwoClusterPositions label d hOffset p.2.1 p.1.val p.1.property p.2.2⟩
  have hRad : Continuous (fun p : Parameter => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hDir : Continuous (fun p : Parameter => p.2.1) := continuous_fst.comp continuous_snd
  have hU : Continuous (fun p : Parameter => p.2.2) := continuous_snd.comp continuous_snd
  have hY : Continuous Y := (continuous_rigidTwoClusterPositions label d hDir hRad hU).subtype_mk _
  refine ⟨L, hL, Y, hY, ?_⟩
  intro p a
  apply Subtype.ext
  funext j
  have hj : I.symm (nuclearFragmentEmbedding m ν a j) = ⟨a, j⟩ := I.symm_apply_apply ⟨a, j⟩
  change rigidTwoClusterPositions label d p.2.1 p.1.val p.2.2 (nuclearFragmentEmbedding m ν a j) =
    (twoClusterRotation p.2.2 a).toIsometry ((Z a).val j) + twoClusterCentre p.2.1 p.1.val a
  dsimp only [rigidTwoClusterPositions, label, d]
  rw [hj, add_comm]

/-- Specialization of the joint rigid layout to a fixed separation direction. -/
theorem exists_twoClusterRigidLayout (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) (e : UnitSpatialSphere) :
    ∃ L : ℝ, 0 < L ∧ ∃ Y : Ici L × (SpatialSO3 × SpatialSO3) → Configuration m,
      Continuous Y ∧ ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
        translate (nuclearFragment m ν a) (twoClusterCentre e p.1.val a)
          (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2 a).toIsometry (Z a)) := by
  obtain ⟨L, hL, W, hW, hProjections⟩ := exists_twoClusterDirectionalRigidLayout m ν Z
  let F (p : Ici L × (SpatialSO3 × SpatialSO3)) := (p.1, (e, p.2))
  have hF : Continuous F := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  exact ⟨L, hL, W ∘ F, hW.comp hF, fun p a => hProjections (F p) a⟩


/-- A simultaneous spatial rotation carries the labelled rigid layout
to the layout with the rotated separation direction and both rotated
frames. The equality is of full nuclear configurations. -/
theorem twoClusterDirectionalRigidLayout_commonRotation
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a)) {L : ℝ}
    (Y : Ici L × (UnitSpatialSphere × (SpatialSO3 × SpatialSO3)) → Configuration m)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)))
    (r : Ici L) (e : UnitSpatialSphere) (U : SpatialSO3 × SpatialSO3) (V : SpatialSO3) :
    Y (r, (SpatialSO3.axis e V, (V * U.1, V * U.2))) =
      rotateConfiguration m V.toIsometry (Y (r, (e, U))) := by
  have hCentre (a : Bool) :
      twoClusterCentre (SpatialSO3.axis e V) r.val a = V.toIsometry (twoClusterCentre e r.val a) := by
    cases a <;> simp [twoClusterCentre, SpatialSO3.axis]
  have hFrame (a : Bool) : twoClusterRotation (V * U.1, V * U.2) a = V * twoClusterRotation U a := by
    cases a <;> rfl
  apply Subtype.ext
  funext n
  obtain ⟨⟨a, j⟩, rfl⟩ := (twoClusterNucleusIndex m ν).surjective n
  let p := (r, (SpatialSO3.axis e V, (V * U.1, V * U.2)))
  let q := (r, (e, U))
  let A := (twoClusterRotation U a).toIsometry
  have hP := congrArg (fun W : Configuration (nuclearFragment m ν a) => W.val j) (hLayout p a)
  have hQ := congrArg (fun W : Configuration (nuclearFragment m ν a) => W.val j) (hLayout q a)
  change (Y p).val (nuclearFragmentEmbedding m ν a j) =
    (twoClusterRotation (V * U.1, V * U.2) a).toIsometry ((Z a).val j) +
      twoClusterCentre (SpatialSO3.axis e V) r.val a at hP
  change (Y q).val (nuclearFragmentEmbedding m ν a j) =
    A ((Z a).val j) + twoClusterCentre e r.val a at hQ
  change (Y p).val (nuclearFragmentEmbedding m ν a j) =
    V.toIsometry ((Y q).val (nuclearFragmentEmbedding m ν a j))
  rw [hP, hQ, map_add, hCentre a, hFrame a, SpatialSO3.toIsometry_mul]
  rfl

end Isomerization
