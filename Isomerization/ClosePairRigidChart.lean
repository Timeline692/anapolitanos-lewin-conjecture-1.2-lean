import Isomerization.ClosePairCompactShapes
import Isomerization.RigidTwoClusterLayout

open Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

/-- The physical rigid chart of an induced close pair agrees with the
actual extracted configuration at identity body frames, after the common
translation of the first centre. -/
theorem exists_closePair_rigidChart (m : Molecule) (ν : Fin m.nuclei → ι)
    {i j : ι} (hij : i ≠ j) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (e : UnitSpatialSphere) :
    let M := nuclearSubset m ν {i, j}
    let σ := nuclearSubsetInsertLabel m ν i {j}
    ∃ (Z : ∀ b, Configuration (nuclearFragment M σ b)) (L : ℝ), 0 < L ∧
      ∃ X : Ici L × (SpatialSO3 × SpatialSO3) → Configuration M, Continuous X ∧
        (∀ p b, nuclearFragmentConfiguration M (X p) σ b =
          translate (nuclearFragment M σ b) (twoClusterCentre e p.1.val b)
            (rotateConfiguration (nuclearFragment M σ b) (twoClusterRotation p.2 b).toIsometry (Z b))) ∧
        ∀ (Y : Configuration m) (c : ι → Spatial) (r : Ici L),
          (∀ a, nuclearFragmentConfiguration m Y ν a =
            translate (nuclearFragment m ν a) (c a) (Q a)) →
          c j - c i = r.val • e.val →
          let W := nuclearSubsetConfiguration m Y ν {i, j}
          W = translate M (c i) (X (r, (1, 1))) ∧
            groundEnergy M W = groundEnergy M (X (r, (1, 1))) := by
  intro M σ
  obtain ⟨reindex, hReindex⟩ := exists_nuclearSubsetPair_reindex m ν hij
  let Z := closePairShapeRestriction m ν i j reindex Q
  obtain ⟨L, hL, X, hX, hBodies⟩ := exists_twoClusterRigidLayout M σ Z e
  refine ⟨Z, L, hL, X, hX, hBodies, ?_⟩
  intro Y c r hShape hRay W
  let p : Ici L × (SpatialSO3 × SpatialSO3) := (r, (1, 1))
  have hRot (b : Bool) :
      rotateConfiguration (nuclearFragment M σ b) (twoClusterRotation p.2 b).toIsometry (Z b) = Z b := by
    apply Subtype.ext
    funext k
    cases b <;> simp only [p, twoClusterRotation, Bool.false_eq_true, if_false, if_true,
      SpatialSO3.toIsometry_one, rotateConfiguration_apply, LinearIsometryEquiv.coe_one, id_eq]
  have hChart (b : Bool) : nuclearFragmentConfiguration M (X p) σ b =
      translate (nuclearFragment M σ b) (twoClusterCentre e r.val b) (Z b) := by
    simpa only [p, hRot b] using hBodies p b
  have hCentres (b : Bool) :
      c (closePairFragmentLabel i j b) = twoClusterCentre e r.val b + c i := by
    cases b
    · simp [closePairFragmentLabel, twoClusterCentre]
    · change c j = r.val • e.val + c i
      rw [← hRay, sub_add_cancel]
  have hEq : W = translate M (c i) (X p) := by
    apply Subtype.ext
    funext k
    let b := σ k
    have hk : k ∈ range (nuclearFragmentEmbedding M σ b) := by
      rw [nuclearFragmentEmbedding_range]
      rfl
    obtain ⟨a, ha⟩ := hk
    have hFine := congrArg (fun V : Configuration (nuclearFragment M σ b) => V.val a)
      (closePairShapeRestriction_layout m ν i j reindex hReindex Q Y c hShape b)
    have hAt := congrArg (fun V : Configuration (nuclearFragment M σ b) => V.val a) (hChart b)
    change W.val (nuclearFragmentEmbedding M σ b a) =
      (Z b).val a + c (closePairFragmentLabel i j b) at hFine
    change (X p).val (nuclearFragmentEmbedding M σ b a) =
      (Z b).val a + twoClusterCentre e r.val b at hAt
    change W.val k = (X p).val k + c i
    rw [← ha, hFine, hAt, hCentres b, add_assoc]
  refine ⟨hEq, ?_⟩
  rw [hEq, groundEnergy_translate]

end Isomerization
