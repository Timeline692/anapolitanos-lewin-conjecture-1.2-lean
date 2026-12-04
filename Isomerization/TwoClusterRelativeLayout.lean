import Isomerization.RigidTwoClusterLayout

open Metric Set

noncomputable section
namespace Isomerization

/-- Anchor the first centre and use the relative centre as the spatial
position of the second fragment. -/
def twoClusterRelativeCentre (y : Spatial) (a : Bool) : Spatial := if a then y else 0

theorem dist_twoClusterRelativeCentre (y : Spatial) {a b : Bool} (hab : a ≠ b) :
    dist (twoClusterRelativeCentre y a) (twoClusterRelativeCentre y b) = ‖y‖ := by
  cases a <;> cases b <;> simp_all [twoClusterRelativeCentre]

/-- The two fixed labelled shapes have a continuous actual relative-centre
chart outside a sufficiently large sphere. -/
theorem exists_twoClusterRelativeLayout
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m) :
    ∃ L : ℝ, 0 < L ∧ ∃ F : Spatial → Configuration m,
      ContinuousOn F {y | L < ‖y‖} ∧
        ∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (F y) ν a =
          translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a) := by
  obtain ⟨L, hL, Y, hY, hBodies⟩ := exists_twoClusterDirectionalRigidLayout m ν Q
  let O := {y : Spatial | L < ‖y‖}
  have hyPos (y : O) : 0 < ‖y.val‖ := hL.trans y.property
  let direction (y : O) : UnitSpatialSphere :=
    ⟨‖y.val‖⁻¹ • y.val, by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hyPos y).le),
        inv_mul_cancel₀ (hyPos y).ne']⟩
  let param (y : O) : Ici L × (UnitSpatialSphere × (SpatialSO3 × SpatialSO3)) :=
    (⟨‖y.val‖, (show L < ‖y.val‖ from y.property).le⟩, direction y, (1, 1))
  have hDir : Continuous direction :=
    (((continuous_subtype_val.norm).inv₀ (fun y => (hyPos y).ne')).smul
      continuous_subtype_val).subtype_mk _
  have hParam : Continuous param :=
    (continuous_subtype_val.norm.subtype_mk _).prodMk (hDir.prodMk continuous_const)
  let F (y : Spatial) := if hy : y ∈ O then Y (param ⟨y, hy⟩) else base
  have hF (y : O) : F y.val = Y (param y) := dif_pos y.property
  refine ⟨L, hL, F, ?_, ?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    have hEq : O.restrict F = Y ∘ param := funext hF
    rw [hEq]
    exact hY.comp hParam
  · intro y hy a
    let x : O := ⟨y, hy⟩
    rw [hF x, hBodies]
    have hDir' : ‖y‖ • (direction x).val = y := by
      change ‖y‖ • (‖y‖⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ (hL.trans hy).ne', one_smul]
    have hRot (a : Bool) : rotateConfiguration (nuclearFragment m ν a) 1 (Q a) = Q a := by
      apply Subtype.ext
      funext i
      rfl
    cases a <;> simp only [param, twoClusterCentre, twoClusterRelativeCentre, twoClusterRotation,
      Bool.false_eq_true, if_false, if_true, SpatialSO3.toIsometry_one, hRot]
    rw [show ‖x.val‖ • (direction x).val = y from hDir']

/-- Two charts with the same labelled shapes and centre difference agree
up to a global translation. -/
theorem eq_translate_of_twoClusterRelativeLayout
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (Y W : Configuration m) (c : Bool → Spatial) {y : Spatial}
    (hy : y = c true - c false)
    (hY : ∀ a, nuclearFragmentConfiguration m Y ν a =
      translate (nuclearFragment m ν a) (c a) (Q a))
    (hW : ∀ a, nuclearFragmentConfiguration m W ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a)) :
    Y = translate m (c false) W := by
  apply Subtype.ext
  funext i
  let a := ν i
  have hi : i ∈ range (nuclearFragmentEmbedding m ν a) := by rw [nuclearFragmentEmbedding_range]; rfl
  obtain ⟨j, hj⟩ := hi
  have hAt := congrArg (fun V : Configuration (nuclearFragment m ν a) => V.val j) (hY a)
  have hRel := congrArg (fun V : Configuration (nuclearFragment m ν a) => V.val j) (hW a)
  have hCentre : c a = twoClusterRelativeCentre y a + c false := by
    cases a <;> simp only [twoClusterRelativeCentre, Bool.false_eq_true, if_false, if_true,
      zero_add, hy, sub_add_cancel]
  change Y.val i = W.val i + c false
  rw [← hj]
  change Y.val (nuclearFragmentEmbedding m ν a j) = (Q a).val j + c a at hAt
  change W.val (nuclearFragmentEmbedding m ν a j) = (Q a).val j + twoClusterRelativeCentre y a at hRel
  rw [hAt, hRel, hCentre, add_assoc]

end Isomerization
