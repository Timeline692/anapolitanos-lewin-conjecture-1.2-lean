import Isomerization.Coulomb
import Isomerization.Topology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Order.LocalExtr

open MeasureTheory
open scoped BigOperators unitInterval

noncomputable section

namespace Isomerization

/-- Translate the state together with the nuclei. Values at new coordinates
are pulled back by the inverse electron translation. -/
def translateSpinor {n : ℕ} (u : Spatial) (ψ : Spinor n) : Spinor n :=
  fun s x => ψ s (x + fun _ => -u)

theorem mass_translateSpinor {n : ℕ} (u : Spatial) (ψ : Spinor n) :
    mass (translateSpinor u ψ) = mass ψ := by
  unfold mass
  apply Finset.sum_congr rfl
  intro s _
  exact integral_add_right_eq_self (fun x => ‖ψ s x‖ ^ 2) (fun _ => -u)

theorem translateSpinor_testState {n : ℕ} {ψ : Spinor n} (h : testState ψ) (u : Spatial) :
    testState (translateSpinor u ψ) := by
  refine ⟨?_, ?_, (mass_translateSpinor u ψ).trans h.2.2⟩
  · intro p s x
    unfold translateSpinor
    exact h.1 p s (x + fun _ => -u)
  · intro s
    obtain ⟨hSmooth, hSupport⟩ := h.2.1 s
    refine ⟨hSmooth.comp (contDiff_id.add contDiff_const), ?_⟩
    exact hSupport.comp_homeomorph (Homeomorph.addRight (fun _ => -u : Positions n))

theorem translate_neg_translate (m : Molecule) (u : Spatial) (Y : Configuration m) :
    translate m (-u) (translate m u Y) = Y := by
  apply Subtype.ext
  funext i
  change Y.val i + u + -u = Y.val i
  simp

theorem energyForm_translate (m : Molecule) (u : Spatial) (Y : Configuration m)
    (ψ : Spinor m.electrons) :
    energyForm m (translate m u Y) (translateSpinor u ψ) = energyForm m Y ψ := by
  have hp (x : Positions m.electrons) :
      potential m (translate m u Y) x = potential m Y (x + fun _ => -u) := by
    simpa only [translate_neg_translate] using
      (potential_translate m (translate m u Y) x (-u)).symm
  unfold energyForm translateSpinor
  apply Finset.sum_congr rfl
  intro s _
  simp only [fderiv_comp_add_right, hp]
  exact integral_add_right_eq_self
    (fun x => (∑ i, ∑ k, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2) +
      potential m Y x * ‖ψ s x‖ ^ 2) (fun _ => -u)

/-- Invariance of the variational ground energy under common translation. -/
theorem groundEnergy_translate (m : Molecule) (u : Spatial) (Y : Configuration m) :
    groundEnergy m (translate m u Y) = groundEnergy m Y := by
  unfold groundEnergy
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨translateSpinor (-u) ψ, translateSpinor_testState hψ (-u), ?_⟩
    simpa only [translate_neg_translate] using
      energyForm_translate m (-u) (translate m u Y) ψ
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨translateSpinor u ψ, translateSpinor_testState hψ u,
      energyForm_translate m u Y ψ⟩

/-- Joint continuity of the translation action on the collision-free space. -/
theorem continuous_translate {X : Type*} [TopologicalSpace X] {m : Molecule}
    {u : X → Spatial} {Y : X → Configuration m} (hu : Continuous u)
    (hY : Continuous Y) : Continuous (fun x => translate m (u x) (Y x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun x => (Y x).val i + u x)
  exact ((continuous_apply i).comp (continuous_subtype_val.comp hY)).add hu

/-- Place a selected labelled nucleus at the origin. -/
def anchorConfiguration {m : Molecule} (i : Fin m.nuclei) (Y : Configuration m) :
    AnchoredConfiguration m i :=
  ⟨translate m (-Y.val i) Y, by
    change Y.val i + -Y.val i = 0
    exact add_neg_cancel _⟩

theorem continuous_anchorConfiguration {m : Molecule} (i : Fin m.nuclei) :
    Continuous (anchorConfiguration (m := m) i) := by
  apply Continuous.subtype_mk
  exact continuous_translate
    (((continuous_apply i).comp continuous_subtype_val).neg) continuous_id

@[simp] theorem translate_anchorConfiguration {m : Molecule}
    (i : Fin m.nuclei) (Y : Configuration m) :
    translate m (Y.val i) (anchorConfiguration i Y).val = Y :=
  by simpa only [neg_neg] using translate_neg_translate m (-Y.val i) Y

@[simp] theorem groundEnergy_anchorConfiguration {m : Molecule}
    (i : Fin m.nuclei) (Y : Configuration m) :
    groundEnergy m (anchorConfiguration i Y).val = groundEnergy m Y :=
  groundEnergy_translate m (-Y.val i) Y

theorem isLocalMin_anchorConfiguration_iff {m : Molecule} (i : Fin m.nuclei)
    (Y : Configuration m) :
    IsLocalMin (fun q : AnchoredConfiguration m i => groundEnergy m q.val)
      (anchorConfiguration i Y) ↔ IsLocalMin (groundEnergy m) Y := by
  let energy (q : AnchoredConfiguration m i) := groundEnergy m q.val
  change IsLocalMin energy (anchorConfiguration i Y) ↔ _
  constructor
  · intro h
    have hEnergy : energy ∘ anchorConfiguration i = groundEnergy m := by
      funext q
      exact groundEnergy_anchorConfiguration i q
    rw [← hEnergy]
    exact h.comp_continuous (continuous_anchorConfiguration i).continuousAt
  · intro h
    let restore (q : AnchoredConfiguration m i) := translate m (Y.val i) q.val
    have hc : Continuous restore := continuous_translate continuous_const continuous_subtype_val
    have hAt : restore (anchorConfiguration i Y) = Y := translate_anchorConfiguration i Y
    have hEnergy : groundEnergy m ∘ restore = energy := by
      funext q
      exact groundEnergy_translate m _ _
    have h' : IsLocalMin (groundEnergy m) (restore (anchorConfiguration i Y)) := by
      rw [hAt]
      exact h
    rw [← hEnergy]
    exact h'.comp_continuous hc.continuousAt

private def interpolateAnchor (a b : Spatial) (t : I) : Spatial :=
  (1 - (t : ℝ)) • a + (t : ℝ) • b

private theorem continuous_interpolateAnchor (a b : Spatial) :
    Continuous (interpolateAnchor a b) :=
  ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)

/-- Restore the original endpoints by translating along the straight path
traced by the reference nucleus. -/
def restorePath {m : Molecule} {i : Fin m.nuclei} {Y Z : Configuration m}
    (p : Path (anchorConfiguration i Y) (anchorConfiguration i Z)) : Path Y Z where
  toFun t := translate m (interpolateAnchor (Y.val i) (Z.val i) t) (p t).val
  continuous_toFun := continuous_translate (continuous_interpolateAnchor _ _)
    (continuous_subtype_val.comp p.continuous)
  source' := by simp [interpolateAnchor]
  target' := by simp [interpolateAnchor]

theorem pathHeight_restorePath {m : Molecule} {i : Fin m.nuclei}
    {Y Z : Configuration m}
    (p : Path (anchorConfiguration i Y) (anchorConfiguration i Z)) :
    pathHeight (groundEnergy m) (restorePath p) =
      pathHeight (fun q : AnchoredConfiguration m i => groundEnergy m q.val) p := by
  unfold pathHeight
  apply congrArg sSup
  apply congrArg Set.range
  funext t
  exact groundEnergy_translate m _ _

theorem pathHeight_anchorPath {m : Molecule} (i : Fin m.nuclei)
    {Y Z : Configuration m} (p : Path Y Z) :
    pathHeight (fun q : AnchoredConfiguration m i => groundEnergy m q.val)
      (p.map (continuous_anchorConfiguration i)) = pathHeight (groundEnergy m) p := by
  unfold pathHeight
  apply congrArg sSup
  apply congrArg Set.range
  funext t
  exact groundEnergy_anchorConfiguration i (p t)

/-- Anchoring at any labelled nucleus preserves the mountain-pass value. -/
theorem mountainPass_anchorConfiguration {m : Molecule} (i : Fin m.nuclei)
    (Y Z : Configuration m) :
    mountainPass (fun q : AnchoredConfiguration m i => groundEnergy m q.val)
      (anchorConfiguration i Y) (anchorConfiguration i Z) =
      mountainPass (groundEnergy m) Y Z := by
  unfold mountainPass
  apply congrArg sInf
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    exact ⟨restorePath p, pathHeight_restorePath p⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.map (continuous_anchorConfiguration i), pathHeight_anchorPath i p⟩

theorem restore_mountainPass_attainment {m : Molecule} {i : Fin m.nuclei}
    {Y Z : Configuration m} (p : Path (anchorConfiguration i Y) (anchorConfiguration i Z))
    (h : pathHeight (fun q : AnchoredConfiguration m i => groundEnergy m q.val) p =
      mountainPass (fun q : AnchoredConfiguration m i => groundEnergy m q.val)
        (anchorConfiguration i Y) (anchorConfiguration i Z)) :
    pathHeight (groundEnergy m) (restorePath p) = mountainPass (groundEnergy m) Y Z := by
  rw [pathHeight_restorePath, h, mountainPass_anchorConfiguration]

private theorem norm_interpolateAnchor_le (a b : Spatial) (t : I) :
    ‖interpolateAnchor a b t‖ ≤ max ‖a‖ ‖b‖ := by
  have h₁ := sub_nonneg.mpr t.property.2
  have h₂ := t.property.1
  unfold interpolateAnchor
  calc
    _ ≤ ‖(1 - (t : ℝ)) • a‖ + ‖(t : ℝ) • b‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂]
    _ ≤ (1 - (t : ℝ)) * max ‖a‖ ‖b‖ + (t : ℝ) * max ‖a‖ ‖b‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) h₂)
    _ = max ‖a‖ ‖b‖ := by rw [← add_mul, sub_add_cancel, one_mul]

/-- The cost in the position bound is at most the larger norm of the two
endpoint positions of the nucleus used as the anchor. -/
theorem restorePath_position_bound {m : Molecule} {i : Fin m.nuclei}
    {Y Z : Configuration m}
    (p : Path (anchorConfiguration i Y) (anchorConfiguration i Z))
    (t : I) (j : Fin m.nuclei) :
    ‖(restorePath p t).val j‖ ≤
      ‖(p t).val.val j‖ + max ‖Y.val i‖ ‖Z.val i‖ :=
  (norm_add_le _ _).trans (add_le_add_left (norm_interpolateAnchor_le _ _ _) _)

/-- The bounded min–max sequence obtained in anchored coordinates yields
exactly the energy and uniform-position conclusions in the original coordinates. -/
theorem restore_bounded_minmax_sequence {m : Molecule} {i : Fin m.nuclei}
    {Y Z : Configuration m}
    (paths : ℕ → Path (anchorConfiguration i Y) (anchorConfiguration i Z))
    (hminmax : Filter.Tendsto
      (fun n => pathHeight (fun q : AnchoredConfiguration m i => groundEnergy m q.val)
        (paths n)) Filter.atTop
      (nhds (mountainPass (fun q : AnchoredConfiguration m i => groundEnergy m q.val)
        (anchorConfiguration i Y) (anchorConfiguration i Z))))
    {R : ℝ} (hbound : ∀ n t j, ‖(paths n t).val.val j‖ ≤ R) :
    ∃ absolutePaths : ℕ → Path Y Z,
      Filter.Tendsto (fun n => pathHeight (groundEnergy m) (absolutePaths n))
        Filter.atTop (nhds (mountainPass (groundEnergy m) Y Z)) ∧
      ∃ B : ℝ, ∀ n t j, ‖(absolutePaths n t).val j‖ ≤ B := by
  refine ⟨fun n => restorePath (paths n), ?_, R + max ‖Y.val i‖ ‖Z.val i‖, ?_⟩
  · simpa only [pathHeight_restorePath, mountainPass_anchorConfiguration] using hminmax
  · intro n t j
    exact (restorePath_position_bound (paths n) t j).trans
      (add_le_add_right (hbound n t j) _)

end Isomerization
