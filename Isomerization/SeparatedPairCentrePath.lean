import Isomerization.MultiClusterFixedShapeBinding
import Mathlib.Analysis.NormedSpace.Connected

open Metric Set

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The selected pair has distance `d`; every other distinct pair
has distance at least `g * d`. -/
def separatedPairCentreLayouts {ι : Type*} (a b : ι) (d g : ℝ) : Set (ι → Spatial) :=
  {c | dist (c a) (c b) = d ∧ ∀ i j, i ≠ j → (i, j) ≠ (a, b) → (i, j) ≠ (b, a) →
    g * d ≤ dist (c i) (c j)}

private def attachPairCentre {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (v : {k : ι // k ≠ b} → Spatial) (w : Spatial) (i : ι) : Spatial :=
  if h : i ≠ b then v ⟨i, h⟩ else v ⟨a, hab⟩ + w

private theorem attachPairCentre_mem {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    {d g : ℝ} (hd : 0 ≤ d) (v : {k : ι // k ≠ b} → Spatial) (w : Spatial) (hw : ‖w‖ = d)
    (hv : Pairwise fun i j => (g + 1) * d ≤ dist (v i) (v j)) :
    attachPairCentre hab v w ∈ separatedPairCentreLayouts a b d g := by
  have hLeft : attachPairCentre hab v w a = v ⟨a, hab⟩ := dif_pos hab
  have hRight : attachPairCentre hab v w b = v ⟨a, hab⟩ + w := dif_neg (fun h => h rfl)
  have hRightDist : dist (v ⟨a, hab⟩ + w) (v ⟨a, hab⟩) = d := by
    rw [dist_eq_norm, add_sub_cancel_left, hw]
  refine ⟨by rw [hLeft, hRight, dist_comm, hRightDist], ?_⟩
  have hNear (j : ι) (hjb : j ≠ b) (hja : j ≠ a) :
      g * d ≤ dist (v ⟨a, hab⟩ + w) (v ⟨j, hjb⟩) := by
    have hSep := hv (show (⟨a, hab⟩ : {k : ι // k ≠ b}) ≠ ⟨j, hjb⟩ from
      fun h => hja (congrArg Subtype.val h).symm)
    have hTri := dist_triangle (v ⟨a, hab⟩) (v ⟨a, hab⟩ + w) (v ⟨j, hjb⟩)
    rw [show dist (v ⟨a, hab⟩) (v ⟨a, hab⟩ + w) = d from (dist_comm _ _).trans hRightDist] at hTri
    linarith only [hTri, hSep]
  intro i j hij h₁ h₂
  by_cases hi : i = b
  · subst i
    have hja : j ≠ a := fun h => h₂ (by subst j; rfl)
    rw [hRight]
    simpa only [attachPairCentre, dif_pos hij.symm] using hNear j hij.symm hja
  by_cases hj : j = b
  · subst j
    have hia : i ≠ a := fun h => h₁ (by subst i; rfl)
    rw [hRight, dist_comm]
    simpa only [attachPairCentre, dif_pos hi] using hNear i hi hia
  simp only [attachPairCentre, dif_pos hi, dif_pos hj]
  have hSep := hv (show (⟨i, hi⟩ : {k : ι // k ≠ b}) ≠ ⟨j, hj⟩ from
    fun h => hij (congrArg Subtype.val h))
  linarith only [hSep, hd]

/-- There is a single labelled reference with unit pair distance and
any prescribed separation ratio for the other centres. -/
theorem exists_unit_separatedPairCentreLayout {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) (g : ℝ) :
    ∃ c, c ∈ separatedPairCentreLayouts a b 1 g := by
  obtain ⟨v, hv⟩ := exists_pairwise_separated_labelled_centres (ι := {k : ι // k ≠ b}) ((g + 1) * 1)
  let w := SpatialSO3.thirdAxis
  have hw : ‖w.val‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  exact ⟨attachPairCentre hab v w.val, attachPairCentre_mem hab zero_le_one v w.val hw hv⟩

/-- At fixed distance, two sufficiently isolated pair layouts can be
joined while retaining that distance and the slightly smaller
separation ratio. The path allows the pair axis to move freely. -/
theorem joinedIn_separatedPairCentreLayouts {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) {x y : ι → Spatial}
    (hx : x ∈ separatedPairCentreLayouts a b d (g + 1))
    (hy : y ∈ separatedPairCentreLayouts a b d (g + 1)) :
    JoinedIn (separatedPairCentreLayouts a b d g) x y := by
  let J := {k : ι // k ≠ b}
  let v (c : ι → Spatial) (k : J) := c k.val
  let w (c : ι → Spatial) := c b - c a
  have hSep {c : ι → Spatial} (hc : c ∈ separatedPairCentreLayouts a b d (g + 1)) :
      Pairwise fun i j => (g + 1) * d ≤ dist (v c i) (v c j) := by
    intro i j hij
    exact hc.2 i.val j.val (fun h => hij (Subtype.ext h))
      (fun h => j.property (congrArg Prod.snd h)) (fun h => i.property (congrArg Prod.fst h))
  have hS : 0 < (g + 1) * d := mul_pos (by linarith only [hg]) hd
  obtain ⟨p, hp⟩ := joinedIn_pairwise_separated_centres hS (hSep hx) (hSep hy)
  have hSphere {c : ι → Spatial} (hc : c ∈ separatedPairCentreLayouts a b d (g + 1)) :
      w c ∈ sphere (0 : Spatial) d := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖c b - c a‖ = d
    rw [← dist_eq_norm, dist_comm]
    exact hc.1
  have hRank : 1 < Module.rank ℝ Spatial := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ Spatial by rw [finrank_euclideanSpace_fin]; decide)
  obtain ⟨u, hu⟩ := (isPathConnected_sphere hRank (0 : Spatial) hd.le).joinedIn
    (w x) (hSphere hx) (w y) (hSphere hy)
  let f (t : unitInterval) := attachPairCentre hab (p t) (u t)
  have hF : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i ≠ b
    · simpa only [f, attachPairCentre, dif_pos hi] using (continuous_apply ⟨i, hi⟩).comp p.continuous
    · simpa only [f, attachPairCentre, dif_neg hi] using
        ((continuous_apply ⟨a, hab⟩).comp p.continuous).add u.continuous
  have hRec (c : ι → Spatial) : attachPairCentre hab (v c) (w c) = c := by
    funext i
    by_cases hi : i = b
    · subst i
      simp [attachPairCentre, v, w]
    · exact dif_pos hi
  refine ⟨⟨⟨f, hF⟩, ?_, ?_⟩, fun t => attachPairCentre_mem hab hd.le (p t) (u t)
    (mem_sphere_zero_iff_norm.mp (hu t)) (hp t)⟩
  · change attachPairCentre hab (p 0) (u 0) = x
    rw [p.source, u.source, hRec]
  · change attachPairCentre hab (p 1) (u 1) = y
    rw [p.target, u.target, hRec]

/-- Positive dilation scales the pair distance and preserves all the
separation ratios. -/
theorem smul_mem_separatedPairCentreLayouts {ι : Type*} {a b : ι} {d g s : ℝ}
    {c : ι → Spatial} (hs : 0 ≤ s) (hc : c ∈ separatedPairCentreLayouts a b d g) :
    s • c ∈ separatedPairCentreLayouts a b (s * d) g := by
  have hDist (i j : ι) : dist ((s • c) i) ((s • c) j) = s * dist (c i) (c j) := by
    change dist (s • c i) (s • c j) = _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs, dist_eq_norm]
  refine ⟨by rw [hDist, hc.1], fun i j hij h₁ h₂ => ?_⟩
  rw [hDist, mul_left_comm g]
  exact mul_le_mul_of_nonneg_left (hc.2 i j hij h₁ h₂) hs

end Isomerization
