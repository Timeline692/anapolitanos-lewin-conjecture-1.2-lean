import Isomerization.PointChargePairCollarPaths

open Metric Set
open scoped unitInterval

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- A collision-free path on finitely many labels has a uniform
positive minimum separation. -/
theorem exists_uniform_path_layout_separation
    {ι : Type*} [Fintype ι] [Nonempty ι] {x y : ι → Spatial}
    (γ : Path x y) (hγ : ∀ t, Function.Injective (γ t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, Pairwise fun a b => δ ≤ dist (γ t a) (γ t b) := by
  classical
  have hLocal (p : ι × ι) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : I, p.1 ≠ p.2 → δ ≤ dist (γ t p.1) (γ t p.2) := by
    by_cases h : p.1 = p.2
    · exact ⟨1, zero_lt_one, fun _ h' => (h' h).elim⟩
    have hCont : Continuous (fun t : I => dist (γ t p.1) (γ t p.2)) :=
      ((continuous_apply p.1).comp γ.continuous).dist ((continuous_apply p.2).comp γ.continuous)
    obtain ⟨t₀, _, hMin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set I).Nonempty)
      hCont.continuousOn
    exact ⟨dist (γ t₀ p.1) (γ t₀ p.2), dist_pos.mpr (fun he => h (hγ t₀ he)),
      fun t _ => hMin (mem_univ t)⟩
  choose δ hδ hBound using hLocal
  obtain ⟨p, _, hMin⟩ := Finset.exists_min_image (Finset.univ : Finset (ι × ι)) δ Finset.univ_nonempty
  exact ⟨δ p, hδ p, fun t a b hab => (hMin (a, b) (Finset.mem_univ _)).trans (hBound (a, b) t hab)⟩

private theorem dist_pointChargeAxis (x : Spatial) (r : ℝ) (hr : 0 ≤ r) :
    dist (x + r • SpatialSO3.thirdAxis.val) x = r := by
  have hAxis : ‖SpatialSO3.thirdAxis.val‖ = 1 := mem_sphere_zero_iff_norm.mp SpatialSO3.thirdAxis.property
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hAxis, mul_one, Real.norm_of_nonneg hr]

set_option maxHeartbeats 9500000 in
/-- Collars of a fixed pair attractive for both lists belong to a common
path component of the intersection, independently of the other positions. -/
theorem exists_joinedIn_common_attractivePair_collars
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q p : ι → ℝ) (x y : ι → Spatial) (hx : Function.Injective x) (hy : Function.Injective y)
    {i j : ι} (hq : q i * q j < 0) (hp : p i * p j < 0) :
    ∃ R T : ℝ, 0 < R ∧ 0 < T ∧
      ∀ u ∈ pointChargePairCollar x i j R, ∀ v ∈ pointChargePairCollar y i j T,
        JoinedIn (negativePointChargeSector q ∩ negativePointChargeSector p) u v := by
  have hij : i ≠ j := by
    rintro rfl
    exact (mul_self_nonneg _).not_gt hq
  let J := {k : ι // k ≠ i}
  let j' : J := ⟨j, hij.symm⟩
  letI : Nonempty J := ⟨j'⟩
  let x' (k : J) := x k.val
  let y' (k : J) := y k.val
  have hx' : Function.Injective x' := fun _ _ h => Subtype.ext (hx h)
  have hy' : Function.Injective y' := fun _ _ h => Subtype.ext (hy h)
  obtain ⟨γ, hγ⟩ := joinedIn_injective_spatial_layouts x' y' hx' hy'
  obtain ⟨δ, hδ, hSep⟩ := exists_uniform_path_layout_separation γ hγ
  obtain ⟨R, hR, hRx, hRsub⟩ := exists_pointChargePairCollar_in_common_negativeSector q p x hx hq hp
  obtain ⟨T, hT, hTy, hTsub⟩ := exists_pointChargePairCollar_in_common_negativeSector q p y hy hq hp
  let r := min (min R T) (min (pointChargePairRadius q i j δ) (pointChargePairRadius p i j δ)) / 2
  have hmin : 0 < min (min R T) (min (pointChargePairRadius q i j δ) (pointChargePairRadius p i j δ)) :=
    lt_min (lt_min hR hT) (lt_min (pointChargePairRadius_pos q hδ hq) (pointChargePairRadius_pos p hδ hp))
  have hr : 0 < r := half_pos hmin
  have hr' : r < min (min R T) (min (pointChargePairRadius q i j δ) (pointChargePairRadius p i j δ)) :=
    half_lt_self hmin
  have hrR : r < R := (lt_min_iff.mp (lt_min_iff.mp hr').1).1
  have hrT : r < T := (lt_min_iff.mp (lt_min_iff.mp hr').1).2
  have hrq : r < pointChargePairRadius q i j δ := (lt_min_iff.mp (lt_min_iff.mp hr').2).1
  have hrp : r < pointChargePairRadius p i j δ := (lt_min_iff.mp (lt_min_iff.mp hr').2).2
  let G (c : J → Spatial) (k : ι) : Spatial :=
    if h : k = i then c j' + r • SpatialSO3.thirdAxis.val else c ⟨k, h⟩
  have hG : Continuous G := by
    apply continuous_pi
    intro k
    by_cases hk : k = i
    · subst k
      simpa only [G, dif_pos rfl] using
        ((continuous_apply j').add (continuous_const : Continuous (fun _ : J → Spatial => r • SpatialSO3.thirdAxis.val)))
    · simpa only [G, dif_neg hk] using (continuous_apply (⟨k, hk⟩ : J))
  let C : Set (J → Spatial) := {c | Pairwise fun a b => δ ≤ dist (c a) (c b)}
  have hPath : JoinedIn C x' y' := ⟨γ, hSep⟩
  have hMap := hPath.map_continuousOn hG.continuousOn
  have hImage : G '' C ⊆ negativePointChargeSector q ∩ negativePointChargeSector p := by
    rintro _ ⟨c, hc, rfl⟩
    let b (k : ι) : Spatial := if h : k = i then c j' else c ⟨k, h⟩
    have hBase (a d : ι) (ha : a ≠ i) (hd : d ≠ i) (had : a ≠ d) : δ ≤ dist (b a) (b d) := by
      have hne : (⟨a, ha⟩ : J) ≠ ⟨d, hd⟩ := fun h => had (congrArg Subtype.val h)
      simpa only [b, dif_neg ha, dif_neg hd] using hc hne
    let w := b j + r • SpatialSO3.thirdAxis.val
    have hw : dist w (b j) = r := dist_pointChargeAxis _ _ hr.le
    have hEq : G c = Function.update b i w := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [G, w, b, dif_pos rfl, dif_neg hij.symm, Function.update_self, j']
      · simp only [G, b, dif_neg hk, Function.update_of_ne hk]
    rw [hEq]
    exact ⟨pointChargeSector_update_mem_of_pair_separated_others q b hq hδ hBase (hw.symm ▸ hr) (hw.symm ▸ hrq),
      pointChargeSector_update_mem_of_pair_separated_others p b hp hδ hBase (hw.symm ▸ hr) (hw.symm ▸ hrp)⟩
  have hStart : G x' ∈ pointChargePairCollar x i j R := by
    let w := x j + r • SpatialSO3.thirdAxis.val
    have hw : dist w (x j) = r := dist_pointChargeAxis _ _ hr.le
    refine ⟨w, ⟨hw.symm ▸ hr, hw.symm ▸ hrR⟩, ?_⟩
    funext k
    by_cases hk : k = i
    · subst k; simp only [G, w, x', j', Function.update_self, dif_pos rfl]
    · simp only [G, Function.update_of_ne hk, dif_neg hk, x']
  have hEnd : G y' ∈ pointChargePairCollar y i j T := by
    let w := y j + r • SpatialSO3.thirdAxis.val
    have hw : dist w (y j) = r := dist_pointChargeAxis _ _ hr.le
    refine ⟨w, ⟨hw.symm ▸ hr, hw.symm ▸ hrT⟩, ?_⟩
    funext k
    by_cases hk : k = i
    · subst k; simp only [G, w, y', j', Function.update_self, dif_pos rfl]
    · simp only [G, Function.update_of_ne hk, dif_neg hk, y']
  refine ⟨R, T, hR, hT, fun u hu v hv => ?_⟩
  exact ((hRx.joinedIn u hu (G x') hStart).mono hRsub).trans
    ((hMap.mono hImage).trans ((hTy.joinedIn (G y') hEnd v hv).mono hTsub))

end Isomerization
