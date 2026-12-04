import Isomerization.MultiClusterBoundaryMerge
import Isomerization.OptimalAllocationChargeCases
import Isomerization.GroundMixedNeutralRayBinding
import Isomerization.TwoClusterIonicBoundary
import Isomerization.CoulombSubcriticalBoundaryPatch
import Isomerization.MultiClusterPhysicalShellEntry

open Filter Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- Any finite family of labels can be placed at a prescribed minimum separation. -/
theorem exists_pairwise_separated_labelled_centres (R : ℝ) :
    ∃ c : ι → Spatial, Pairwise fun a b => R ≤ dist (c a) (c b) := by
  let e := Fintype.equivFin ι
  let s := max R 0
  let v := SpatialSO3.thirdAxis.val
  have hv : ‖v‖ = 1 := by
    simpa only [v, mem_sphere, dist_zero_right] using SpatialSO3.thirdAxis.property
  have hs : 0 ≤ s := le_max_right _ _
  refine ⟨fun a => (s * ((e a).val : ℝ)) • v, ?_⟩
  intro a b hab
  have hvab : (e a).val ≠ (e b).val := fun h => hab (e.injective (Fin.ext h))
  have hAbs : 1 ≤ |((e a).val : ℝ) - (e b).val| := by
    rcases lt_or_gt_of_ne hvab with h | h
    · have hn : (e a).val + 1 ≤ (e b).val := Nat.succ_le_of_lt h
      have h' : ((e a).val : ℝ) + 1 ≤ (e b).val := by exact_mod_cast hn
      rw [abs_of_nonpos (by linarith only [h'])]
      linarith only [h']
    · have hn : (e b).val + 1 ≤ (e a).val := Nat.succ_le_of_lt h
      have h' : ((e b).val : ℝ) + 1 ≤ (e a).val := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith only [h'])]
      linarith only [h']
  rw [dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs,
    ← mul_sub, abs_mul, abs_of_nonneg hs]
  exact (le_max_left _ _).trans (le_mul_of_one_le_right hs hAbs)

open private subcriticalNuclearIndex from Isomerization.CoulombSubcriticalBoundaryPatch in
/-- Install arbitrary fixed collision-free fragment shapes at all sufficiently
separated labelled centres, with the positions prescribed by the shapes. -/
theorem exists_labelled_fixedShape_layout
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    ∃ R : ℝ, 0 < R ∧ ∀ c : ι → Spatial,
      (Pairwise fun a b => R ≤ dist (c a) (c b)) →
      ∃ Y : Configuration m, (Y, c) ∈ fixedShapeCentreLayouts m ν Q := by
  let e := subcriticalNuclearIndex m ν
  let d (j : Fin m.nuclei) := (Q (e.symm j).1).val (e.symm j).2
  have hd (a : ι) (j : Fin (nuclearFragment m ν a).nuclei) :
      d (nuclearFragmentEmbedding m ν a j) = (Q a).val j := by
    change (Q (e.symm (e ⟨a, j⟩)).1).val (e.symm (e ⟨a, j⟩)).2 = _
    rw [e.symm_apply_apply]
  obtain ⟨B, hB, hBound⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν)
    (isCompact_singleton (x := Q))
  have hNorm (j : Fin m.nuclei) : ‖d j‖ ≤ B := by
    obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective j
    change ‖d (nuclearFragmentEmbedding m ν a k)‖ ≤ B
    rw [hd a k]
    exact hBound Q (mem_singleton _) a k
  refine ⟨2 * B + 1, by linarith only [hB], fun c hc => ?_⟩
  let p (j : Fin m.nuclei) := d j + c (ν j)
  have hInj : Function.Injective p := by
    intro j k hjk
    by_cases hLabel : ν j = ν k
    · have hj : j ∈ range (nuclearFragmentEmbedding m ν (ν j)) := by
        rw [nuclearFragmentEmbedding_range]
        rfl
      have hk : k ∈ range (nuclearFragmentEmbedding m ν (ν j)) := by
        rw [nuclearFragmentEmbedding_range]
        exact hLabel.symm
      obtain ⟨j₁, hj₁⟩ := hj
      obtain ⟨k₁, hk₁⟩ := hk
      have hSame : d j = d k := add_right_cancel (by simpa only [p, hLabel] using hjk)
      have hEq : (Q (ν j)).val j₁ = (Q (ν j)).val k₁ := by
        rw [← hd, ← hd, hj₁, hk₁]
        exact hSame
      exact hj₁.symm.trans ((congrArg (nuclearFragmentEmbedding m ν (ν j))
        ((Q (ν j)).property hEq)).trans hk₁)
    · have hTri := dist_triangle (c (ν j)) (p j) (c (ν k))
      have hLeft : dist (c (ν j)) (p j) = ‖d j‖ := by
        rw [dist_comm, dist_eq_norm]
        simp only [p, add_sub_cancel_right]
      have hRight : dist (p k) (c (ν k)) = ‖d k‖ := by
        rw [dist_eq_norm]
        simp only [p, add_sub_cancel_right]
      rw [← hjk] at hRight
      exact False.elim (by linarith only [hc hLabel, hTri, hLeft, hRight, hNorm j, hNorm k])
  refine ⟨⟨p, hInj⟩, fun a => ?_⟩
  apply Subtype.ext
  funext j
  change d (nuclearFragmentEmbedding m ν a j) + c (ν (nuclearFragmentEmbedding m ν a j)) =
    (Q a).val j + c a
  rw [hd a j, nuclearFragmentEmbedding_label m ν a j]

/-- Realize a prescribed separation vector between two distinguished labels
while placing the other fixed shapes far away. -/
theorem exists_labelled_fixedShape_pairRay_layout
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b) :
    ∃ R : ℝ, 0 < R ∧ ∀ d : Spatial, R ≤ ‖d‖ →
      ∃ (Y : Configuration m) (c : ι → Spatial),
        c b - c a = d ∧ (Pairwise fun j k => R ≤ dist (c j) (c k)) ∧
        (Y, c) ∈ fixedShapeCentreLayouts m ν Q := by
  classical
  obtain ⟨R, hR, hLayout⟩ := exists_labelled_fixedShape_layout m ν Q
  refine ⟨R, hR, fun d hd => ?_⟩
  obtain ⟨v, hv⟩ := exists_pairwise_separated_labelled_centres (ι := ι) (R + ‖d‖)
  let c (k : ι) := if k = b then v a + d else v k
  have hDisplacement : c b - c a = d := by simp [c, hab]
  have hB (k : ι) (hk : k ≠ b) : R ≤ dist (c k) (c b) := by
    by_cases hka : k = a
    · subst k
      rw [dist_comm, dist_eq_norm, hDisplacement]
      exact hd
    · have hOld : R + ‖d‖ ≤ dist (v k) (v a) := hv hka
      have hTriangle := dist_triangle (v k) (v a + d) (v a)
      have hMove : dist (v a + d) (v a) = ‖d‖ := by rw [dist_eq_norm, add_sub_cancel_left]
      simp only [c, if_neg hk, if_pos rfl]
      linarith only [hOld, hTriangle, hMove]
  have hSep : Pairwise fun j k => R ≤ dist (c j) (c k) := by
    intro j k hjk
    by_cases hj : j = b
    · subst j
      rw [dist_comm]
      exact hB k hjk.symm
    · by_cases hk : k = b
      · subst k
        exact hB j hj
      · simp only [c, if_neg hj, if_neg hk]
        exact (le_add_of_nonneg_right (norm_nonneg d)).trans (hv hjk)
  obtain ⟨Y, hY⟩ := hLayout c hSep
  exact ⟨Y, c, hDisplacement, hSep, hY⟩

open private pairSpectatorRepresentative pairSpectatorRepresentative_injective
  nuclearFragmentConfiguration_pairSpectator_translate from Isomerization.MultiClusterBoundaryMerge in
set_option maxHeartbeats 5000000 in
/-- A bound pair in an optimal occupation yields strict binding of the full
molecule with all fine-cluster centres beyond any specified separation. -/
theorem exists_labelled_fixedShape_binding_of_pairBinding [DecidableEq ι] [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ k, Configuration (nuclearFragment m ν k))
    (a b : ι) (hab : a ≠ b)
    (q : ElectronAllocation ι m.electrons)
    (hOpt : (∑ k, fragmentGroundEnergy (nuclearFragment m ν k) (Q k) (q.val k)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (hBind : ∀ L : ℝ, ∃ (Y : Configuration m) (c : ι → Spatial),
      L ≤ dist (c a) (c b) ∧ (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧
      fragmentGroundEnergy (nuclearSubset m ν {a, b})
          (nuclearSubsetConfiguration m Y ν {a, b}) (q.val a + q.val b) <
        fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a) +
        fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (q.val b)) :
    ∀ L : ℝ, ∃ (Y : Configuration m) (c : ι → Spatial),
      (Pairwise fun j k => L ≤ dist (c j) (c k)) ∧ (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧
      groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  let g := pairSpectatorLabel a b
  let rep := pairSpectatorRepresentative a b
  let μ := g ∘ ν
  let D := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  let E (k : ι) := fragmentGroundEnergy (nuclearFragment m ν k) (Q k) (q.val k)
  change (∑ k, E k) = D at hOpt
  obtain ⟨R, _, hLayout₀⟩ := exists_labelled_fixedShape_layout m ν Q
  let Centers := {c : ι → Spatial // Pairwise fun j k => R ≤ dist (c j) (c k)}
  choose layout hLayout using fun c : Centers => hLayout₀ c.val c.property
  have hRep {k : ι} (hk : k ≠ b) : rep (g k) = k := by
    by_cases ha : k = a
    · subst k
      simp [rep, g, pairSpectatorLabel, pairSpectatorRepresentative]
    · simp [rep, g, pairSpectatorLabel, pairSpectatorRepresentative, ha, hk]
  have hRepB : rep (g b) = a := by
    simp [rep, g, pairSpectatorLabel, pairSpectatorRepresentative]
  have hPairGeom (L : ℝ) :
      ∃ s : Centers, (Pairwise fun j k => L ≤ dist (s.val j) (s.val k)) ∧
        groundEnergy m (layout s) < D := by
    let J := max R L
    obtain ⟨Y₀, c₀, hPairDist, hY₀, hBind₀⟩ := hBind J
    change fragmentGroundEnergy (nuclearSubset m ν {a, b})
      (nuclearSubsetConfiguration m Y₀ ν {a, b}) (q.val a + q.val b) < E a + E b at hBind₀
    let Δ := c₀ b - c₀ a
    let coarse (v : ι → Spatial) (k : PairSpectatorIndex a b) := v (rep k)
    let fine (v : ι → Spatial) (k : ι) := if k = b then v a + Δ else v k
    have hRel (v : ι → Spatial) (k : ι) :
        fine v k - coarse v (g k) = c₀ k - coarse c₀ (g k) := by
      by_cases hk : k = b
      · subst k
        simp [fine, coarse, hRepB, Δ]
      · simp [fine, coarse, hRep hk, hk]
    have hShift (v : ι → Spatial) (k : ι) : dist (fine v k) (coarse v (g k)) ≤ ‖Δ‖ := by
      rw [dist_eq_norm, hRel]
      by_cases hk : k = b
      · subst k
        simp [coarse, hRepB, Δ]
      · simp [coarse, hRep hk]
    have hDistPair (v : ι → Spatial) : dist (fine v a) (fine v b) = dist (c₀ a) (c₀ b) := by
      rw [dist_comm (fine v a), dist_comm (c₀ a), dist_eq_norm, dist_eq_norm]
      simp [fine, hab, Δ]
    let B := clusterOccupationThreshold m Y₀ μ (electronAllocationPushforward g q)
    have hB : B < D := by
      have hSum := Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset ι)) (f := E)
      rw [Finset.sum_pair hab, hOpt] at hSum
      dsimp only [B, μ, g]
      rw [clusterOccupationThreshold_pairSpectator m Y₀ ν hab q]
      have hSpectator : (∑ k ∈ Finset.univ \ ({a, b} : Finset ι),
          fragmentGroundEnergy (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y₀ ν k) (q.val k)) =
          ∑ k ∈ Finset.univ \ ({a, b} : Finset ι), E k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hY₀ k, fragmentGroundEnergy_translate]
      rw [hSpectator]
      calc
        _ < E a + E b + ∑ k ∈ Finset.univ \ ({a, b} : Finset ι), E k := add_lt_add_right hBind₀ _
        _ = D := (add_comm _ _).trans hSum
    let ε := (D - B) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hB)
    let Z (k : PairSpectatorIndex a b) := translate (nuclearFragment m μ k) (-coarse c₀ k)
      (nuclearFragmentConfiguration m Y₀ μ k)
    have hThreshold : fragmentThreshold (nuclearFragment m μ) Z m.electrons ≤ B := by
      refine (dissociationThreshold_le_allocation _ _ (electronAllocationPushforward g q)).trans_eq ?_
      unfold B clusterOccupationThreshold
      apply Finset.sum_congr rfl
      intro k _
      exact fragmentGroundEnergy_translate (nuclearFragment m μ k) (nuclearFragmentConfiguration m Y₀ μ k)
        (-coarse c₀ k) _
    obtain ⟨T, _, hUpper⟩ :=
      fragmentGroundEnergy_le_clusterThreshold_at_separation m μ m.electrons Z hε
    obtain ⟨v, hn⟩ := exists_pairwise_separated_labelled_centres (ι := ι) (max T (J + 2 * ‖Δ‖))
    have hCoarse (k l : PairSpectatorIndex a b) (hkl : k ≠ l) :
        max T (J + 2 * ‖Δ‖) ≤ dist (coarse v k) (coarse v l) :=
      hn (fun h => hkl (pairSpectatorRepresentative_injective a b h))
    have hFine : Pairwise fun k l => J ≤ dist (fine v k) (fine v l) := by
      intro k l hkl
      by_cases hGroup : g k = g l
      · have hk : g k = none := by
          cases h : g k with
          | none => rfl
          | some s =>
            have hk := (pairSpectatorLabel_eq_some k s).mp h
            have hl := (pairSpectatorLabel_eq_some l s).mp (hGroup.symm.trans h)
            exact (hkl (hk.trans hl.symm)).elim
        have hl : g l = none := hGroup.symm.trans hk
        rcases Finset.mem_insert.mp ((pairSpectatorLabel_eq_none a b k).mp hk) with hka | hkb
        · subst k
          have h : l = b := Finset.mem_singleton.mp
            ((Finset.mem_insert.mp ((pairSpectatorLabel_eq_none a b l).mp hl)).resolve_left
              (fun he => hkl he.symm))
          subst l
          rw [hDistPair]
          exact hPairDist
        · have h : k = b := Finset.mem_singleton.mp hkb
          subst k
          have h : l = a := (Finset.mem_insert.mp ((pairSpectatorLabel_eq_none a b l).mp hl)).resolve_right
            (fun he => hkl (Finset.mem_singleton.mp he).symm)
          subst l
          rw [dist_comm, hDistPair]
          exact hPairDist
      · have hCoarse₀ := (le_max_right T (J + 2 * ‖Δ‖)).trans (hCoarse (g k) (g l) hGroup)
        have hTriangle := dist_triangle4 (coarse v (g k)) (fine v k) (fine v l) (coarse v (g l))
        rw [dist_comm (coarse v (g k)) (fine v k)] at hTriangle
        linarith only [hCoarse₀, hTriangle, hShift v k, hShift v l]
    let s : Centers := ⟨fine v, fun _ _ hkl => (le_max_left R L).trans (hFine hkl)⟩
    have hCoarseShapes (k : PairSpectatorIndex a b) :
        nuclearFragmentConfiguration m (layout s) μ k =
          translate (nuclearFragment m μ k) (coarse v k) (Z k) :=
      nuclearFragmentConfiguration_pairSpectator_translate m ν Q (layout s) Y₀
        (fine v) c₀ (coarse v) (coarse c₀) (hLayout s) hY₀ (hRel v) k
    have hEnergy := hUpper (layout s) (coarse v) hCoarseShapes
      (fun k l hkl => (le_max_left _ _).trans (hCoarse k l hkl))
    refine ⟨s, fun _ _ hkl => (le_max_right R L).trans (hFine hkl), ?_⟩
    rw [fragmentGroundEnergy_neutral] at hEnergy
    change groundEnergy m (layout s) ≤ fragmentThreshold (nuclearFragment m μ) Z m.electrons +
      (D - B) / 2 at hEnergy
    linarith only [hEnergy, hThreshold, hB]
  intro L
  obtain ⟨s, hs, hE⟩ := hPairGeom L
  exact ⟨layout s, s.val, hs, hLayout s, hE⟩

set_option maxHeartbeats 3000000 in
/-- A strict binding of a pair at unbounded pair distances in an attaining
fine allocation gives strict realizations of the original boundary point.
The other clusters may be separated as far as the margin of each pair
trial requires. All fine nuclear labels and shapes are preserved. -/
theorem exists_labelled_fixedShape_binding_of_inducedPair_rayBinding [DecidableEq ι] [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ k, Configuration (nuclearFragment m ν k))
    (a b : ι) (hab : a ≠ b)
    (q : ElectronAllocation ι m.electrons)
    (hOpt : (∑ k, fragmentGroundEnergy (nuclearFragment m ν k) (Q k) (q.val k)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (hBind :
      let M := nuclearSubset m ν {a, b}
      let σ := nuclearSubsetInsertLabel m ν a {b}
      ∃ ρ : ∀ u : Bool, Fin (nuclearFragment M σ u).nuclei ≃
          Fin (nuclearFragment m ν (closePairFragmentLabel a b u)).nuclei,
        (∀ u j, nuclearFragmentEmbedding m ν (closePairFragmentLabel a b u) (ρ u j) =
          nuclearSubsetInsertEmbedding m ν a {b} u j) ∧
        let Z := closePairShapeRestriction m ν a b ρ Q
        ∃ (e : {e : Spatial // ‖e‖ = 1}) (R : ℝ),
          ∀ (W : Configuration M) (c : Bool → Spatial) (r : ℝ), R ≤ r →
            c true - c false = r • e.val →
            nuclearFragmentConfiguration M W σ false =
              translate (nuclearFragment M σ false) (c false) (Z false) →
            nuclearFragmentConfiguration M W σ true =
              translate (nuclearFragment M σ true) (c true) (Z true) →
            fragmentGroundEnergy M W (q.val a + q.val b) <
              fragmentGroundEnergy (nuclearFragment M σ false) (Z false) (q.val a) +
              fragmentGroundEnergy (nuclearFragment M σ true) (Z true) (q.val b)) :
    ∀ L : ℝ, ∃ (Y : Configuration m) (c : ι → Spatial),
      (Pairwise fun j k => L ≤ dist (c j) (c k)) ∧ (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧
      groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  obtain ⟨ρ, hρ, e, R, hRay⟩ := hBind
  let M := nuclearSubset m ν {a, b}
  let σ := nuclearSubsetInsertLabel m ν a {b}
  let Z := closePairShapeRestriction m ν a b ρ Q
  have hEnergy (u : Bool) (k : ℕ) : fragmentGroundEnergy (nuclearFragment M σ u) (Z u) k =
      fragmentGroundEnergy (nuclearFragment m ν (closePairFragmentLabel a b u))
        (Q (closePairFragmentLabel a b u)) k :=
    (fragmentGroundEnergy_reindex_nuclei (nuclearFragment M σ u)
      (nuclearFragment m ν (closePairFragmentLabel a b u)) (Z u) (Q (closePairFragmentLabel a b u))
      (ρ u) (fun j => congrArg m.charge (hρ u j)) (fun _ => rfl) k).symm
  apply exists_labelled_fixedShape_binding_of_pairBinding m ν Q a b hab q hOpt
  obtain ⟨T, hT, hLayout⟩ := exists_labelled_fixedShape_pairRay_layout m ν Q hab
  intro L
  let r := max T (max R L)
  have hr : 0 < r := hT.trans_le (le_max_left _ _)
  have hNorm : ‖r • e.val‖ = r := by rw [norm_smul, e.property, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  obtain ⟨Y, c, hDisplacement, _, hShape⟩ := hLayout (r • e.val) (by rw [hNorm]; exact le_max_left _ _)
  let W := nuclearSubsetConfiguration m Y ν {a, b}
  let C (u : Bool) := c (closePairFragmentLabel a b u)
  have hDist : dist (c a) (c b) = r := by rw [dist_comm, dist_eq_norm, hDisplacement, hNorm]
  refine ⟨Y, c, ?_, hShape, ?_⟩
  · exact ((le_max_right R L).trans (le_max_right T (max R L))).trans_eq hDist.symm
  · have hPair := hRay W C r ((le_max_left R L).trans (le_max_right T (max R L)))
      hDisplacement (closePairShapeRestriction_layout m ν a b ρ hρ Q Y c hShape false)
      (closePairShapeRestriction_layout m ν a b ρ hρ Q Y c hShape true)
    change fragmentGroundEnergy M W (q.val a + q.val b) <
      fragmentGroundEnergy (nuclearFragment M σ false) (Z false) (q.val a) +
      fragmentGroundEnergy (nuclearFragment M σ true) (Z true) (q.val b) at hPair
    simpa only [hEnergy, closePairFragmentLabel] using hPair

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9500000 in
/-- A strictly neutral optimal allocation binds at arbitrary fine-cluster
separation by binding any pair and then placing the remaining clusters. -/
theorem exists_labelled_fixedShape_binding_of_strictlyNeutral [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (a b : ι) (hab : a ≠ b)
    (hStrict : ∀ p : ElectronAllocation ι m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (nuclearFragment m ν d).electrons) <
        ∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (p.val d)) :
    ∀ L : ℝ, ∃ (Y : Configuration m) (c : ι → Spatial),
      (Pairwise fun j k => L ≤ dist (c j) (c k)) ∧ (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧
      groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  classical
  let q := neutralFragmentAllocation m ν
  let M := nuclearSubset m ν {a, b}
  let σ := nuclearSubsetInsertLabel m ν a {b}
  have hOpt := dissociationThreshold_eq_of_strict_allocation
    (fun d k => fragmentGroundEnergy (nuclearFragment m ν d) (Q d) k) m.electrons q hStrict
  apply exists_labelled_fixedShape_binding_of_inducedPair_rayBinding m ν Q a b hab q hOpt
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hab
  let Z := closePairShapeRestriction m ν a b ρ Q
  have hNuc (u : Bool) : 0 < (nuclearFragment M σ u).nuclei := by
    have hCard := Fintype.card_congr (ρ u)
    simp only [Fintype.card_fin] at hCard
    rw [hCard]
    let d := closePairFragmentLabel a b u
    obtain ⟨j, hj⟩ := hν d
    exact Finset.card_pos.mpr ⟨j, (mem_nuclearFragmentIndices _ _ _ _).mpr hj⟩
  have hNeutral := closePairShapeRestriction_strictNeutral_of_full m ν Q hab hStrict ρ hρ
  obtain ⟨e, R, _, hBinding⟩ := exists_groundEnergy_lt_neutralFragmentSum_on_unrotated_ray
    M σ Z (hNuc false) (hNuc true) hNeutral
  refine ⟨ρ, hρ, e, R, fun W c r hr hSep hY₁ hY₂ => ?_⟩
  have hCharge (u : Bool) : (nuclearFragment M σ u).electrons =
      q.val (closePairFragmentLabel a b u) :=
    (electrons_reindex_nuclei _ _ (ρ u) (fun j => congrArg m.charge (hρ u j))).symm
  have hCount : M.electrons = q.val a + q.val b := nuclearSubsetPair_electrons_eq m ν hab
  have hBind := hBinding W c r hr hSep (fun u => by
    cases u
    · exact hY₁
    · exact hY₂)
  rw [← hCount, fragmentGroundEnergy_neutral]
  simpa only [Fintype.sum_bool, hCharge, closePairFragmentLabel, add_comm] using hBind

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
/-- An oppositely charged pair in an optimal allocation supplies an
arbitrarily separated, strictly bound layout of the full molecule. -/
theorem exists_labelled_fixedShape_binding_of_oppositeCharges [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ d, Configuration (nuclearFragment m ν d))
    (q : ElectronAllocation ι m.electrons)
    (hOpt : (∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (q.val d)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (a b : ι) (ha : q.val a < (nuclearFragment m ν a).electrons)
    (hb : (nuclearFragment m ν b).electrons < q.val b) :
    ∀ L : ℝ, ∃ (Y : Configuration m) (c : ι → Spatial),
      (Pairwise fun j k => L ≤ dist (c j) (c k)) ∧ (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧
      groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  classical
  have hab : a ≠ b := by
    intro h
    subst b
    exact (lt_asymm ha) hb
  let M := nuclearSubset m ν {a, b}
  let σ := nuclearSubsetInsertLabel m ν a {b}
  apply exists_labelled_fixedShape_binding_of_inducedPair_rayBinding m ν Q a b hab q hOpt
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hab
  let Z := closePairShapeRestriction m ν a b ρ Q
  let n := q.val a + q.val b
  let S : Finset (Fin n) := Finset.univ.map
    (Fin.castLEEmb (show q.val a ≤ n from Nat.le_add_right _ _))
  have hS₁ : S.card = q.val a := by simp [S]
  have hS₂ : n - S.card = q.val b := by rw [hS₁]; simp [n]
  have hCharge (u : Bool) : (nuclearFragment M σ u).electrons =
      (nuclearFragment m ν (closePairFragmentLabel a b u)).electrons :=
    (electrons_reindex_nuclei _ _ (ρ u) (fun j => congrArg m.charge (hρ u j))).symm
  have hEnergy (u : Bool) (k : ℕ) :
      fragmentGroundEnergy (nuclearFragment M σ u) (Z u) k =
        fragmentGroundEnergy (nuclearFragment m ν (closePairFragmentLabel a b u))
          (Q (closePairFragmentLabel a b u)) k :=
    (fragmentGroundEnergy_reindex_nuclei _ _ (Z u) (Q (closePairFragmentLabel a b u)) (ρ u)
      (fun j => congrArg m.charge (hρ u j)) (fun _ => rfl) k).symm
  have hAttractive : (((nuclearFragment M σ false).electrons : ℝ) - S.card) *
      (((nuclearFragment M σ true).electrons : ℝ) - (n - S.card : ℕ)) < 0 := by
    rw [hS₂, hS₁, hCharge false, hCharge true]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (by exact_mod_cast ha)) (sub_neg.mpr (by exact_mod_cast hb))
  have hTotal : m.electrons ≤ ∑ d, (nuclearFragment m ν d).electrons :=
    (sum_nuclearFragment_electrons m ν).symm.le
  have hBound (u : Bool) : FragmentBindingCondition (nuclearFragment M σ u) (Z u)
      (q.val (closePairFragmentLabel a b u)) := by
    intro hk
    rw [hEnergy, hEnergy]
    exact fragmentGroundEnergy_occupied_binding_of_optimalAllocation
      (nuclearFragment m ν) Q hTotal q hOpt (closePairFragmentLabel a b u) hk
  obtain ⟨L, hBind⟩ := exists_fragmentGroundEnergy_lt_ionicFragmentSum_on_separated_layouts
    M σ Z S hAttractive (by rw [hS₁]; exact hBound false) (by rw [hS₂]; exact hBound true)
  let e : {d : Spatial // ‖d‖ = 1} := ⟨SpatialSO3.thirdAxis.val,
    by simpa only [Metric.mem_sphere, dist_zero_right] using SpatialSO3.thirdAxis.property⟩
  refine ⟨ρ, hρ, e, max L 1, fun W c r hr hSep hY₁ hY₂ => ?_⟩
  have hrPos : 0 < r := zero_lt_one.trans_le ((le_max_right L 1).trans hr)
  have hDist : ‖c true - c false‖ = r := by
    rw [hSep, norm_smul, e.property, mul_one, Real.norm_eq_abs, abs_of_pos hrPos]
  have h := hBind W c r ((le_max_left L 1).trans hr) hDist (fun u => by
    cases u
    · exact hY₁
    · exact hY₂)
  rw [hS₂, hS₁] at h
  exact h

/-- Every nontrivial physical partition binds below its own dissociation
threshold at arbitrarily large separations, with the shapes held fixed. -/
theorem exists_labelled_fixedShape_binding [Nontrivial ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    ∀ L : ℝ, ∃ (Y : Configuration m) (c : ι → Spatial),
      (Pairwise fun j k => L ≤ dist (c j) (c k)) ∧ (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧
      groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  classical
  rcases strictNeutral_or_exists_optimalAllocation_oppositeCharges m ν Q with hNeutral | hIonic
  · obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    exact exists_labelled_fixedShape_binding_of_strictlyNeutral m ν hν Q a b hab hNeutral
  · obtain ⟨q, hOpt, a, b, ha, hb⟩ := hIonic
    exact exists_labelled_fixedShape_binding_of_oppositeCharges m ν Q q hOpt a b ha hb

end Isomerization
