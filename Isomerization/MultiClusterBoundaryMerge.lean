import Isomerization.ClusterOccupationCoarsening
import Isomerization.ClusterOccupationLower
import Isomerization.ClosePairCompactShapes
import Isomerization.NuclearFixedShapeRealization

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

/-- The merged pair is indexed by `none` and every spectator retains its label. -/
abbrev PairSpectatorIndex (a b : ι) := Option {k : ι // k ∉ ({a, b} : Finset ι)}

def pairSpectatorLabel (a b k : ι) : PairSpectatorIndex a b :=
  if h : k ∈ ({a, b} : Finset ι) then none else some ⟨k, h⟩

@[simp] theorem pairSpectatorLabel_eq_none (a b k : ι) :
    pairSpectatorLabel a b k = none ↔ k ∈ ({a, b} : Finset ι) := by
  unfold pairSpectatorLabel
  split <;> simp_all

@[simp] theorem pairSpectatorLabel_eq_some {a b : ι} (k : ι)
    (l : {l : ι // l ∉ ({a, b} : Finset ι)}) :
    pairSpectatorLabel a b k = some l ↔ k = l.val := by
  unfold pairSpectatorLabel
  split
  · rename_i h
    simpa using fun hk : k = l.val => l.property (hk ▸ h)
  · simp only [Option.some.injEq, Subtype.ext_iff]

private def pairSpectatorRepresentative (a b : ι) : PairSpectatorIndex a b → ι
  | none => a
  | some k => k.val

private theorem pairSpectatorRepresentative_injective (a b : ι) :
    Function.Injective (pairSpectatorRepresentative a b) := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v =>
      exact (v.property (by change a = v.val at h; rw [← h]; simp)).elim
  | some u =>
    cases v with
    | none =>
      exact (u.property (by change u.val = a at h; rw [h]; simp)).elim
    | some v => exact congrArg some (Subtype.ext h)

variable [Fintype ι]

/-- At fixed occupation, only the isolated energy of the merged pair changes.
The sum carries the original occupations of every spectator. -/
theorem clusterOccupationThreshold_pairSpectator (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {a b : ι} (hab : a ≠ b) {n : ℕ}
    (q : ElectronAllocation ι n) :
    clusterOccupationThreshold m Y (pairSpectatorLabel a b ∘ ν)
        (electronAllocationPushforward (pairSpectatorLabel a b) q) =
      fragmentGroundEnergy (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b})
        (q.val a + q.val b) +
      ∑ k ∈ Finset.univ \ ({a, b} : Finset ι),
        fragmentGroundEnergy (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) (q.val k) := by
  let A : Finset ι := {a, b}
  let μ := pairSpectatorLabel a b ∘ ν
  let Q := electronAllocationPushforward (pairSpectatorLabel a b) q
  have hOccNone : Q.val none = q.val a + q.val b := by
    dsimp only [Q]
    rw [electronAllocationPushforward_apply]
    have hFlt : (Finset.univ.filter fun k => pairSpectatorLabel a b k = none) = A := by
      ext k
      simp [A]
    rw [hFlt, show A = ({a, b} : Finset ι) from rfl, Finset.sum_pair hab]
  have hOccSome (k : {k : ι // k ∉ A}) : Q.val (some k) = q.val k.val := by
    dsimp only [Q]
    rw [electronAllocationPushforward_apply]
    have hFlt : (Finset.univ.filter fun l => pairSpectatorLabel a b l = some k) = {k.val} := by
      ext l
      simp
    rw [hFlt, Finset.sum_singleton]
  have hPairRange : range (nuclearFragmentEmbedding m μ none) =
      range (nuclearSubsetEmbedding m ν A) := by
    rw [nuclearFragmentEmbedding_range, nuclearSubsetEmbedding_range]
    ext k
    exact pairSpectatorLabel_eq_none a b (ν k)
  obtain ⟨e, he⟩ := exists_nuclearReindex_of_range_eq
    (nuclearFragmentEmbedding m μ none) (nuclearSubsetEmbedding m ν A)
    (nuclearFragmentEmbedding m μ none).injective (nuclearSubsetEmbedding m ν A).injective hPairRange
  have hNone :
      fragmentGroundEnergy (nuclearFragment m μ none) (nuclearFragmentConfiguration m Y μ none)
        (Q.val none) =
      fragmentGroundEnergy (nuclearSubset m ν A) (nuclearSubsetConfiguration m Y ν A)
        (q.val a + q.val b) := by
    rw [hOccNone]
    exact (fragmentGroundEnergy_reindex_nuclei (nuclearFragment m μ none) (nuclearSubset m ν A)
      (nuclearFragmentConfiguration m Y μ none) (nuclearSubsetConfiguration m Y ν A) e
      (fun j => congrArg m.charge (he j)) (fun j => congrArg Y.val (he j)) _).symm
  let E (k : ι) :=
    fragmentGroundEnergy (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) (q.val k)
  have hSome (k : {k : ι // k ∉ A}) :
      fragmentGroundEnergy (nuclearFragment m μ (some k)) (nuclearFragmentConfiguration m Y μ (some k))
        (Q.val (some k)) = E k.val := by
    have hRange : range (nuclearFragmentEmbedding m μ (some k)) =
        range (nuclearFragmentEmbedding m ν k.val) := by
      rw [nuclearFragmentEmbedding_range, nuclearFragmentEmbedding_range]
      ext j
      exact pairSpectatorLabel_eq_some (ν j) k
    obtain ⟨f, hf⟩ := exists_nuclearReindex_of_range_eq
      (nuclearFragmentEmbedding m μ (some k)) (nuclearFragmentEmbedding m ν k.val)
      (nuclearFragmentEmbedding m μ (some k)).injective
      (nuclearFragmentEmbedding m ν k.val).injective hRange
    rw [hOccSome]
    exact (fragmentGroundEnergy_reindex_nuclei
      (nuclearFragment m μ (some k)) (nuclearFragment m ν k.val)
      (nuclearFragmentConfiguration m Y μ (some k)) (nuclearFragmentConfiguration m Y ν k.val) f
      (fun j => congrArg m.charge (hf j)) (fun j => congrArg Y.val (hf j)) _).symm
  change (∑ k : PairSpectatorIndex a b,
      fragmentGroundEnergy (nuclearFragment m μ k) (nuclearFragmentConfiguration m Y μ k) (Q.val k)) =
      _ + ∑ k ∈ Finset.univ \ A, E k
  rw [Fintype.sum_option, hNone]
  simp only [hSome]
  exact congrArg (_ + ·) (Finset.sum_subtype (Finset.univ \ A)
    (by intro k; rw [Finset.mem_sdiff]; exact and_iff_right (Finset.mem_univ k)) E).symm

omit [Fintype ι] in
private theorem nuclearFragmentConfiguration_pairSpectator_translate
    (m : Molecule) (ν : Fin m.nuclei → ι) {a b : ι}
    (Q : ∀ k, Configuration (nuclearFragment m ν k))
    (Y Y₀ : Configuration m) (c c₀ : ι → Spatial) (C C₀ : PairSpectatorIndex a b → Spatial)
    (hY : ∀ k, nuclearFragmentConfiguration m Y ν k = translate (nuclearFragment m ν k) (c k) (Q k))
    (hY₀ : ∀ k, nuclearFragmentConfiguration m Y₀ ν k = translate (nuclearFragment m ν k) (c₀ k) (Q k))
    (hRel : ∀ k, c k - C (pairSpectatorLabel a b k) = c₀ k - C₀ (pairSpectatorLabel a b k))
    (l : PairSpectatorIndex a b) :
    let μ := pairSpectatorLabel a b ∘ ν
    let M := nuclearFragment m μ l
    nuclearFragmentConfiguration m Y μ l = translate M (C l)
      (translate M (-C₀ l) (nuclearFragmentConfiguration m Y₀ μ l)) := by
  intro μ M
  apply Subtype.ext
  funext j
  let k := nuclearFragmentEmbedding m μ l j
  have hLabel : pairSpectatorLabel a b (ν k) = l := nuclearFragmentEmbedding_label m μ l j
  have hIn : k ∈ range (nuclearFragmentEmbedding m ν (ν k)) := by
    rw [nuclearFragmentEmbedding_range]
    rfl
  obtain ⟨q, hq⟩ := hIn
  have hK := congrArg (fun W : Configuration (nuclearFragment m ν (ν k)) => W.val q) (hY (ν k))
  have hK₀ := congrArg (fun W : Configuration (nuclearFragment m ν (ν k)) => W.val q) (hY₀ (ν k))
  change Y.val (nuclearFragmentEmbedding m ν (ν k) q) = (Q (ν k)).val q + c (ν k) at hK
  change Y₀.val (nuclearFragmentEmbedding m ν (ν k) q) = (Q (ν k)).val q + c₀ (ν k) at hK₀
  rw [hq] at hK hK₀
  have h := hRel (ν k)
  rw [hLabel] at h
  change Y.val k = Y₀.val k + -C₀ l + C l
  rw [hK, hK₀]
  calc
    _ = (Q (ν k)).val q + (c (ν k) - C l) + C l := by rw [add_assoc, sub_add_cancel]
    _ = _ := by rw [h, sub_eq_add_neg]; abel

open scoped Classical

set_option maxHeartbeats 3000000 in
/-- A strict binding of a pair at unbounded pair distances in an attaining
fine allocation gives strict realizations of the original boundary point.
The other clusters may be separated as far as the margin of each pair
trial requires. All fine nuclear labels and shapes are preserved. -/
theorem multiClusterBoundary_mem_strictClosure_of_pairBinding
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ k, Configuration (nuclearFragment m (nuclearClusterLabel x) k))
    (hQ : ∀ k j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) k j, k.out) = ↑((Q k).val j))
    (a b : NuclearClusterIndex x) (hab : a ≠ b)
    (q : ElectronAllocation (NuclearClusterIndex x) m.electrons)
    (hOpt : (∑ k, fragmentGroundEnergy (nuclearFragment m (nuclearClusterLabel x) k) (Q k) (q.val k)) =
      fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons)
    (hBind : ∀ L : ℝ, ∃ (Y : Configuration m) (c : NuclearClusterIndex x → Spatial),
      L ≤ dist (c a) (c b) ∧
      (∀ k, nuclearFragmentConfiguration m Y (nuclearClusterLabel x) k =
          translate (nuclearFragment m (nuclearClusterLabel x) k) (c k) (Q k)) ∧
      fragmentGroundEnergy (nuclearSubset m (nuclearClusterLabel x) {a, b})
          (nuclearSubsetConfiguration m Y (nuclearClusterLabel x) {a, b}) (q.val a + q.val b) <
        fragmentGroundEnergy (nuclearFragment m (nuclearClusterLabel x) a) (Q a) (q.val a) +
        fragmentGroundEnergy (nuclearFragment m (nuclearClusterLabel x) b) (Q b) (q.val b)) :
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  classical
  let I := NuclearClusterIndex x
  let ν := nuclearClusterLabel x
  let g := pairSpectatorLabel a b
  let rep := pairSpectatorRepresentative a b
  let μ := g ∘ ν
  let D := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  let E (k : I) := fragmentGroundEnergy (nuclearFragment m ν k) (Q k) (q.val k)
  change (∑ k, E k) = D at hOpt
  obtain ⟨R, _, layout, _, hLayout, hLimit⟩ := exists_fixedClusterShape_layout x Q hQ
  let Centers := {c : I → Spatial // Pairwise fun j k => R ≤ dist (c j) (c k)}
  obtain ⟨_, centers, _, _, hFar, _⟩ := exists_fixedClusterShape_approaching_sequence x Q hQ
  have hRep {k : I} (hk : k ≠ b) : rep (g k) = k := by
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
    let coarse (v : I → Spatial) (k : PairSpectatorIndex a b) := v (rep k)
    let fine (v : I → Spatial) (k : I) := if k = b then v a + Δ else v k
    have hRel (v : I → Spatial) (k : I) :
        fine v k - coarse v (g k) = c₀ k - coarse c₀ (g k) := by
      by_cases hk : k = b
      · subst k
        simp [fine, coarse, hRepB, Δ]
      · simp [fine, coarse, hRep hk, hk]
    have hShift (v : I → Spatial) (k : I) : dist (fine v k) (coarse v (g k)) ≤ ‖Δ‖ := by
      rw [dist_eq_norm, hRel]
      by_cases hk : k = b
      · subst k
        simp [coarse, hRepB, Δ]
      · simp [coarse, hRep hk]
    have hDistPair (v : I → Spatial) : dist (fine v a) (fine v b) = dist (c₀ a) (c₀ b) := by
      rw [dist_comm (fine v a), dist_comm (c₀ a), dist_eq_norm, dist_eq_norm]
      simp [fine, hab, Δ]
    let B := clusterOccupationThreshold m Y₀ μ (electronAllocationPushforward g q)
    have hB : B < D := by
      have hSum := Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset I)) (f := E)
      rw [Finset.sum_pair hab, hOpt] at hSum
      dsimp only [B, μ, g]
      rw [clusterOccupationThreshold_pairSpectator m Y₀ ν hab q]
      have hSpectator : (∑ k ∈ Finset.univ \ ({a, b} : Finset I),
          fragmentGroundEnergy (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y₀ ν k) (q.val k)) =
          ∑ k ∈ Finset.univ \ ({a, b} : Finset I), E k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hY₀ k, fragmentGroundEnergy_translate]
      rw [hSpectator]
      calc
        _ < E a + E b + ∑ k ∈ Finset.univ \ ({a, b} : Finset I), E k := add_lt_add_right hBind₀ _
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
    obtain ⟨n, hn⟩ := (hFar (max T (J + 2 * ‖Δ‖))).exists
    let v := centers n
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
  choose s hS hEnergy using fun n : ℕ => hPairGeom n
  have hSep (L : ℝ) : ∀ᶠ n in atTop, Pairwise fun a b => L ≤ dist ((s n).val a) ((s n).val b) := by
    obtain ⟨N, hN⟩ := exists_nat_ge L
    exact (eventually_ge_atTop N).mono fun n hn _ _ hne =>
      (hN.trans (by exact_mod_cast hn)).trans (hS n hne)
  refine mem_closure_of_tendsto (hLimit s hSep) (Eventually.of_forall fun n => ?_)
  refine ⟨anchorConfiguration i (layout (s n)), ?_, rfl⟩
  change groundEnergy m (anchorConfiguration i (layout (s n))).val < D
  rw [groundEnergy_anchorConfiguration]
  exact hEnergy n

/-- A sufficiently large prescribed pair displacement can be realized
within the original fine shapes, keeping all labelled clusters separated. -/
theorem exists_fixedClusterShape_pairRay_layout
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ k, Configuration (nuclearFragment m (nuclearClusterLabel x) k))
    (hQ : ∀ k j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) k j, k.out) = ↑((Q k).val j))
    {a b : NuclearClusterIndex x} (hab : a ≠ b) :
    ∃ R : ℝ, 0 < R ∧
      ∀ d : Spatial, R ≤ ‖d‖ → ∃ (Y : Configuration m) (c : NuclearClusterIndex x → Spatial),
        c b - c a = d ∧ (Pairwise fun j k => R ≤ dist (c j) (c k)) ∧
        ∀ k, nuclearFragmentConfiguration m Y (nuclearClusterLabel x) k =
          translate (nuclearFragment m (nuclearClusterLabel x) k) (c k) (Q k) := by
  classical
  obtain ⟨R, hR, layout, _, hShape, _⟩ := exists_fixedClusterShape_layout x Q hQ
  obtain ⟨_, centers, _, _, hFar, _⟩ := exists_fixedClusterShape_approaching_sequence x Q hQ
  refine ⟨R, hR, fun d hd => ?_⟩
  obtain ⟨n, hn⟩ := (hFar (R + ‖d‖)).exists
  let v := centers n
  let c (k : NuclearClusterIndex x) := if k = b then v a + d else v k
  have hDisplacement : c b - c a = d := by simp [c, hab]
  have hB (k : NuclearClusterIndex x) (hk : k ≠ b) : R ≤ dist (c k) (c b) := by
    by_cases hka : k = a
    · subst k
      rw [dist_comm, dist_eq_norm, hDisplacement]
      exact hd
    · have hOld : R + ‖d‖ ≤ dist (v k) (v a) := hn hka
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
        exact (le_add_of_nonneg_right (norm_nonneg d)).trans (hn hjk)
  exact ⟨layout ⟨c, hSep⟩, c, hDisplacement, hSep, hShape ⟨c, hSep⟩⟩

set_option maxHeartbeats 3000000 in
/-- A ray binding theorem for the actual induced pair at its inherited
occupation implies strict boundary approximation for the full molecule. -/
theorem multiClusterBoundary_mem_strictClosure_of_inducedPair_rayBinding
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ k, Configuration (nuclearFragment m (nuclearClusterLabel x) k))
    (hQ : ∀ k j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) k j, k.out) = ↑((Q k).val j))
    (a b : NuclearClusterIndex x) (hab : a ≠ b)
    (q : ElectronAllocation (NuclearClusterIndex x) m.electrons)
    (hOpt : (∑ k, fragmentGroundEnergy (nuclearFragment m (nuclearClusterLabel x) k) (Q k) (q.val k)) =
      fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons)
    (hBind :
      let ν := nuclearClusterLabel x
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
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  obtain ⟨ρ, hρ, e, R, hRay⟩ := hBind
  let ν := nuclearClusterLabel x
  let M := nuclearSubset m ν {a, b}
  let σ := nuclearSubsetInsertLabel m ν a {b}
  let Z := closePairShapeRestriction m ν a b ρ Q
  have hEnergy (u : Bool) (k : ℕ) : fragmentGroundEnergy (nuclearFragment M σ u) (Z u) k =
      fragmentGroundEnergy (nuclearFragment m ν (closePairFragmentLabel a b u))
        (Q (closePairFragmentLabel a b u)) k :=
    (fragmentGroundEnergy_reindex_nuclei (nuclearFragment M σ u)
      (nuclearFragment m ν (closePairFragmentLabel a b u)) (Z u) (Q (closePairFragmentLabel a b u))
      (ρ u) (fun j => congrArg m.charge (hρ u j)) (fun _ => rfl) k).symm
  apply multiClusterBoundary_mem_strictClosure_of_pairBinding x Q hQ a b hab q hOpt
  obtain ⟨T, hT, hLayout⟩ := exists_fixedClusterShape_pairRay_layout x Q hQ hab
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

end Isomerization
