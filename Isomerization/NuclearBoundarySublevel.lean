import Isomerization.CoulombBounds
import Isomerization.DissociationLimit
import Isomerization.Topology
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Sequences

open Filter Set
open scoped Topology

noncomputable section
namespace Isomerization

private theorem firstCountable_OnePoint_spatial : FirstCountableTopology (OnePoint Spatial) := by
  constructor
  intro x
  induction x using OnePoint.rec with
  | infty =>
      rw [OnePoint.nhds_infty_eq, coclosedCompact_eq_cocompact,
        ← comap_dist_left_atTop_eq_cocompact (0 : Spatial)]
      infer_instance
  | coe x =>
      rw [OnePoint.nhds_coe_eq]
      infer_instance

theorem firstCountable_nuclearCompactification (m : Molecule) (i : Fin m.nuclei) :
    FirstCountableTopology (NuclearCompactification m i) := by
  letI := firstCountable_OnePoint_spatial
  infer_instance

/-- Membership in the compactified sublevel supplies a single approximating
sequence that converges in displacement coordinates and meets the prescribed
energy tolerance at each index. -/
theorem exists_seq_of_mem_compactifiedSublevel {F X : Type*}
    [TopologicalSpace X] [FirstCountableTopology X]
    (embed : F → X) (energy : F → ℝ) {c : ℝ} {x : X}
    (hx : x ∈ compactifiedSublevel embed energy c) :
    ∃ u : ℕ → F, Tendsto (fun n => embed (u n)) atTop (𝓝 x) ∧
      ∀ n, energy (u n) ≤ c + 1 / (n + 1 : ℝ) := by
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  have hChoice (n : ℕ) : ∃ u : F, embed u ∈ B n ∧ energy u ≤ c + 1 / (n + 1 : ℝ) := by
    obtain ⟨y, hy, u, hu, rfl⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hx n) (B n) (hB.mem n)
    exact ⟨u, hy, hu⟩
  choose u huB huE using hChoice
  refine ⟨u, tendsto_def.2 fun s hs => ?_, huE⟩
  obtain ⟨N, hN⟩ := hB.mem_iff.mp hs
  exact (eventually_ge_atTop N).mono fun n hn => hN (hB.antitone hn (huB n))

theorem exists_seq_of_mem_compactifiedCoulombSublevel
    {m : Molecule} {i : Fin m.nuclei} {c : ℝ} {x : NuclearCompactification m i}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) c) :
    ∃ u : ℕ → AnchoredConfiguration m i, Tendsto (fun n => nuclearEmbedding (u n)) atTop (𝓝 x) ∧
      ∀ n, groundEnergy m (u n).val ≤ c + 1 / (n + 1 : ℝ) := by
  letI := firstCountable_nuclearCompactification m i
  exact exists_seq_of_mem_compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) hx

private theorem exists_displacement_sequence
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) :
    ∃ u : ℕ → AnchoredConfiguration m i,
      Tendsto (fun n => pairDisplacements (u n).val.val) atTop (𝓝 x.val) := by
  letI := firstCountable_OnePoint_spatial
  obtain ⟨v, hv, hT⟩ := mem_closure_iff_seq_limit.mp x.property
  choose u hu using hv
  exact ⟨u, funext hu ▸ hT⟩

theorem nuclearDisplacements_tendsto
    {m : Molecule} {i : Fin m.nuclei} {x : NuclearCompactification m i}
    {u : ℕ → AnchoredConfiguration m i}
    (hT : Tendsto (fun n => nuclearEmbedding (u n)) atTop (𝓝 x)) :
    Tendsto (fun n => pairDisplacements (u n).val.val) atTop (𝓝 x.val) :=
  continuous_subtype_val.continuousAt.tendsto.comp hT

theorem finite_nuclearDisplacement_tendsto
    {m : Molecule} {i : Fin m.nuclei} {x : NuclearCompactification m i}
    {u : ℕ → AnchoredConfiguration m i}
    (hT : Tendsto (fun n => pairDisplacements (u n).val.val) atTop (𝓝 x.val))
    {a b : Fin m.nuclei} {d : Spatial} (hd : x.val (a, b) = ↑d) :
    Tendsto (fun n => (u n).val.val a - (u n).val.val b) atTop (𝓝 d) := by
  have h := (tendsto_pi_nhds.mp hT) (a, b)
  rw [hd] at h
  exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.mpr h

/-- Finite pair displacements of distinct labels in the compactified
Coulomb sublevel stay uniformly away from a collision. -/
theorem compactifiedCoulombSublevel_finite_displacements_separated
    {m : Molecule} {i : Fin m.nuclei} {c : ℝ} {x : NuclearCompactification m i}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, a ≠ b → ∀ d : Spatial, x.val (a, b) = ↑d → δ ≤ ‖d‖ := by
  obtain ⟨u, hu, he⟩ := exists_seq_of_mem_compactifiedCoulombSublevel hx
  obtain ⟨δ, hδ, hSep⟩ := coulomb_sublevel_nuclear_separation m (c + 1)
  refine ⟨δ, hδ, fun a b hab d hd => ?_⟩
  have hLimit := (finite_nuclearDisplacement_tendsto (nuclearDisplacements_tendsto hu) hd).norm
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hLimit
  intro n
  have hErr : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simp)
  have hEnergy := (he n).trans (add_le_add_left hErr c)
  rw [← dist_eq_norm]
  exact hSep (u n).val hEnergy a b hab

theorem nuclearDisplacement_diagonal {m : Molecule} {i : Fin m.nuclei}
    (x : NuclearCompactification m i) (a : Fin m.nuclei) : x.val (a, a) = ↑(0 : Spatial) := by
  obtain ⟨u, hu⟩ := exists_displacement_sequence x
  have h := (tendsto_pi_nhds.mp hu) (a, a)
  simp only [pairDisplacements, sub_self] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem nuclearDisplacement_swap {m : Molecule} {i : Fin m.nuclei}
    {x : NuclearCompactification m i} {a b : Fin m.nuclei} {d : Spatial}
    (hd : x.val (a, b) = ↑d) : x.val (b, a) = ↑(-d) := by
  obtain ⟨u, hu⟩ := exists_displacement_sequence x
  have hNeg : Tendsto (fun n => (u n).val.val b - (u n).val.val a) atTop (𝓝 (-d)) := by
    simpa only [Pi.neg_apply, neg_sub] using (finite_nuclearDisplacement_tendsto hu hd).neg
  exact tendsto_nhds_unique ((tendsto_pi_nhds.mp hu) (b, a))
    (OnePoint.continuous_coe.continuousAt.tendsto.comp hNeg)

/-- The finite displacement coordinates of a nuclear limit determine its
labelled cluster equivalence relation. -/
def nuclearDisplacementSetoid {m : Molecule} {i : Fin m.nuclei}
    (x : NuclearCompactification m i) : Setoid (Fin m.nuclei) where
  r a b := ∃ d : Spatial, x.val (a, b) = ↑d
  iseqv := by
    constructor
    · intro a
      exact ⟨0, nuclearDisplacement_diagonal x a⟩
    · rintro a b ⟨d, hd⟩
      exact ⟨-d, nuclearDisplacement_swap hd⟩
    · rintro a b c ⟨d, hd⟩ ⟨e, he⟩
      obtain ⟨u, hu⟩ := exists_displacement_sequence x
      exact ⟨d + e, finite_displacement_trans hu hd he⟩

/-- The labels of the finite-displacement classes of a nuclear limit. -/
abbrev NuclearClusterIndex {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) :=
  Quotient (nuclearDisplacementSetoid x)

instance nuclearClusterIndex_fintype {m : Molecule} {i : Fin m.nuclei}
    (x : NuclearCompactification m i) : Fintype (NuclearClusterIndex x) :=
  Fintype.ofFinite _

def nuclearClusterLabel {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) :
    Fin m.nuclei → NuclearClusterIndex x :=
  Quotient.mk _

instance nuclearClusterIndex_nonempty {m : Molecule} {i : Fin m.nuclei}
    (x : NuclearCompactification m i) : Nonempty (NuclearClusterIndex x) :=
  ⟨nuclearClusterLabel x i⟩

theorem nuclearClusterLabel_eq_iff {m : Molecule} {i : Fin m.nuclei}
    (x : NuclearCompactification m i) {a b : Fin m.nuclei} :
    nuclearClusterLabel x a = nuclearClusterLabel x b ↔ ∃ d : Spatial, x.val (a, b) = ↑d :=
  ⟨Quotient.exact, @Quotient.sound (Fin m.nuclei) (nuclearDisplacementSetoid x) a b⟩

theorem nuclearClusterLabel_out {m : Molecule} {i : Fin m.nuclei} {x : NuclearCompactification m i}
    (j : NuclearClusterIndex x) : nuclearClusterLabel x j.out = j :=
  Quotient.out_eq j

/-- If the anchor column of a noncolliding limit is finite, its displacements
reconstruct an anchored configuration in the finite image. -/
theorem nuclearEmbedding_range_of_finite_anchor_column {m : Molecule} {i : Fin m.nuclei}
    (x : NuclearCompactification m i)
    (hfinite : ∀ a, ∃ d : Spatial, x.val (a, i) = ↑d)
    (hNoncollision : ∀ a b, a ≠ b → x.val (a, b) ≠ ↑(0 : Spatial)) :
    x ∈ range nuclearEmbedding := by
  choose d hd using hfinite
  obtain ⟨u, hu⟩ := exists_displacement_sequence x
  have hDisplacements (a b : Fin m.nuclei) : x.val (a, b) = ↑(d a - d b) := by
    rw [sub_eq_add_neg]
    exact finite_displacement_trans hu (hd a) (nuclearDisplacement_swap (hd b))
  have hInj : Function.Injective d := by
    intro a b hab
    by_contra hne
    exact hNoncollision a b hne (by simpa only [hab, sub_self] using hDisplacements a b)
  have hAnchor : d i = 0 :=
    OnePoint.coe_injective ((hd i).symm.trans (nuclearDisplacement_diagonal x i))
  refine ⟨⟨⟨d, hInj⟩, hAnchor⟩, Subtype.ext ?_⟩
  funext j
  exact (hDisplacements j.1 j.2).symm

/-- A noncolliding boundary point has at least two distinct labelled
finite-displacement classes. -/
theorem compactifiedCoulombSublevel_boundary_nontrivial_clusters
    {m : Molecule} {i : Fin m.nuclei} {c : ℝ} {x : NuclearCompactification m i}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) c)
    (hBoundary : x ∉ range nuclearEmbedding) : Nontrivial (NuclearClusterIndex x) := by
  obtain ⟨δ, hδ, hSep⟩ := compactifiedCoulombSublevel_finite_displacements_separated hx
  by_contra hTrivial
  haveI : Subsingleton (NuclearClusterIndex x) := not_nontrivial_iff_subsingleton.mp hTrivial
  apply hBoundary
  refine nuclearEmbedding_range_of_finite_anchor_column x
    (fun a => (nuclearClusterLabel_eq_iff x).mp (Subsingleton.elim _ _)) ?_
  intro a b hab hzero
  exact (not_le_of_gt hδ) (by simpa only [norm_zero] using hSep a b hab 0 hzero)

/-- Every cluster of a compactified Coulomb sublevel has a collision-free
limiting shape relative to its marked nuclear center. -/
theorem exists_compactifiedCoulombSublevel_cluster_shapes
    {m : Molecule} {i : Fin m.nuclei} {c : ℝ} {x : NuclearCompactification m i}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) c) :
    ∃ Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a),
      ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j) := by
  let ν := nuclearClusterLabel x
  have hFinite (a : NuclearClusterIndex x) (j : Fin (nuclearFragment m ν a).nuclei) :
      ∃ d : Spatial, x.val (nuclearFragmentEmbedding m ν a j, a.out) = ↑d :=
    (nuclearClusterLabel_eq_iff x).mp
      ((nuclearFragmentEmbedding_label m ν a j).trans (nuclearClusterLabel_out a).symm)
  choose q hq using hFinite
  obtain ⟨δ, hδ, hSep⟩ := compactifiedCoulombSublevel_finite_displacements_separated hx
  obtain ⟨u, hu⟩ := exists_displacement_sequence x
  have hInj (a : NuclearClusterIndex x) : Function.Injective (q a) := by
    intro j k hEq
    by_contra hne
    have hLabelNe := (nuclearFragmentEmbedding m ν a).injective.ne hne
    have hDisp := finite_displacement_trans hu (hq a j) (nuclearDisplacement_swap (hq a k))
    have hzero : x.val (nuclearFragmentEmbedding m ν a j, nuclearFragmentEmbedding m ν a k) =
        ↑(0 : Spatial) := by simpa only [hEq, add_neg_cancel] using hDisp
    exact (not_le_of_gt hδ) (by simpa only [norm_zero] using hSep _ _ hLabelNe 0 hzero)
  exact ⟨fun a => ⟨q a, hInj a⟩, hq⟩

/-- When finite nuclear configurations approach a compactification point
with collision-free cluster shapes, their true neutral energies converge
to the optimal isolated allocation threshold of those shapes. -/
theorem tendsto_groundEnergy_of_nuclearCluster_shapes
    {m : Molecule} {i : Fin m.nuclei} {x : NuclearCompactification m i}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    {u : ℕ → AnchoredConfiguration m i}
    (hT : Tendsto (fun n => nuclearEmbedding (u n)) atTop (𝓝 x)) :
    Tendsto (fun n => groundEnergy m (u n).val) atTop
      (𝓝 (fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons)) := by
  let ν := nuclearClusterLabel x
  let centres (n : ℕ) (a : NuclearClusterIndex x) := (u n).val.val a.out
  let q (n : ℕ) (a : NuclearClusterIndex x) :=
    translate (nuclearFragment m ν a) (-centres n a) (nuclearFragmentConfiguration m (u n).val ν a)
  have hDisp := nuclearDisplacements_tendsto hT
  have hShapes : Tendsto q atTop (𝓝 Q) := by
    refine tendsto_pi_nhds.mpr fun a => Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr ?_
    refine tendsto_pi_nhds.mpr fun j => ?_
    change Tendsto (fun n => (u n).val.val (nuclearFragmentEmbedding m ν a j) + -centres n a)
      atTop (𝓝 ((Q a).val j))
    simpa only [sub_eq_add_neg, centres] using
      (finite_nuclearDisplacement_tendsto hDisp (hQ a j))
  have hTranslate : ∀ᶠ n in atTop, ∀ a, nuclearFragmentConfiguration m (u n).val ν a =
      translate (nuclearFragment m ν a) (centres n a) (q n a) := by
    refine Eventually.of_forall fun n a => ?_
    simpa only [q, neg_neg] using
      (translate_neg_translate (nuclearFragment m ν a) (-centres n a)
        (nuclearFragmentConfiguration m (u n).val ν a)).symm
  have hSeparation (L : ℝ) : ∀ᶠ n in atTop, Pairwise fun a b => L ≤ dist (centres n a) (centres n b) := by
    have hPair (a b : NuclearClusterIndex x) : ∀ᶠ n in atTop, a ≠ b → L ≤ dist (centres n a) (centres n b) := by
      by_cases hab : a = b
      · exact Eventually.of_forall fun _ hne => (hne hab).elim
      · have hInfinity : x.val (a.out, b.out) = OnePoint.infty := by
          by_contra hne
          obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.mp hne
          have hLabel := (nuclearClusterLabel_eq_iff x).mpr ⟨d, hd.symm⟩
          exact hab ((nuclearClusterLabel_out a).symm.trans (hLabel.trans (nuclearClusterLabel_out b)))
        have hCo := (tendsto_pi_nhds.mp hDisp) (a.out, b.out)
        rw [hInfinity] at hCo
        have hDiverges : Tendsto (fun n => centres n a - centres n b) atTop (cocompact Spatial) := by
          rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
          exact tendsto_comap_iff.mpr hCo
        have hNorm := tendsto_norm_cocompact_atTop.comp hDiverges
        exact (tendsto_atTop.mp hNorm L).mono fun n hn _ => by simpa only [dist_eq_norm] using hn
    exact eventually_all.mpr fun a => eventually_all.mpr fun b => hPair a b
  simpa only [fragmentGroundEnergy_neutral] using
    (tendsto_fragmentGroundEnergy_of_cluster_separation m ν m.electrons hShapes hTranslate hSeparation)

/-- The limiting cluster partition of a compactified Coulomb sublevel has
reference shapes whose dissociation threshold is at most the sublevel level. -/
theorem exists_compactifiedCoulombSublevel_cluster_threshold_le
    {m : Molecule} {i : Fin m.nuclei} {c : ℝ} {x : NuclearCompactification m i}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) c) :
    ∃ Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a),
      (∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j)) ∧
      fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons ≤ c := by
  obtain ⟨Q, hQ⟩ := exists_compactifiedCoulombSublevel_cluster_shapes hx
  obtain ⟨u, hu, he⟩ := exists_seq_of_mem_compactifiedCoulombSublevel hx
  have hUpper : Tendsto (fun n : ℕ => c + 1 / (n + 1 : ℝ)) atTop (𝓝 c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨Q, hQ, le_of_tendsto_of_tendsto' (tendsto_groundEnergy_of_nuclearCluster_shapes Q hQ hu) hUpper he⟩

/-- A subcritical cluster threshold supplies strict finite approximants to
the same labelled boundary configuration. -/
theorem compactifiedCoulombSublevel_mem_strictClosure_of_cluster_threshold_lt
    {m : Molecule} {i : Fin m.nuclei} {c : ℝ} {x : NuclearCompactification m i}
    (hx : x ∈ compactifiedSublevel nuclearEmbedding (fun q => groundEnergy m q.val) c)
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j, x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (hStrict : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons < c) :
    x ∈ closure (nuclearEmbedding '' {q : AnchoredConfiguration m i | groundEnergy m q.val < c}) := by
  obtain ⟨u, hu, _⟩ := exists_seq_of_mem_compactifiedCoulombSublevel hx
  have hLimit := tendsto_groundEnergy_of_nuclearCluster_shapes Q hQ hu
  exact mem_closure_of_tendsto hu ((hLimit.eventually (gt_mem_nhds hStrict)).mono fun n hn => ⟨u n, hn, rfl⟩)

end Isomerization
