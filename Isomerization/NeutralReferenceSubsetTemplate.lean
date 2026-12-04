import Isomerization.MultiClusterNeutralReferenceFamily
import Isomerization.NuclearSubsetNestedNaturality
import Isomerization.NuclearSubsetStrictExtension

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 9500000 in
/-- An exact strict subsystem template with a strict isolated pair
determines the clearance needed to reach that pair's full reference.
The pair-distance threshold is uniform over the subsystem templates,
while the spectator clearance may depend on the exact pair geometry. -/
theorem exists_neutralReference_reach_of_subset_template
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (e : ∀ a : A, Fin (nuclearFragment (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a).nuclei ≃
      Fin (nuclearFragment m ν a.val).nuclei)
    (he : ∀ (a : A) l, nuclearSubsetEmbedding m ν A
      (nuclearFragmentEmbedding (nuclearSubset m ν A) (nuclearSubsetOriginalLabel m ν A) a l) =
      nuclearFragmentEmbedding m ν a.val (e a l))
    (hCount : (nuclearSubset m ν A).electrons + ∑ a : NuclearSubsetSpectator A,
      (nuclearFragment m ν a.val).electrons = m.electrons)
    {γ G R₀ : ℝ} (F : NeutralPairReferenceFamily m ν Q γ G R₀)
    {a b : A} (hab : a.val ≠ b.val) (D : ℝ) :
    let M := nuclearSubset m ν A
    let τ := nuclearSubsetOriginalLabel m ν A
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    let Epair := fragmentGroundEnergy (nuclearFragment m ν a.val) (Q a.val) (nuclearFragment m ν a.val).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b.val) (Q b.val) (nuclearFragment m ν b.val).electrons
    ∃ R : ℝ, ∀ (P : Configuration M) (c : A → Spatial),
      (P, c) ∈ fixedShapeCentreLayouts M τ (nuclearSubsetOriginalShapes m ν A e Q) →
      R ≤ dist (c a) (c b) → groundEnergy M P < D →
      groundEnergy (nuclearSubset M τ {a, b}) (nuclearSubsetConfiguration M P τ {a, b}) < Epair →
      ∃ L : ℝ, 0 < L ∧ ∀ (W : Configuration m) (d : ι → Spatial),
        (W, d) ∈ fixedShapeCentreLayouts m ν Q →
        nuclearSubsetConfiguration M (nuclearSubsetConfiguration m W ν A) τ {a, b} =
          nuclearSubsetConfiguration M P τ {a, b} →
        AreRemoteSpectatorSites ({a.val, b.val} : Finset ι) L d →
        JoinedIn {Y | groundEnergy m Y < E} W (F.reference a.val b.val hab) := by
  intro M τ E Epair
  let J : Finset A := {a, b}
  let B : Finset ι := {a.val, b.val}
  have hB : J.image Subtype.val = B := by simp [J, B]
  obtain ⟨R, hReach⟩ := F.reachable a.val b.val hab
  refine ⟨R, fun P c hP hR hBound hPair => ?_⟩
  obtain ⟨K, hK, hExtend⟩ :=
    exists_nuclearSubsetOriginal_strict_fixedShape_extension m ν A e he Q P c hP hCount D hBound
  obtain ⟨site, hSite, hSep⟩ := exists_far_spectator_target_sites (κ := NuclearSubsetSpectator A) (0 : Spatial) 0 K
  obtain ⟨U, hU, hCore, _⟩ := hExtend site
    (fun j => by simpa only [dist_zero_right] using (hSite j).1) hSep
  let C (j : ι) : Spatial := if h : j ∈ A then c ⟨j, h⟩ else site ⟨j, h⟩
  have hCa : C a.val = c a := dif_pos a.property
  have hCb : C b.val = c b := dif_pos b.property
  have hR' : R ≤ dist (C a.val) (C b.val) := by rwa [hCa, hCb]
  obtain ⟨_, _, _, hEnergy⟩ := exists_nuclearSubsetNested_reindex_energy m ν A J B hB
  have hPair' : groundEnergy (nuclearSubset m ν B) (nuclearSubsetConfiguration m U ν B) < Epair := by
    rw [← hEnergy U, hCore]
    exact hPair
  obtain ⟨L, hL, hEnd⟩ := hReach U C hU hR' hPair'
  refine ⟨L, hL, fun W d hW hWPair hSites => hEnd W d hW ?_ hSites⟩
  apply (nuclearSubsetNested_configuration_eq_iff m ν A J B hB W U).mp
  rwa [hCore]

end Isomerization
