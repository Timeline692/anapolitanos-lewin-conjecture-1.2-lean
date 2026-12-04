import Isomerization.NeutralReferenceSubsetPathLift
import Isomerization.NeutralReferenceSubsetTemplate

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 10000000 in
/-- The endpoint data can be expressed entirely in the selected
subsystem. It supplies the full strict path after parking its
unselected spectators. -/
theorem joinedIn_neutralReferences_of_inner_path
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
    (D : ℝ) (hLevel : D + ∑ a : NuclearSubsetSpectator A,
        fragmentGroundEnergy (nuclearFragment m ν a.val) (Q a.val) (nuclearFragment m ν a.val).electrons =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (B : Fin 2 → Finset A) (L : Fin 2 → ℝ) (V : Fin 2 → Configuration m) :
    let M := nuclearSubset m ν A
    let τ := nuclearSubsetOriginalLabel m ν A
    let P := nuclearSubsetOriginalShapes m ν A e Q
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∀ (X : Fin 2 → Configuration M) (c : Fin 2 → A → Spatial),
      (∀ j, (X j, c j) ∈ fixedShapeCentreLayouts M τ P) →
      (∀ j, AreRemoteSpectatorSites (B j) (L j) (c j)) →
      (∀ j (W : Configuration m) (d : ι → Spatial), (W, d) ∈ fixedShapeCentreLayouts m ν Q →
        nuclearSubsetConfiguration M (nuclearSubsetConfiguration m W ν A) τ (B j) =
          nuclearSubsetConfiguration M (X j) τ (B j) →
        AreRemoteSpectatorSites ((B j).image Subtype.val) (L j) d →
        JoinedIn {Y | groundEnergy m Y < E} W (V j)) →
      ∀ p : Path (X 0) (X 1), (∀ t, groundEnergy M (p t) < D) →
      JoinedIn {Y | groundEnergy m Y < E} (V 0) (V 1) := by
  intro M τ P E X c hX hFar hEnd p hp
  have hStrict (j : Fin 2) : groundEnergy M (X j) < D := by
    fin_cases j
    · simpa only [p.source] using hp 0
    · simpa only [p.target] using hp 1
  have hExtend (j : Fin 2) : ∃ (Y : Configuration m) (d : ι → Spatial),
      (Y, d) ∈ fixedShapeCentreLayouts m ν Q ∧ nuclearSubsetConfiguration m Y ν A = X j ∧
        ∀ a : A, d a.val = c j a := by
    obtain ⟨K, _, hL⟩ :=
      exists_nuclearSubsetOriginal_strict_fixedShape_extension m ν A e he Q (X j) (c j)
        (hX j) hCount D (hStrict j)
    obtain ⟨site, hNorm, hSep⟩ := exists_far_spectator_target_sites (κ := NuclearSubsetSpectator A) (0 : Spatial) 0 K
    obtain ⟨Y, hY, hP, _⟩ := hL site
      (fun a => by simpa only [dist_zero_right] using (hNorm a).1) hSep
    let d (a : ι) := if h : a ∈ A then c j ⟨a, h⟩ else site ⟨a, h⟩
    exact ⟨Y, d, hY, hP, fun a => dif_pos a.property⟩
  choose Y d hShape hCore hSites using hExtend
  let C (j : Fin 2) := (B j).image Subtype.val
  have hCA (j : Fin 2) : C j ⊆ A := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact k.property
  have hMem (j : Fin 2) (a : A) : a.val ∉ C j → a ∉ B j :=
    fun ha h => ha (Finset.mem_image.mpr ⟨a, h, rfl⟩)
  have hInside (j : Fin 2) (a : ι) (ha : a ∈ A) (h : a ∉ C j) : L j ≤ ‖d j a‖ := by
    rw [show d j a = c j (⟨a, ha⟩ : A) from hSites j ⟨a, ha⟩]
    exact (hFar j).1 ⟨⟨a, ha⟩, hMem j ⟨a, ha⟩ h⟩
  have hPairInside (j : Fin 2) (a b : ι) (ha : a ∈ A) (hb : b ∈ A)
      (ha' : a ∉ C j) (hb' : b ∉ C j) (hab : a ≠ b) : L j ≤ dist (d j a) (d j b) := by
    let u : NuclearSubsetSpectator (B j) := ⟨⟨a, ha⟩, hMem j ⟨a, ha⟩ ha'⟩
    let v : NuclearSubsetSpectator (B j) := ⟨⟨b, hb⟩, hMem j ⟨b, hb⟩ hb'⟩
    have hne : u ≠ v := fun h => hab (congrArg (fun x : NuclearSubsetSpectator (B j) => x.val.val) h)
    rw [show d j a = c j (⟨a, ha⟩ : A) from hSites j ⟨a, ha⟩,
      show d j b = c j (⟨b, hb⟩ : A) from hSites j ⟨b, hb⟩]
    have hDist : L j ≤ dist (c j u.val) (c j v.val) := (hFar j).2 hne
    exact hDist
  have hEnd' (j : Fin 2) (W : Configuration m) (v : ι → Spatial)
      (hW : (W, v) ∈ fixedShapeCentreLayouts m ν Q)
      (hEq : nuclearSubsetConfiguration m W ν (C j) = nuclearSubsetConfiguration m (Y j) ν (C j))
      (hRemote : AreRemoteSpectatorSites (C j) (L j) v) : JoinedIn {Z | groundEnergy m Z < E} W (V j) := by
    apply hEnd j W v hW ?_ hRemote
    have h := (nuclearSubsetNested_configuration_eq_iff m ν A (B j) (C j) rfl W (Y j)).mpr hEq
    simpa only [hCore j] using h
  let p' := p.cast (hCore 0) (hCore 1)
  exact joinedIn_neutralReferences_of_strictSubset_path m ν A Q hCount D hLevel C hCA L Y d hShape
    hInside hPairInside V hEnd' p' (fun t => hp t)

end Isomerization
