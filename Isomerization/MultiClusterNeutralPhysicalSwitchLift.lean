import Isomerization.NeutralThreeSwitchRay
import Isomerization.NeutralReferenceInnerPathLift
import Isomerization.NeutralThreeFragmentFirstContactDeparture

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxRecDepth 14000 in
set_option maxHeartbeats 15000000 in
/-- A strict switch on the actual selected three-fragment subsystem joins
the full reference for the old pair to the reference for the new pair. -/
theorem joinedIn_neutralReferences_of_induced_three_switch
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    {γ G R₀ : ℝ} (F : NeutralPairReferenceFamily m ν Q γ G R₀)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let A : Finset ι := {i, j, k}
    let M := nuclearSubset m ν A
    let τ := nuclearSubsetOriginalLabel m ν A
    let I : A := ⟨i, by simp [A]⟩
    let J : A := ⟨j, by simp [A]⟩
    let K : A := ⟨k, by simp [A]⟩
    (∀ P : (a : A) → Configuration (nuclearFragment M τ a),
      Function.Surjective τ → I ≠ J → I ≠ K → J ≠ K →
      (∀ a : A, a = I ∨ a = J ∨ a = K) →
      (∑ a, fragmentGroundEnergy (nuclearFragment M τ a) (P a) (nuclearFragment M τ a).electrons) =
        fragmentThreshold (nuclearFragment M τ) P M.electrons →
      HasNeutralThreeSwitchRay M τ P I J K) →
    let S := {Y | groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Q m.electrons}
    JoinedIn S (F.reference i j hij) (F.reference i k hik) ∨
      JoinedIn S (F.reference i j hij) (F.reference j k hjk) := by
  intro A M τ I J K hLocal S
  classical
  have hA : A.Nonempty := ⟨I.val, I.property⟩
  have hCover (a : A) : a = I ∨ a = J ∨ a = K := by
    have ha : a.val = i ∨ a.val = j ∨ a.val = k := by
      simpa only [A, Finset.mem_insert, Finset.mem_singleton] using a.property
    exact ha.elim (fun h => Or.inl (Subtype.ext h))
      (fun h => h.elim (fun h => Or.inr (Or.inl (Subtype.ext h))) (fun h => Or.inr (Or.inr (Subtype.ext h))))
  have hIJ : I ≠ J := fun h => hij (congrArg (fun a : A => a.val) h)
  have hIK : I ≠ K := fun h => hik (congrArg (fun a : A => a.val) h)
  have hJK : J ≠ K := fun h => hjk (congrArg (fun a : A => a.val) h)
  obtain ⟨ρ, hρ, hOptP, hCount, hLevel⟩ := exists_nuclearSubsetOriginal_neutral_optimal m ν A hA Q hOpt
  let P := nuclearSubsetOriginalShapes m ν A ρ Q
  let D := fragmentThreshold (nuclearFragment M τ) P M.electrons
  let H (a : A) := fragmentGroundEnergy (nuclearFragment M τ a) (P a) (nuclearFragment M τ a).electrons
  let G₀ (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
  have hH (a : A) : H a = G₀ a.val := by
    have he := electrons_reindex_nuclei _ _ (ρ a) (fun l => congrArg m.charge (hρ a l).symm)
    dsimp only [H, G₀]
    rw [← he]
    exact (fragmentGroundEnergy_reindex_nuclei _ _ (P a) (Q a.val) (ρ a)
      (fun l => congrArg m.charge (hρ a l).symm) (fun _ => rfl) _).symm
  let JPair := {p : A × A // p.1.val ≠ p.2.val}
  letI : Fintype JPair := Fintype.ofFinite JPair
  let left (p : JPair) : A := p.val.1
  let right (p : JPair) : A := p.val.2
  let pair (p : JPair) : Finset A := {left p, right p}
  let ref (p : JPair) : Configuration m := F.reference (left p).val (right p).val p.property
  let Ready (p : JPair) (L : ℝ) (V : Configuration (nuclearSubset M τ (pair p))) : Prop :=
    ∀ (W : Configuration m) (d : ι → Spatial), (W, d) ∈ fixedShapeCentreLayouts m ν Q →
      nuclearSubsetConfiguration M (nuclearSubsetConfiguration m W ν A) τ (pair p) = V →
      AreRemoteSpectatorSites ({(left p).val, (right p).val} : Finset ι) L d → JoinedIn S W (ref p)
  have hReach (p : JPair) : ∃ R : ℝ, ∀ (X : Configuration M) (c : A → Spatial),
      (X, c) ∈ fixedShapeCentreLayouts M τ P → R ≤ dist (c (left p)) (c (right p)) → groundEnergy M X < D →
      groundEnergy (nuclearSubset M τ (pair p)) (nuclearSubsetConfiguration M X τ (pair p)) <
        H (left p) + H (right p) →
      ∃ L : ℝ, 0 < L ∧ Ready p L (nuclearSubsetConfiguration M X τ (pair p)) := by
    obtain ⟨R, hR⟩ := exists_neutralReference_reach_of_subset_template m ν A Q ρ hρ hCount F
      (a := left p) (b := right p) p.property D
    refine ⟨R, fun X c hX hc hXEnergy hPair => ?_⟩
    rw [hH, hH] at hPair
    exact hR X c hX hc hXEnergy hPair
  choose cut hCut using hReach
  let old : JPair := ⟨(I, J), hij⟩
  have hOldReady (X : Configuration M) (c : A → Spatial)
      (hX : (X, c) ∈ fixedShapeCentreLayouts M τ P) (hc : cut old ≤ dist (c I) (c J))
      (hXenergy : groundEnergy M X < D)
      (hPair : groundEnergy (nuclearSubset M τ {I, J}) (nuclearSubsetConfiguration M X τ {I, J}) < H I + H J) :
      ∃ L : ℝ, 0 ≤ L ∧ Ready old L (nuclearSubsetConfiguration M X τ {I, J}) := by
    obtain ⟨L, hL, hReady⟩ := hCut old X c hX hc hXenergy hPair
    exact ⟨L, hL.le, hReady⟩
  obtain ⟨B, hB, hStage⟩ := exists_threeFragment_reference_readiness_of_ray M τ hIJ hIK hJK hCover P
    (cut old) D (H I + H J) (Ready old) hOldReady
  let R := max 1 (max B (∑ p, max (cut p) 0))
  have hR : 1 ≤ R := le_max_left _ _
  have hBR : B ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hCutR (p : JPair) : cut p ≤ R :=
    (le_max_left _ _).trans ((Finset.single_le_sum (fun q _ => le_max_right (cut q) 0) (Finset.mem_univ p)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hLocalRay : HasNeutralThreeSwitchRay M τ P I J K :=
    hLocal P (nuclearSubsetOriginalLabel_surjective m ν hν A) hIJ hIK hJK hCover hOptP
  obtain ⟨r, T, hr, e, hRay⟩ := hLocalRay R hR
  obtain ⟨P₀, L₀, B₀, _, hL₀, _, hReady₀, _, hLayout⟩ := hStage r (hBR.trans hr)
    ((hCutR old).trans hr) e T (fun Y _ => NeutralThreeSwitchFrom M τ P I J K R Y) hRay
  obtain ⟨Y₀, c₀, hY₀, _, _, hNorm₀, _, _, hProj₀, _, hSwitch⟩ := hLayout B₀ le_rfl
  obtain ⟨b, a, W, d, hLabels, hW, hWE, hNewFar, hNewPair, hDepart⟩ := hSwitch
  have hbK : b.val ≠ K.val := by
    rcases hLabels with h | h
    · rw [h.1]; exact hik
    · rw [h.1]; exact hjk
  let new : JPair := ⟨(b, K), hbK⟩
  obtain ⟨L₁, _, hReady₁⟩ := hCut new W d hW ((hCutR new).trans hNewFar) hWE hNewPair
  obtain ⟨Y₁, c₁, hY₁, hNorm₁, hProj₁, p, hp⟩ := hDepart L₁
  have hFar₀ : AreRemoteSpectatorSites ({I, J} : Finset A) L₀ c₀ :=
    areRemoteSpectatorSites_of_third_label hCover (hL₀.trans_eq hNorm₀.symm)
  have hCover₁ (t : A) : t = b ∨ t = K ∨ t = a := by
    rcases hLabels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hCover t with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rcases hCover t with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hFar₁ : AreRemoteSpectatorSites ({b, K} : Finset A) L₁ c₁ :=
    areRemoteSpectatorSites_of_third_label hCover₁ hNorm₁
  let pairs : Fin 2 → Finset A := ![pair old, pair new]
  let clear : Fin 2 → ℝ := ![L₀, L₁]
  let refs : Fin 2 → Configuration m := ![ref old, ref new]
  let X : Fin 2 → Configuration M := ![Y₀, Y₁]
  let c : Fin 2 → A → Spatial := ![c₀, c₁]
  have hX (l : Fin 2) : (X l, c l) ∈ fixedShapeCentreLayouts M τ P := by
    fin_cases l
    · exact hY₀
    · exact hY₁
  have hFar (l : Fin 2) : AreRemoteSpectatorSites (pairs l) (clear l) (c l) := by
    fin_cases l
    · exact hFar₀
    · exact hFar₁
  have hEnd (l : Fin 2) (U : Configuration m) (v : ι → Spatial) (hU : (U, v) ∈ fixedShapeCentreLayouts m ν Q)
      (hEq : nuclearSubsetConfiguration M (nuclearSubsetConfiguration m U ν A) τ (pairs l) =
        nuclearSubsetConfiguration M (X l) τ (pairs l))
      (hRemote : AreRemoteSpectatorSites ((pairs l).image Subtype.val) (clear l) v) : JoinedIn S U (refs l) := by
    fin_cases l
    · apply hReady₀ U v hU (hEq.trans hProj₀)
      change AreRemoteSpectatorSites ((pair old).image Subtype.val) L₀ v at hRemote
      simpa only [pair, Finset.image_insert, Finset.image_singleton] using hRemote
    · apply hReady₁ U v hU (hEq.trans hProj₁)
      change AreRemoteSpectatorSites ((pair new).image Subtype.val) L₁ v at hRemote
      simpa only [pair, Finset.image_insert, Finset.image_singleton] using hRemote
  have hPath : JoinedIn S (ref old) (ref new) :=
    joinedIn_neutralReferences_of_inner_path m ν A Q ρ hρ hCount D hLevel pairs clear refs X c
      hX hFar hEnd p hp
  rcases hLabels with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hPath
  · exact Or.inr hPath

end Isomerization
