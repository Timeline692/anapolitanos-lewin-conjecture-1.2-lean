import Isomerization.FixedShapeSubsetProjections
import Isomerization.MultiClusterStrictNeutralPairReferenceConnection
import Isomerization.NuclearPairSpectatorSum

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- Agreement on a larger nuclear subset implies agreement on each
smaller subset with its original labelling. -/
theorem nuclearSubsetConfiguration_eq_of_subset
    {ι : Type*} [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    {A B : Finset ι} (hBA : B ⊆ A) {Y W : Configuration m}
    (hCore : nuclearSubsetConfiguration m W ν A = nuclearSubsetConfiguration m Y ν A) :
    nuclearSubsetConfiguration m W ν B = nuclearSubsetConfiguration m Y ν B := by
  apply Subtype.ext
  funext j
  let i := nuclearSubsetEmbedding m ν B j
  have hi : i ∈ range (nuclearSubsetEmbedding m ν A) := by
    rw [nuclearSubsetEmbedding_range]
    have hIn : i ∈ range (nuclearSubsetEmbedding m ν B) := ⟨j, rfl⟩
    rw [nuclearSubsetEmbedding_range] at hIn
    exact hBA hIn
  obtain ⟨k, hk⟩ := hi
  have h := congrArg (fun P : Configuration (nuclearSubset m ν A) => P.val k) hCore
  change W.val (nuclearSubsetEmbedding m ν A k) = Y.val (nuclearSubsetEmbedding m ν A k) at h
  rw [hk] at h
  exact h

set_option maxHeartbeats 10000000 in
/-- A strict compact path of a merged subsystem lifts between full
molecular references. Its endpoints need only the indicated inner
spectator clearance. All exterior spectator sites are put in place
after the compact path and the two endpoint clearances are known. -/
theorem joinedIn_neutralReferences_of_strictSubset_path
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (A : Finset ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (hCount : (nuclearSubset m ν A).electrons + ∑ j : NuclearSubsetSpectator A,
        (nuclearFragment m ν j.val).electrons = m.electrons)
    (D : ℝ)
    (hLevel : D + ∑ j : NuclearSubsetSpectator A,
        fragmentGroundEnergy (nuclearFragment m ν j.val) (Q j.val) (nuclearFragment m ν j.val).electrons =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (B : Fin 2 → Finset ι) (hBA : ∀ j, B j ⊆ A) (L : Fin 2 → ℝ)
    (Y : Fin 2 → Configuration m) (c : Fin 2 → ι → Spatial)
    (hShape : ∀ j, (Y j, c j) ∈ fixedShapeCentreLayouts m ν Q)
    (hInside : ∀ j i, i ∈ A → i ∉ B j → L j ≤ ‖c j i‖)
    (hSepInside : ∀ j i k, i ∈ A → k ∈ A → i ∉ B j → k ∉ B j → i ≠ k →
      L j ≤ dist (c j i) (c j k))
    (V : Fin 2 → Configuration m)
    (hEnd : ∀ j (W : Configuration m) (d : ι → Spatial), (W, d) ∈ fixedShapeCentreLayouts m ν Q →
      nuclearSubsetConfiguration m W ν (B j) = nuclearSubsetConfiguration m (Y j) ν (B j) →
      AreRemoteSpectatorSites (B j) (L j) d →
      JoinedIn {W | groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons} W (V j))
    (p : Path (nuclearSubsetConfiguration m (Y 0) ν A) (nuclearSubsetConfiguration m (Y 1) ν A))
    (hp : ∀ t, groundEnergy (nuclearSubset m ν A) (p t) < D) :
    JoinedIn {W | groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons} (V 0) (V 1) := by
  let M := nuclearSubset m ν A
  let J := NuclearSubsetSpectator A
  let Z (j : J) := Q j.val
  let n (j : J) := (nuclearFragment m ν j.val).electrons
  have hE (t : unitInterval) : fragmentGroundEnergy M (p t) M.electrons < D := by
    rw [fragmentGroundEnergy_neutral]
    exact hp t
  obtain ⟨K, hK, hLift⟩ := exists_nuclearSubsetSpectators_strict_layout_on_compact_family
    m ν A p p.continuous Z M.electrons n hCount D hE
  let R := max K (max (L 0) (L 1))
  have hKR : K ≤ R := le_max_left _ _
  have hLR (j : Fin 2) : L j ≤ R := by
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let N := ∑ j : Fin 2, ∑ k : ι, ‖c j k‖
  have hN₀ : 0 ≤ N := by dsimp only [N]; positivity
  have hN (j : Fin 2) (k : ι) : ‖c j k‖ ≤ N := calc
    _ ≤ ∑ l : ι, ‖c j l‖ := Finset.single_le_sum (fun l _ => norm_nonneg (c j l)) (Finset.mem_univ k)
    _ ≤ N := by
      dsimp only [N]
      exact Finset.single_le_sum (f := fun i : Fin 2 => ∑ l : ι, ‖c i l‖)
        (fun i _ => Finset.sum_nonneg (fun l _ => norm_nonneg (c i l))) (Finset.mem_univ j)
  obtain ⟨site, hFar, hSep⟩ := exists_far_spectator_target_sites (κ := J) (0 : Spatial) 0 (R + N)
  have hNorm (j : J) : R + N ≤ ‖site j‖ := by simpa only [dist_zero_right] using (hFar j).1
  have hBound : R ≤ R + N := le_add_of_nonneg_right hN₀
  obtain ⟨F, hF, hCore, hSpec, hEnergy⟩ := hLift site
    (fun j => hKR.trans (hBound.trans (hNorm j))) (fun _ _ h => hKR.trans (hBound.trans (hSep h)))
  let t (j : Fin 2) : unitInterval := if j = 0 then 0 else 1
  have ht₀ : t 0 = 0 := rfl
  have ht₁ : t 1 = 1 := rfl
  let d (j : Fin 2) (k : ι) := if hk : k ∈ A then c j k else site ⟨k, hk⟩
  have hCentres (j : Fin 2) (k : ι) (hk : k ∈ A) : d j k = c j k := dif_pos hk
  have hDC (j : Fin 2) (k : J) : d j k.val = site k := dif_neg k.property
  have hCoreEnd (j : Fin 2) : nuclearSubsetConfiguration m (F (t j)) ν A = nuclearSubsetConfiguration m (Y j) ν A := by
    fin_cases j
    · exact (hCore 0).trans p.source
    · exact (hCore 1).trans p.target
  have hShapeEnd (j : Fin 2) : (F (t j), d j) ∈ fixedShapeCentreLayouts m ν Q := by
    apply fixedShapeCentreLayouts_of_nuclearSubsetProjections m ν A Q (hShape j) (hCoreEnd j) (hCentres j)
    intro k
    rw [hDC j k]
    exact hSpec (t j) k
  have hMixed (j : Fin 2) (k : J) (i : ι) : L j ≤ dist (site k) (c j i) := by
    have hTri := dist_triangle (site k) (c j i) (0 : Spatial)
    rw [dist_zero_right, dist_zero_right] at hTri
    linarith only [hTri, hNorm k, hN j i, hLR j]
  have hRemote (j : Fin 2) : AreRemoteSpectatorSites (B j) (L j) (d j) := by
    constructor
    · intro k
      by_cases hk : k.val ∈ A
      · rw [hCentres j k.val hk]
        exact hInside j k.val hk k.property
      · rw [hDC j (⟨k.val, hk⟩ : J)]
        exact (hLR j).trans (hBound.trans (hNorm _))
    · intro i k hik
      have hik' : i.val ≠ k.val := fun h => hik (Subtype.ext h)
      by_cases hi : i.val ∈ A <;> by_cases hk : k.val ∈ A
      · rw [hCentres j i.val hi, hCentres j k.val hk]
        exact hSepInside j _ _ hi hk i.property k.property hik'
      · rw [hCentres j i.val hi, hDC j (⟨k.val, hk⟩ : J), dist_comm (c j i.val)]
        exact hMixed j ⟨k.val, hk⟩ i.val
      · rw [hDC j (⟨i.val, hi⟩ : J), hCentres j k.val hk]
        exact hMixed j ⟨i.val, hi⟩ k.val
      · rw [hDC j (⟨i.val, hi⟩ : J), hDC j (⟨k.val, hk⟩ : J)]
        exact (hLR j).trans (hBound.trans (hSep (fun he => hik' (congrArg (fun k : J => k.val) he))))
  have hTo (j : Fin 2) := hEnd j (F (t j)) (d j) (hShapeEnd j)
    (nuclearSubsetConfiguration_eq_of_subset m ν (hBA j) (hCoreEnd j)) (hRemote j)
  have hMiddle : JoinedIn {W | groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons}
      (F 0) (F 1) := ⟨⟨⟨F, hF⟩, rfl, rfl⟩, fun t => (hEnergy t).trans_eq hLevel⟩
  exact (hTo 0).symm.trans (hMiddle.trans (hTo 1))

end Isomerization
