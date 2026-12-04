import Isomerization.NeutralThreeFragmentReferenceContact

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 12500 in
set_option maxHeartbeats 9000000 in
/-- The initial configuration on the three-fragment reference ray has
normalized supported factors with the strict old-pair margin and an
independent spectator at its original distant site. Their support and
energies are retained when the reference spectator is translated. -/
theorem exists_neutralThreeFragment_reference_entrance_factors
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ l, Configuration (nuclearFragment m ν l))
    (hOpt : (∑ l, fragmentGroundEnergy (nuclearFragment m ν l) (Q l) (nuclearFragment m ν l).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let M := nuclearSubset m ν {i, j}
    let N := nuclearFragment m ν k
    let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
    ∃ δ Z L : ℝ, 0 < δ ∧ 1 ≤ Z ∧ 1 ≤ L ∧ ∀ z ≥ Z, ∃ e : {e : Spatial // ‖e‖ = 1},
      ∀ (Y : Configuration m) (c : ι → Spatial), (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
        c j - c i = z ^ (16 : ℕ) • e.val →
        L * z ^ (96 : ℕ) ≤ dist (c i) (c k) → L * z ^ (96 : ℕ) ≤ dist (c j) (c k) →
        (∀ l, dist (Y.val l) (c (ν l)) ≤ z / 32) ∧
        ∃ (ψ : Spinor M.electrons) (χ : Spinor N.electrons), testState ψ ∧ testState χ ∧
          (∀ t x, ψ t x ≠ 0 → x ∈ clusterOccupationSector (z / 32) (c ∘ closePairFragmentLabel i j)
            (neutralFragmentAllocation M (nuclearSubsetInsertLabel m ν i {j}))) ∧
          (∀ t x, χ t x ≠ 0 → ∀ l, dist (x l) (c k) < z / 32) ∧
          fragmentEnergyForm M (nuclearSubsetConfiguration m Y ν {i, j}) M.electrons ψ <
            F i + F j - 2 * δ / z ^ (96 : ℕ) ∧
          fragmentEnergyForm N (nuclearFragmentConfiguration m Y ν k) N.electrons χ <
            F k + (δ / 2) / z ^ (96 : ℕ) := by
  intro M N F
  obtain ⟨δ, Z, L, hδ, hZ, hL, hFirst⟩ :=
    exists_neutralThreeFragment_reference_first_contact m ν hν hij hik hjk hCover Q hOpt
  refine ⟨δ, Z, L, hδ, hZ, hL, fun z hz => ?_⟩
  obtain ⟨e, hRay⟩ := hFirst z hz
  refine ⟨e, fun Y c hY hDir hIK hJK => ?_⟩
  obtain ⟨b, v, W, _, _, hPlace, hCore, _, _, _, hNuc, _, _, ψ, χ, hψ, hχ,
    hψSupp, hχSupp, hψE, hχE⟩ := hRay Y c hY hDir hIK hJK
  let d := ionicMovedCentres c k v
  have hd (a : ι) : d a = c a + if a = k then v else 0 := by
    by_cases h : a = k <;> simp [d, ionicMovedCentres, h]
  have hNucY (l : Fin m.nuclei) : dist (Y.val l) (c (ν l)) ≤ z / 32 := by
    have h := hNuc l
    change dist (W.val l) (d (ν l)) ≤ z / 32 at h
    rwa [hPlace l, hd (ν l), dist_add_right] at h
  let χ' := translateSpinor (-v) χ
  refine ⟨hNucY, ψ, χ', hψ, translateSpinor_testState hχ (-v), ?_, ?_, ?_, ?_⟩
  · have hCentres : d ∘ closePairFragmentLabel i j = c ∘ closePairFragmentLabel i j := by
      funext t
      cases t
      · change d i = c i
        rw [hd i, if_neg hik, add_zero]
      · change d j = c j
        rw [hd j, if_neg hjk, add_zero]
    intro t x hx
    have h := hψSupp t x hx
    change x ∈ clusterOccupationSector (z / 32) (d ∘ closePairFragmentLabel i j)
      (neutralFragmentAllocation M (nuclearSubsetInsertLabel m ν i {j})) at h
    rwa [hCentres] at h
  · intro t x hx l
    have hx' : χ t (x + fun _ => v) ≠ 0 := by simpa only [χ', translateSpinor, neg_neg] using hx
    have h := hχSupp t (x + fun _ => v) hx' l
    change dist (x l + v) (d k) < z / 32 at h
    rwa [hd k, if_pos rfl, dist_add_right] at h
  · change fragmentEnergyForm M (nuclearSubsetConfiguration m W ν {i, j}) M.electrons ψ <
      F i + F j - 2 * δ / z ^ (96 : ℕ) at hψE
    rwa [hCore] at hψE
  have hRigid : nuclearFragmentConfiguration m Y ν k =
      translate N (-v) (nuclearFragmentConfiguration m W ν k) := by
    apply Subtype.ext
    funext l
    let p := nuclearFragmentEmbedding m ν k l
    change Y.val p = W.val p + -v
    rw [hPlace p, if_pos (nuclearFragmentEmbedding_label m ν k l), add_assoc, add_neg_cancel, add_zero]
  rw [hRigid, fragmentEnergyForm_translate _ _ _ hχ]
  exact hχE

end Isomerization
