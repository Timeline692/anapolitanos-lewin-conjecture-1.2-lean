import Isomerization.NeutralThreeFragmentReferenceEntrance
import Isomerization.ClosePairSpectatorRawEntranceBound

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

open private sum_three_reference_labels from Isomerization.NeutralThreeFragmentReferenceContact in
set_option maxRecDepth 12500 in
set_option maxHeartbeats 10500000 in
/-- At a sufficiently distant initial spectator site, the original
normalized factors have a strictly subthreshold sum including the full
signed raw cross estimate. The strict isolated pair margin is retained. -/
theorem exists_neutralThreeFragment_reference_raw_entrance_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ l, Configuration (nuclearFragment m ν l))
    (hOpt : (∑ l, fragmentGroundEnergy (nuclearFragment m ν l) (Q l) (nuclearFragment m ν l).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let M := nuclearSubset m ν {i, j}
    let N := nuclearFragment m ν k
    let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    let q := neutralFragmentAllocation m ν
    let A (a : ι) := ((nuclearFragment m ν a).electrons : ℝ) + q.val a
    ∃ δ Z L : ℝ, 0 < δ ∧ 1 ≤ Z ∧ 1 ≤ L ∧ ∀ z ≥ Z, ∃ e : {e : Spatial // ‖e‖ = 1},
      ∀ (Y : Configuration m) (c : ι → Spatial), (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
        c j - c i = z ^ (16 : ℕ) • e.val →
        L * z ^ (96 : ℕ) ≤ dist (c i) (c k) → L * z ^ (96 : ℕ) ≤ dist (c j) (c k) →
        (∀ l, dist (Y.val l) (c (ν l)) ≤ z / 32) ∧
        groundEnergy M (nuclearSubsetConfiguration m Y ν {i, j}) < F i + F j ∧
        ∃ (ψ : Spinor M.electrons) (χ : Spinor N.electrons), testState ψ ∧ testState χ ∧
          (∀ t x, ψ t x ≠ 0 → x ∈ clusterOccupationSector (z / 32) (c ∘ closePairFragmentLabel i j)
            (neutralFragmentAllocation M (nuclearSubsetInsertLabel m ν i {j}))) ∧
          (∀ t x, χ t x ≠ 0 → ∀ l, dist (x l) (c k) < z / 32) ∧
          fragmentEnergyForm M (nuclearSubsetConfiguration m Y ν {i, j}) M.electrons ψ <
            F i + F j - 2 * δ / z ^ (96 : ℕ) ∧
          fragmentEnergyForm N (nuclearFragmentConfiguration m Y ν k) N.electrons χ <
            F k + (δ / 2) / z ^ (96 : ℕ) ∧
          fragmentEnergyForm M (nuclearSubsetConfiguration m Y ν {i, j}) M.electrons ψ +
            fragmentEnergyForm N (nuclearFragmentConfiguration m Y ν k) N.electrons χ +
            (2 / (L * z ^ (96 : ℕ))) * (A i + A j) * A k < E - δ / z ^ (96 : ℕ) := by
  intro M N F E q A
  obtain ⟨δ, Z, L₀, hδ, hZ, hL₀, hRay⟩ :=
    exists_neutralThreeFragment_reference_entrance_factors m ν hν hij hik hjk hCover Q hOpt
  let C := 2 * ((m.electrons : ℝ) + m.electrons) ^ (2 : ℕ)
  let L := max L₀ (2 * C / δ)
  have hL : 1 ≤ L := hL₀.trans (le_max_left _ _)
  have hSum : F i + F j + F k = E := (sum_three_reference_labels hij hik hjk hCover F).symm.trans hOpt
  refine ⟨δ, Z, L, hδ, hZ, hL, fun z hz => ?_⟩
  have hz₀ : 0 < z := zero_lt_one.trans_le (hZ.trans hz)
  have hzP : 0 < z ^ (96 : ℕ) := pow_pos hz₀ _
  have hD : 0 < L * z ^ (96 : ℕ) := mul_pos (zero_lt_one.trans_le hL) hzP
  obtain ⟨e, hDir⟩ := hRay z hz
  refine ⟨e, fun Y c hY hSep hIK hJK => ?_⟩
  have hMono : L₀ * z ^ (96 : ℕ) ≤ L * z ^ (96 : ℕ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hzP.le
  obtain ⟨hNuc, ψ, χ, hψ, hχ, hψSupp, hχSupp, hψE, hχE⟩ := hDir Y c hY hSep (hMono.trans hIK) (hMono.trans hJK)
  have hOld := groundEnergy_le_trial M (nuclearSubsetConfiguration m Y ν {i, j}) hψ
  rw [← fragmentEnergyForm_neutral _ _ hψ] at hOld
  have hPair : groundEnergy M (nuclearSubsetConfiguration m Y ν {i, j}) < F i + F j :=
    hOld.trans_lt (hψE.trans_le (sub_le_self _ (by positivity)))
  have hCross := occupationCoulomb_crossBudget_of_pair m ν q (k := k) hij hD
  have hCost : C / (L * z ^ (96 : ℕ)) ≤ (δ / 2) / z ^ (96 : ℕ) := by
    have hMult := (div_le_iff₀ hδ).mp (show 2 * C / δ ≤ L from le_max_right _ _)
    have hBound : C ≤ L * (δ / 2) := by nlinarith only [hMult]
    apply (div_le_div_iff₀ hD hzP).mpr
    calc
      C * z ^ (96 : ℕ) ≤ L * (δ / 2) * z ^ (96 : ℕ) := mul_le_mul_of_nonneg_right hBound hzP.le
      _ = δ / 2 * (L * z ^ (96 : ℕ)) := by ring
  have hCost' := hCross.trans hCost
  dsimp only [A] at hCost' ⊢
  refine ⟨hNuc, hPair, ψ, χ, hψ, hχ, hψSupp, hχSupp, hψE, hχE, ?_⟩
  have hTwo : 2 * δ / z ^ (96 : ℕ) = 4 * ((δ / 2) / z ^ (96 : ℕ)) := by ring
  have hHalf : δ / z ^ (96 : ℕ) = 2 * ((δ / 2) / z ^ (96 : ℕ)) := by ring
  linarith only [hψE, hχE, hCost', hSum, hTwo, hHalf]

end Isomerization
