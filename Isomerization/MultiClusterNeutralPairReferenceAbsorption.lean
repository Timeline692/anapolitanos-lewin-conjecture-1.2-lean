import Isomerization.ClosePairNeutralFullReferenceLayout
import Isomerization.MultiClusterNeutralPairReferenceConnection

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

set_option maxHeartbeats 5500000 in
/-- Keeping a strict template's exact isolated pair, one sufficiently
clear full reference absorbs all buffered neutral contacts of that pair. -/
theorem exists_neutralPair_fullReference_absorbs_bufferedContacts
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {a b : ι} (hab : a ≠ b)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    {γ : ℝ} (hγ : 0 < γ) :
    let A : Finset ι := {a, b}
    let M := nuclearSubset m ν A
    let D := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
      fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ S : ℝ, 4 ≤ S ∧ ∀ (T : Configuration m) (d : ι → Spatial),
      (T, d) ∈ fixedShapeCentreLayouts m ν Q → S ≤ dist (d a) (d b) →
      groundEnergy M (nuclearSubsetConfiguration m T ν A) < D →
      ∀ G : ℝ, ∃ (W : Configuration m) (v : ι → Spatial),
        (W, v) ∈ fixedShapeCentreLayouts m ν Q ∧
        nuclearSubsetConfiguration m W ν A = nuclearSubsetConfiguration m T ν A ∧
        v a = d a ∧ v b = d b ∧
        v ∈ separatedPairCentreLayouts a b (dist (d a) (d b)) G ∧
        groundEnergy m W < E ∧
        ∀ s ≥ S, ∀ (Y : Configuration m) (c : ι → Spatial),
          IsBufferedNeutralPairContact m ν Q a b γ s Y c →
          JoinedIn {X | groundEnergy m X < E} Y W := by
  intro A M D E
  obtain ⟨S, hS, hConnect⟩ :=
    exists_joinedIn_bufferedNeutral_to_strictPairReference m ν hν Q hab hOpt hγ
  refine ⟨S, hS, fun T d hT hFar hStrict G => ?_⟩
  obtain ⟨L, _, hAbsorb⟩ := hConnect T d hT hFar hStrict
  let r := dist (d a) (d b)
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 4).trans_le (hS.trans hFar)
  let G' := max G ((L + ‖d a‖) / r)
  have hG : G ≤ G' := le_max_left _ _
  have hBuffer : L + ‖d a‖ ≤ G' * r := (div_le_iff₀ hr).mp (le_max_right _ _)
  obtain ⟨W, v, hW, hPair, ha, hb, hClear, hEnergy⟩ :=
    exists_neutralPair_fullLayout_with_spectatorClearance m ν Q hab hOpt T d hT G' hStrict
  let J := NuclearSubsetSpectator A
  let cRef (j : J) := v j.val
  have hApart (j : J) (k : ι) (hjk : j.val ≠ k) :
      G' * r ≤ dist (cRef j) (v k) :=
    hClear.2 j.val k hjk
      (fun h => j.property (Finset.mem_insert.mpr (Or.inl (congrArg Prod.fst h))))
      (fun h => j.property (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (congrArg Prod.fst h)))))
  have hNorm (j : J) : L ≤ ‖cRef j‖ := by
    have hApartA := hApart j a (fun he => j.property (by simp [A, he]))
    rw [ha] at hApartA
    have hTri := dist_triangle (cRef j) 0 (d a)
    rw [dist_zero_right, dist_zero_left] at hTri
    linarith only [hApartA, hTri, hBuffer]
  have hSep : Pairwise fun j k : J => L ≤ dist (cRef j) (cRef k) := by
    intro j k hjk
    have hDist := hApart j k.val (fun h => hjk (Subtype.ext h))
    have hLr : L ≤ G' * r := (le_add_of_nonneg_right (norm_nonneg _)).trans hBuffer
    exact hLr.trans hDist
  have hSpec (j : J) : nuclearFragmentConfiguration m W ν j.val =
      translate (nuclearFragment m ν j.val) (cRef j) (Q j.val) :=
    hW j.val
  have hClear' : v ∈ separatedPairCentreLayouts a b r G :=
    ⟨hClear.1, fun j k hjk hjkab hjkba =>
      (mul_le_mul_of_nonneg_right hG hr.le).trans (hClear.2 j k hjk hjkab hjkba)⟩
  exact ⟨W, v, hW, hPair, ha, hb, hClear', hEnergy, hAbsorb cRef hNorm hSep W hPair hSpec⟩

end Isomerization
