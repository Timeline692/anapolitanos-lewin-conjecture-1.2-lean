import Isomerization.Dissociation
import Isomerization.FragmentTrialContinuity
import Isomerization.MultiClusterTrial
import Isomerization.NuclearFragments

open Set Metric
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- A common trial radius works simultaneously for all fragments and all
occupations up to the total electron count. -/
theorem exists_uniform_occupation_trial_radius_on_compact (m : ι → Molecule)
    {K : Set (∀ a, Configuration (m a))} (hK : IsCompact K) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y ∈ K, ∀ (a : ι) (k : ℕ), k ≤ n →
      ∃ ψ : Spinor k, testState ψ ∧ fragmentEnergyForm (m a) (Y a) k ψ <
        fragmentGroundEnergy (m a) (Y a) k + ε ∧
        ∀ s x, ψ s x ≠ 0 → ∀ i, ‖x i‖ ≤ B := by
  have hex (a : ι) (j : Fin (n + 1)) :=
    exists_uniform_fragment_trial_radius_on_compact (m a)
      (hK.image (continuous_apply (A := fun b => Configuration (m b)) a)) j.val hε
  choose R hR hTrial using hex
  let B := ∑ a, ∑ j, R a j
  refine ⟨B, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => hR a j, ?_⟩
  intro Y hY a k hk
  let j : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  obtain ⟨ψ, hψ, hE, hSupp⟩ := hTrial a j (Y a) (mem_image_of_mem (fun Q => Q a) hY)
  refine ⟨ψ, hψ, hE, fun s x h i => (hSupp s x h i).trans ?_⟩
  exact (Finset.single_le_sum (fun l _ => hR a l) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun l _ => hR b l) (Finset.mem_univ a))

theorem exists_uniform_nuclear_radius_on_compact (m : ι → Molecule)
    {K : Set (∀ a, Configuration (m a))} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Q ∈ K, ∀ a i, ‖(Q a).val i‖ ≤ B := by
  have hex (a : ι) (i : Fin (m a).nuclei) :
      ∃ R : ℝ, ∀ Q ∈ K, ‖(Q a).val i‖ ≤ R := by
    have hc : Continuous (fun Q : ∀ b, Configuration (m b) => (Q a).val i) :=
      (continuous_apply i).comp
        (continuous_subtype_val.comp (continuous_apply (A := fun b => Configuration (m b)) a))
    exact hK.exists_bound_of_continuousOn hc.continuousOn
  choose R hR using hex
  let B := ∑ a, ∑ i, max 0 (R a i)
  refine ⟨B, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => le_max_left _ _, ?_⟩
  intro Q hQ a i
  calc
    _ ≤ R a i := hR a i Q hQ
    _ ≤ max 0 (R a i) := le_max_right _ _
    _ ≤ ∑ j, max 0 (R a j) := Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ i)
    _ ≤ B := by
      dsimp only [B]
      exact Finset.single_le_sum
        (f := fun b : ι => ∑ j : Fin (m b).nuclei, max 0 (R b j))
        (fun b _ => Finset.sum_nonneg fun j _ => le_max_left 0 (R b j)) (Finset.mem_univ a)

theorem distance_between_closedBalls {B d : ℝ} {a b x y : Spatial}
    (hab : 2 * B + d ≤ dist a b) (hx : x ∈ closedBall a B) (hy : y ∈ closedBall b B) :
    d ≤ dist x y := by
  have h := dist_triangle4 a x y b
  rw [dist_comm a x] at h
  linarith only [hab, h, mem_closedBall.mp hx, mem_closedBall.mp hy]

omit [Fintype ι] in
theorem nuclei_mem_translated_cluster_balls (m : Molecule)
    (ν : Fin m.nuclei → ι) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (Y : Configuration m) (c : ι → Spatial) {B : ℝ}
    (hQ : ∀ a i, ‖(Q a).val i‖ ≤ B)
    (hY : ∀ a, nuclearFragmentConfiguration m Y ν a =
      translate (nuclearFragment m ν a) (c a) (Q a)) :
    ∀ j, Y.val j ∈ closedBall (c (ν j)) B := by
  intro j
  let a := ν j
  let S := nuclearFragmentIndices m ν a
  have hj : j ∈ S := (mem_nuclearFragmentIndices m ν a j).mpr rfl
  obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨j, hj⟩
  have he : nuclearFragmentEmbedding m ν a i = j := congrArg Subtype.val hi
  have hcoord : Y.val j = (Q a).val i + c a := by
    rw [← he, ← nuclearFragmentConfiguration_apply, hY a]
    rfl
  apply mem_closedBall.mpr
  change dist (Y.val j) (c a) ≤ B
  rw [hcoord, dist_eq_norm, add_sub_cancel_right]
  exact hQ a i

/-- The separated configuration attains the isolated-fragment threshold
up to any prescribed accuracy, uniformly on compact internal geometries. -/
theorem fragmentGroundEnergy_le_clusterThreshold_on_compact [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Q a)) →
      (Pairwise fun a b => L ≤ dist (c a) (c b)) →
      fragmentGroundEnergy m Y n ≤ fragmentThreshold (nuclearFragment m ν) Q n + ε := by
  classical
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let δ : ℝ := (ε / 2) / (Fintype.card ι : ℝ)
  have hε₂ : 0 < ε / 2 := by positivity
  have hδ : 0 < δ := div_pos hε₂ hcard
  obtain ⟨R, hR, hTrial⟩ := exists_uniform_occupation_trial_radius_on_compact
    (nuclearFragment m ν) hK n hδ
  obtain ⟨T, _, hNuclear⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let B := max R T
  have hB : 0 ≤ B := hR.trans (le_max_left _ _)
  let D : ℝ := (Fintype.card ι : ℝ) * ((n : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let d : ℝ := D / (ε / 2) + 1
  have hd : 0 < d := by dsimp only [d]; positivity
  refine ⟨2 * B + d, by positivity, ?_⟩
  intro Q hQ Y c hY hcenter
  let E (a : ι) (k : ℕ) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) k
  obtain ⟨allocation, hallocation⟩ := dissociationThreshold_attained E n
  let occ (a : ι) := allocation.val a
  have hocc : (∑ a, occ a) = n := allocation.property
  have hocc_le (a : ι) : occ a ≤ n :=
    (Finset.single_le_sum (fun b _ => Nat.zero_le (occ b)) (Finset.mem_univ a)).trans_eq hocc
  choose ψ hψ heψ hSupp using fun a => hTrial Q hQ a (occ a) (hocc_le a)
  let region (a : ι) := closedBall (c a) B
  let φ (a : ι) := translateSpinor (c a) (ψ a)
  have hφ (a : ι) : testState (φ a) := translateSpinor_testState (hψ a) (c a)
  have hclosed (a : ι) : IsClosed (region a) := isClosed_closedBall
  have hN (j : Fin m.nuclei) : Y.val j ∈ region (ν j) :=
    nuclei_mem_translated_cluster_balls m ν Q Y c
      (fun a i => (hNuclear Q hQ a i).trans (le_max_right _ _)) hY j
  have hdist (a b : ι) (hab : a ≠ b) (x : Spatial) (hx : x ∈ region a)
      (y : Spatial) (hy : y ∈ region b) : d ≤ dist x y :=
    distance_between_closedBalls (hcenter hab) hx hy
  have hS (a : ι) (s) (x) (hx : φ a s x ≠ 0) (i) : x i ∈ region a := by
    exact mem_closedBall.mpr (((translateSpinor_support_le (c a) (hSupp a)) s x hx i).trans
      (le_max_left _ _))
  obtain ⟨v, hv, hE⟩ := exists_multiCluster_trial_energy_le m Y ν region hclosed hN hd hdist
    occ φ hφ hS
  have h := (fragmentGroundEnergy_le_trial m Y hv).trans hE
  rw [hocc] at h
  have htrans (a : ι) :
      fragmentEnergyForm (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) (occ a) (φ a) =
        fragmentEnergyForm (nuclearFragment m ν a) (Q a) (occ a) (ψ a) := by
    rw [hY a]
    exact fragmentEnergyForm_translate (nuclearFragment m ν a) (Q a) (c a) (hψ a)
  simp only [htrans] at h
  have hsum : (∑ a, fragmentEnergyForm (nuclearFragment m ν a) (Q a) (occ a) (ψ a)) ≤
      fragmentThreshold (nuclearFragment m ν) Q n + ε / 2 := by
    calc
      _ ≤ ∑ a, (E a (occ a) + δ) := Finset.sum_le_sum fun a _ => (heψ a).le
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (∑ a, E a (allocation.val a)) +
          ↑(Fintype.card ι) * ((ε / 2) / (Fintype.card ι : ℝ)) = _
        rw [hallocation, mul_comm (Fintype.card ι : ℝ), div_mul_cancel₀ _ hcard.ne']
        rfl
  have herr : (Fintype.card ι : ℝ) * (((n : ℝ) ^ 2 + (m.electrons : ℝ) ^ 2) / d) ≤ ε / 2 := by
    rw [← mul_div_assoc]
    change D / d ≤ ε / 2
    apply (div_le_iff₀ hd).mpr
    calc
      D = (ε / 2) * (D / (ε / 2)) := by
        rw [mul_comm, div_mul_cancel₀ _ hε₂.ne']
      _ ≤ (ε / 2) * d :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε₂.le
  linarith only [h, hsum, herr]

/-- The matching upper bound for each fixed family of internal geometries. -/
theorem fragmentGroundEnergy_le_clusterThreshold_at_separation [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (Q a)) →
      (Pairwise fun a b => L ≤ dist (c a) (c b)) →
      fragmentGroundEnergy m Y n ≤ fragmentThreshold (nuclearFragment m ν) Q n + ε := by
  obtain ⟨L, hL, h⟩ := fragmentGroundEnergy_le_clusterThreshold_on_compact m ν n
    (K := {Q}) isCompact_singleton hε
  exact ⟨L, hL, h Q (mem_singleton Q)⟩

end Isomerization
