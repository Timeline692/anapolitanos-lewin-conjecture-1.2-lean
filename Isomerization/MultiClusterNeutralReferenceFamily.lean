import Isomerization.ClosePairNeutralReferenceRay
import Isomerization.MultiClusterNeutralPairReferenceAbsorption
import Isomerization.MultiClusterStrictNeutralPairReferenceConnection

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- Any other strict projection of the same pair can reach this reference
once the spectators are parked beyond a bound for that projection. -/
def CanReachStrictNeutralPairReference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (a b : ι) (V : Configuration m) : Prop :=
  let A : Finset ι := {a, b}
  let M := nuclearSubset m ν A
  let D := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
    fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
  ∃ R : ℝ, ∀ (U : Configuration m) (c : ι → Spatial),
    (U, c) ∈ fixedShapeCentreLayouts m ν Q → R ≤ dist (c a) (c b) →
    groundEnergy M (nuclearSubsetConfiguration m U ν A) < D →
    ∃ L : ℝ, 0 < L ∧ ∀ (W : Configuration m) (cw : ι → Spatial),
      (W, cw) ∈ fixedShapeCentreLayouts m ν Q →
      nuclearSubsetConfiguration m W ν A = nuclearSubsetConfiguration m U ν A →
      AreRemoteSpectatorSites A L cw →
      JoinedIn {Y | groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Q m.electrons} W V

/-- A strictly bound labelled reference for each ordered pair, with a
common entrance scale and a prescribed minimum distance and clearance. -/
structure NeutralPairReferenceFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) (γ G R : ℝ) where
  scale : ℝ
  reference : ∀ (a b : ι), a ≠ b → Configuration m
  centres : ∀ (a b : ι), a ≠ b → ι → Spatial
  shape : ∀ a b h, (reference a b h, centres a b h) ∈ fixedShapeCentreLayouts m ν Q
  distance : ∀ a b h, R ≤ dist (centres a b h a) (centres a b h b)
  clearance : ∀ a b h, centres a b h ∈
    separatedPairCentreLayouts a b (dist (centres a b h a) (centres a b h b)) G
  isolatedStrict : ∀ a b h,
    groundEnergy (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m (reference a b h) ν {a, b}) <
      fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons +
        fragmentGroundEnergy (nuclearFragment m ν b) (Q b) (nuclearFragment m ν b).electrons
  strict : ∀ a b h, groundEnergy m (reference a b h) <
    fragmentThreshold (nuclearFragment m ν) Q m.electrons
  absorbs : ∀ a b h, ∀ s ≥ scale, ∀ (Y : Configuration m) (c : ι → Spatial),
    IsBufferedNeutralPairContact m ν Q a b γ s Y c →
    JoinedIn {Z | groundEnergy m Z < fragmentThreshold (nuclearFragment m ν) Q m.electrons} Y (reference a b h)
  reachable : ∀ a b h, CanReachStrictNeutralPairReference m ν Q a b (reference a b h)

set_option maxHeartbeats 7500000 in
/-- All pair references can be chosen at once with the same entrance
scale. The positive pair margin follows from the supported neutral ray. -/
theorem exists_neutralPairReferenceFamily
    {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) {γ : ℝ} (hγ : 0 < γ)
    (hOpt : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) (G R : ℝ) :
    Nonempty (NeutralPairReferenceFamily m ν Q γ G R) := by
  let J := {p : ι × ι // p.1 ≠ p.2}
  have hEach (p : J) :
      ∃ S : ℝ, ∃ (W : Configuration m) (v : ι → Spatial),
        (W, v) ∈ fixedShapeCentreLayouts m ν Q ∧
        R ≤ dist (v p.val.1) (v p.val.2) ∧
        v ∈ separatedPairCentreLayouts p.val.1 p.val.2 (dist (v p.val.1) (v p.val.2)) G ∧
        groundEnergy (nuclearSubset m ν {p.val.1, p.val.2})
          (nuclearSubsetConfiguration m W ν {p.val.1, p.val.2}) <
          fragmentGroundEnergy (nuclearFragment m ν p.val.1) (Q p.val.1) (nuclearFragment m ν p.val.1).electrons +
            fragmentGroundEnergy (nuclearFragment m ν p.val.2) (Q p.val.2) (nuclearFragment m ν p.val.2).electrons ∧
        groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons ∧
        (∀ s ≥ S, ∀ (Y : Configuration m) (c : ι → Spatial),
          IsBufferedNeutralPairContact m ν Q p.val.1 p.val.2 γ s Y c →
          JoinedIn {X | groundEnergy m X < fragmentThreshold (nuclearFragment m ν) Q m.electrons} Y W) ∧
        CanReachStrictNeutralPairReference m ν Q p.val.1 p.val.2 W := by
    obtain ⟨⟨a, b⟩, hab⟩ := p
    obtain ⟨RP, hReach⟩ := exists_neutralPair_fixedShape_referenceClearance m ν hν Q hab hOpt
    obtain ⟨S, _, hAbsorption⟩ := exists_neutralPair_fullReference_absorbs_bufferedContacts m ν hν Q hab hOpt hγ
    obtain ⟨δ, T, hδ, hT, hRay⟩ := exists_inducedClosePair_neutral_reference_ray m ν hν Q hab hOpt 1 zero_lt_one
    obtain ⟨B, _, hLayout⟩ := exists_labelled_fixedShape_pairRay_layout m ν Q hab
    let z := max T (max B (max S (max RP R)))
    let r := z ^ (16 : ℕ)
    have hzT : T ≤ z := le_max_left _ _
    have hzB : B ≤ z := (le_max_left _ _).trans (le_max_right _ _)
    have hzS : S ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hzU : max RP R ≤ z := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hzR : R ≤ z := (le_max_right _ _).trans hzU
    have hzRP : RP ≤ z := (le_max_left _ _).trans hzU
    have hz : 1 ≤ z := hT.trans hzT
    have hzr : z ≤ r := by simpa only [pow_one] using pow_le_pow_right₀ hz (by decide : 1 ≤ (16 : ℕ))
    have hr : 0 < r := zero_lt_one.trans_le (hz.trans hzr)
    obtain ⟨e, hDir⟩ := hRay z hzT
    have hNorm : ‖r • e.val‖ = r := by rw [norm_smul, e.property, mul_one, Real.norm_of_nonneg hr.le]
    obtain ⟨Y, c, hSep, _, hY⟩ := hLayout (r • e.val) (hNorm.symm ▸ hzB.trans hzr)
    have hDist : dist (c a) (c b) = r := by rw [dist_comm, dist_eq_norm, hSep, hNorm]
    have hPair := (hDir Y c hY hSep).2.trans_le (sub_le_self _ (div_nonneg hδ.le (by positivity)))
    obtain ⟨LT, _, hReady⟩ := hReach Y c hY (hDist.symm ▸ hzRP.trans hzr) hPair
    let G' := max G ((LT + ‖c a‖) / r)
    obtain ⟨W, v, hW, hCore, ha, hb, hClear, hEnergy, hAbsorb⟩ :=
      hAbsorption Y c hY (hDist.symm ▸ hzS.trans hzr) hPair G'
    have hvDist : dist (v a) (v b) = r := by rw [ha, hb, hDist]
    have hV : v ∈ separatedPairCentreLayouts a b r G' := hDist ▸ hClear
    have hBudget : LT + ‖v a‖ ≤ G' * r := by
      rw [ha]
      exact (div_le_iff₀ hr).mp (le_max_right _ _)
    have hSite := areRemoteSpectatorSites_of_pairClearance hV hBudget
    refine ⟨S, W, v, hW, hvDist.symm ▸ hzR.trans hzr, ?_, ?_, hEnergy, hAbsorb,
      RP, hReady W v hW hCore hSite⟩
    · rw [hvDist]
      exact ⟨hV.1, fun j k hjk h₁ h₂ =>
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le).trans (hV.2 j k hjk h₁ h₂)⟩
    · rw [hCore]; exact hPair
  classical
  choose S W v hShape hDistance hClear hIso hStrict hAbsorb hReach using hEach
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let j₀ : J := ⟨(a, b), hab⟩
  let T := Finset.univ.sup' (⟨j₀, Finset.mem_univ _⟩ : (Finset.univ : Finset J).Nonempty) S
  have hST (j : J) : S j ≤ T := Finset.le_sup' S (Finset.mem_univ j)
  exact ⟨⟨T, fun a b h => W ⟨(a, b), h⟩, fun a b h => v ⟨(a, b), h⟩,
    fun a b h => hShape ⟨(a, b), h⟩, fun a b h => hDistance ⟨(a, b), h⟩,
    fun a b h => hClear ⟨(a, b), h⟩, fun a b h => hIso ⟨(a, b), h⟩,
    fun a b h => hStrict ⟨(a, b), h⟩, fun a b h s hs => hAbsorb ⟨(a, b), h⟩ s ((hST _).trans hs),
    fun a b h => hReach ⟨(a, b), h⟩⟩⟩

end Isomerization
