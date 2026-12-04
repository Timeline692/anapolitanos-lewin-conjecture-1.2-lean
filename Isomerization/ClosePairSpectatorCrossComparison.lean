import Isomerization.AssignedPairCrossComparison
import Isomerization.SpinorProductTensor

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

private theorem norm_spinorAmbientProduct_of_unit {n : ℕ} (S : Finset (Fin n))
    (a : FermionAmbientL2 S.card) (b : FermionAmbientL2 (n - S.card))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖spinorAmbientProduct S a b‖ = 1 := by
  rw [← (spinorL2ClusterSplit S).norm_map, spinorL2ClusterSplit_product, norm_l2ProductTensor,
    (spinorAmbientL2ToL2 S.card).norm_map, (spinorAmbientL2ToL2 (n - S.card)).norm_map, ha, hb, mul_one]

private theorem norm_spinorAmbientProduct_sub_le {n : ℕ} (S : Finset (Fin n))
    (a a' : FermionAmbientL2 S.card) (b b' : FermionAmbientL2 (n - S.card)) :
    ‖spinorAmbientProduct S a' b' - spinorAmbientProduct S a b‖ ≤
      ‖a' - a‖ * ‖b'‖ + ‖a‖ * ‖b' - b‖ := by
  let A := spinorAmbientL2ToL2 S.card
  let B := spinorAmbientL2ToL2 (n - S.card)
  rw [← (spinorL2ClusterSplit S).norm_map, map_sub, spinorL2ClusterSplit_product, spinorL2ClusterSplit_product]
  change ‖l2ProductTensor (A a') (B b') - l2ProductTensor (A a) (B b)‖ ≤ _
  have hLeft := (l2ProductTensorRight (B b')).map_sub (A a') (A a)
  have hRight := (l2ProductTensorLeft (A a)).map_sub (B b') (B b)
  simp only [l2ProductTensorRight_apply, l2ProductTensorLeft_apply] at hLeft hRight
  rw [show l2ProductTensor (A a') (B b') - l2ProductTensor (A a) (B b) =
      l2ProductTensor (A a' - A a) (B b') + l2ProductTensor (A a) (B b' - B b) by
    rw [hLeft, hRight]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_l2ProductTensor, norm_l2ProductTensor, ← A.map_sub, ← B.map_sub,
    A.norm_map, A.norm_map, B.norm_map, B.norm_map]

private theorem spinorAmbientProduct_ae_zero_of_support {n : ℕ} (S : Finset (Fin n))
    (a : FermionAmbientL2 S.card) (b : FermionAmbientL2 (n - S.card))
    {L : Set (Positions S.card)} {K : Set (Positions (n - S.card))} {U : Set (Positions n)}
    (ha : ∀ s : Spins S.card, ∀ᵐ x : Positions S.card ∂volume, x ∉ L → a s x = 0)
    (hb : ∀ s : Spins (n - S.card), ∀ᵐ x : Positions (n - S.card) ∂volume, x ∉ K → b s x = 0)
    (hMap : ∀ x, (electronicClusterFinSplit S x).1 ∈ L → (electronicClusterFinSplit S x).2 ∈ K → x ∈ U) :
    ∀ s : Spins n, ∀ᵐ x : Positions n ∂volume, x ∉ U → spinorAmbientProduct S a b s x = 0 := by
  intro s
  have hSplit := (measurePreserving_electronicClusterFinSplit S).quasiMeasurePreserving
  have hFst := Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure (Positions S.card))) (ν := (volume : Measure (Positions (n - S.card))))
  have hSnd := Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (Positions S.card))) (ν := (volume : Measure (Positions (n - S.card))))
  filter_upwards [spinorAmbientProduct_ae S a b s,
    (hFst.comp hSplit).ae (ha (electronicClusterSpinSplit S s).1),
    (hSnd.comp hSplit).ae (hb (electronicClusterSpinSplit S s).2)] with x hx hL hK hxU
  rw [hx]
  change a (electronicClusterSpinSplit S s).1 (electronicClusterFinSplit S x).1 *
    b (electronicClusterSpinSplit S s).2 (electronicClusterFinSplit S x).2 = 0
  by_cases hxL : (electronicClusterFinSplit S x).1 ∈ L
  · exact mul_eq_zero.mpr (Or.inr (hK (fun hxK => hxU (hMap x hxL hxK))))
  · exact mul_eq_zero.mpr (Or.inl (hL hxL))

set_option maxHeartbeats 6500000 in
/-- The true selected-pair expectation of a correlated old pair with
its independent spectator transfers to the clipped expectation of their
normalized replacements. The norm losses of the two factors add. -/
theorem abs_assignedPairCrossExpectation_spinorAmbientProduct_sub_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (σ : Fin n → ι) (a b : ι) (S : Finset (Fin n))
    {R r F : ℝ} (hR : 0 ≤ R) (hr : r ≤ R) (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u u' : FermionAmbientL2 S.card) (v v' : FermionAmbientL2 (n - S.card))
    (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    {L : Set (Positions S.card)} {K : Set (Positions (n - S.card))}
    (hL : ∀ s : Spins S.card, ∀ᵐ x : Positions S.card ∂volume, x ∉ L → u s x = 0)
    (hK : ∀ s : Spins (n - S.card), ∀ᵐ x : Positions (n - S.card) ∂volume, x ∉ K → v s x = 0)
    (hCell : ∀ x, (electronicClusterFinSplit S x).1 ∈ L → (electronicClusterFinSplit S x).2 ∈ K →
      x ∈ clusterAssignmentCell r c σ) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    let B := (2 / F) * A a * A b
    let U := spinorAmbientProduct S u v
    let V := spinorAmbientProduct S u' v'
    |(∑ s : Spins n, ∫ x, assignedFragmentPairClippedCross m Y ν R c σ a b x * ‖V s x‖ ^ 2) -
      (∑ s : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a b * ‖U s x‖ ^ 2)| ≤
      2 * B * (‖u' - u‖ + ‖v' - v‖) := by
  intro A B U V
  have hB : 0 ≤ B := by dsimp only [B, A]; positivity
  have hNorm : ‖V - U‖ ≤ ‖u' - u‖ + ‖v' - v‖ := by
    simpa only [U, V, hu, hv', mul_one, one_mul] using norm_spinorAmbientProduct_sub_le S u u' v v'
  have hCompare := abs_assignedPairCrossExpectation_sub_le m Y ν c σ a b hR hr hF hRF hFar hY U V
    (norm_spinorAmbientProduct_of_unit S u v hu hv) (norm_spinorAmbientProduct_of_unit S u' v' hu' hv')
    (spinorAmbientProduct_ae_zero_of_support S u v hL hK hCell) 1 norm_one
  exact (by simpa only [one_smul] using hCompare :
    |(∑ s : Spins n, ∫ x, assignedFragmentPairClippedCross m Y ν R c σ a b x * ‖V s x‖ ^ 2) -
      (∑ s : Spins n, ∫ x, assignedFragmentCrossCoulomb m Y ν σ x a b * ‖U s x‖ ^ 2)| ≤
      2 * B * ‖V - U‖).trans (mul_le_mul_of_nonneg_left hNorm (by positivity))

end Isomerization
