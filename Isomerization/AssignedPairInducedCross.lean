import Isomerization.AssignedPairCrossComparison
import Isomerization.ClosePairCompactShapes
import Isomerization.PhysicalMultipoleBound

open Set Metric
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

private def nuclearFragmentFiberEquiv {ι : Type*} (m : Molecule)
    (ν : Fin m.nuclei → ι) (a : ι) : Fin (nuclearFragment m ν a).nuclei ≃ {i // ν i = a} :=
  ((nuclearFragmentIndices m ν a).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.subtypeEquivRight fun i => mem_nuclearFragmentIndices m ν a i)

private def assignedParticleFiberEquiv {ι : Type*} [Fintype ι] {n : ℕ} (m : Molecule)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (a : ι) :
    ({i // ν i = a} ⊕ {j // σ j = a}) ≃ (assignedCoulombParticleIndices m ν σ a) where
  toFun
    | .inl i => ⟨.inl i.val, (mem_assignedCoulombParticleIndices m ν σ a _).mpr i.property⟩
    | .inr j => ⟨.inr j.val, (mem_assignedCoulombParticleIndices m ν σ a _).mpr j.property⟩
  invFun p := match h : p.val with
    | .inl i => .inl ⟨i, by
        have hp := (mem_assignedCoulombParticleIndices m ν σ a p.val).mp p.property
        rw [h] at hp
        exact hp⟩
    | .inr j => .inr ⟨j, by
        have hp := (mem_assignedCoulombParticleIndices m ν σ a p.val).mp p.property
        rw [h] at hp
        exact hp⟩
  left_inv p := by cases p <;> rfl
  right_inv := by
    rintro ⟨p, hp⟩
    cases p <;> rfl

set_option maxRecDepth 11000 in
set_option maxHeartbeats 6500000 in
/-- The literal interaction of two labelled fragments in the full
molecule equals the exact interfragment interaction in the induced
two-fragment molecule, with nuclear charges and electron coordinates
both reindexed. -/
theorem assignedFragmentCrossCoulomb_eq_inducedPair
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n k l : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (x : Positions n) {a b : ι} (hab : a ≠ b)
    (ea : Fin k ≃ {i // σ i = a}) (eb : Fin l ≃ {i // σ i = b}) :
    assignedFragmentCrossCoulomb m Y ν σ x a b =
      clusterCrossCoulomb (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b})
        (nuclearSubsetInsertLabel m ν a {b}) (fun i => x (ea i).val) (fun j => x (eb j).val) := by
  classical
  let M := nuclearSubset m ν {a, b}
  let Q := nuclearSubsetConfiguration m Y ν {a, b}
  let ν' := nuclearSubsetInsertLabel m ν a {b}
  let X (i : Fin k) := x (ea i).val
  let Z (j : Fin l) := x (eb j).val
  obtain ⟨e, he⟩ := exists_nuclearSubsetPair_reindex m ν hab
  let EA : FragmentChargeIndex M ν' false k ≃ assignedCoulombParticleIndices m ν σ a :=
    ((((e false).trans (nuclearFragmentFiberEquiv m ν a)).sumCongr ea).trans
      (assignedParticleFiberEquiv m ν σ a))
  let EB : FragmentChargeIndex M ν' true l ≃ assignedCoulombParticleIndices m ν σ b :=
    ((((e true).trans (nuclearFragmentFiberEquiv m ν b)).sumCongr eb).trans
      (assignedParticleFiberEquiv m ν σ b))
  have hChargeA (i : FragmentChargeIndex M ν' false k) :
      moleculeCoulombParticleCharge m n (EA i).val = fragmentPointCharge M ν' false i := by
    cases i with
    | inl j =>
      change (m.charge (nuclearFragmentEmbedding m ν a (e false j)) : ℝ) = _
      exact congrArg (fun i => (m.charge i : ℝ)) (he false j)
    | inr j => rfl
  have hChargeB (i : FragmentChargeIndex M ν' true l) :
      moleculeCoulombParticleCharge m n (EB i).val = fragmentPointCharge M ν' true i := by
    cases i with
    | inl j =>
      change (m.charge (nuclearFragmentEmbedding m ν b (e true j)) : ℝ) = _
      exact congrArg (fun i => (m.charge i : ℝ)) (he true j)
    | inr j => rfl
  have hPosA (i : FragmentChargeIndex M ν' false k) :
      moleculeCoulombPosition m Y (EA i).val x = fragmentChargePosition M Q ν' false X i := by
    cases i with
    | inl j =>
      change Y.val (nuclearFragmentEmbedding m ν a (e false j)) = _
      exact congrArg Y.val (he false j)
    | inr j => rfl
  have hPosB (i : FragmentChargeIndex M ν' true l) :
      moleculeCoulombPosition m Y (EB i).val x = fragmentChargePosition M Q ν' true Z i := by
    cases i with
    | inl j =>
      change Y.val (nuclearFragmentEmbedding m ν b (e true j)) = _
      exact congrArg Y.val (he true j)
    | inr j => rfl
  let f (i j : Fin m.nuclei ⊕ Fin n) :=
    moleculeCoulombParticleCharge m n i * moleculeCoulombParticleCharge m n j *
      (dist (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x))⁻¹
  calc
    _ = ∑ i : assignedCoulombParticleIndices m ν σ a,
          ∑ j : assignedCoulombParticleIndices m ν σ b, f i.val j.val := by
      change (∑ i ∈ assignedCoulombParticleIndices m ν σ a,
          ∑ j ∈ assignedCoulombParticleIndices m ν σ b, f i j) = _
      rw [← Finset.sum_coe_sort (assignedCoulombParticleIndices m ν σ a)
        (fun i => ∑ j ∈ assignedCoulombParticleIndices m ν σ b, f i j)]
      exact Finset.sum_congr rfl fun i _ => (Finset.sum_coe_sort _ _).symm
    _ = ∑ i, ∑ j, f (EA i).val (EB j).val := by
      symm
      calc
        _ = ∑ i : assignedCoulombParticleIndices m ν σ a, ∑ j, f i.val (EB j).val :=
          Equiv.sum_comp EA (fun i => ∑ j, f i.val (EB j).val)
        _ = _ := Finset.sum_congr rfl fun i _ => Equiv.sum_comp EB (fun j => f i.val j.val)
    _ = _ := by
      change _ = clusterCrossCoulomb M Q ν' X Z
      rw [clusterCrossCoulomb_signedChargeCrossSum M Q ν' X Z 0 0]
      unfold signedChargeCrossSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [f, hChargeA, hChargeB, hPosA, hPosB, sub_zero, zero_add, dist_eq_norm, norm_sub_rev]

/-- Pair-only clipping becomes exactly the two active ball conditions
under the electronic fibre enumerations. -/
theorem assignedFragmentPairClippedCross_eq_inducedPair
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n k l : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (x : Positions n) {a b : ι} (hab : a ≠ b)
    (ea : Fin k ≃ {i // σ i = a}) (eb : Fin l ≃ {i // σ i = b})
    (R : ℝ) (c : ι → Spatial) :
    let X (i : Fin k) := x (ea i).val
    let Z (j : Fin l) := x (eb j).val
    assignedFragmentPairClippedCross m Y ν R c σ a b x =
      if (∀ i, dist (X i) (c a) ≤ R) ∧ (∀ j, dist (Z j) (c b) ≤ R) then
        clusterCrossCoulomb (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b})
          (nuclearSubsetInsertLabel m ν a {b}) X Z
      else 0 := by
  classical
  intro X Z
  have hReg : x ∈ assignedFragmentPairRegion R c σ a b ↔
      (∀ i, dist (X i) (c a) ≤ R) ∧ (∀ j, dist (Z j) (c b) ≤ R) := by
    constructor
    · intro hx
      exact ⟨fun i => by simpa only [X, (ea i).property] using hx _ (Or.inl (ea i).property),
        fun j => by simpa only [Z, (eb j).property] using hx _ (Or.inr (eb j).property)⟩
    · rintro ⟨ha, hb⟩ i (hi | hi)
      · have h := ha (ea.symm ⟨i, hi⟩)
        rwa [show X (ea.symm ⟨i, hi⟩) = x i by simp [X], ← hi] at h
      · have h := hb (eb.symm ⟨i, hi⟩)
        rwa [show Z (eb.symm ⟨i, hi⟩) = x i by simp [Z], ← hi] at h
  by_cases hx : x ∈ assignedFragmentPairRegion R c σ a b
  · rw [assignedFragmentPairClippedCross, indicator_of_mem hx, if_pos (hReg.mp hx)]
    exact assignedFragmentCrossCoulomb_eq_inducedPair m Y ν σ x hab ea eb
  · rw [assignedFragmentPairClippedCross, indicator_of_notMem hx, if_neg (mt hReg.mpr hx)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
/-- Under a nested old-pair/spectator split the actual two selected
electron fibres are enumerated by the retained inner block and the
third block, with the spectator partner excluded. -/
theorem exists_nestedAssignedActivePairEnumeration {ι : Type*} {n : ℕ}
    (σ : Fin n → ι) {a b : ι} (hab : a ≠ b)
    (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (hActive : ∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a)
    (hPartner : ∀ j : {j : Fin S.card // j ∉ T},
      σ ((clusterInsideIndex S).symm j.val).val ≠ a ∧ σ ((clusterInsideIndex S).symm j.val).val ≠ b)
    (hThird : ∀ i : {i : Fin n // i ∉ S}, σ i.val = b) :
    ∃ (ea : Fin T.card ≃ {i // σ i = a}) (eb : Fin (n - S.card) ≃ {i // σ i = b}),
      ∀ (x : Positions T.card) (y : Positions (S.card - T.card)) (z : Positions (n - S.card)),
        let p := (electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)
        (fun i => p (ea i).val) = x ∧ (fun j => p (eb j).val) = z := by
  classical
  let A (j : Fin T.card) : {i // σ i = a} :=
    ⟨((clusterInsideIndex S).symm ((clusterInsideIndex T).symm j).val).val,
      hActive ((clusterInsideIndex T).symm j)⟩
  let B (j : Fin (n - S.card)) : {i // σ i = b} :=
    ⟨((clusterOutsideIndex S).symm j).val, hThird ((clusterOutsideIndex S).symm j)⟩
  have hInjA : Function.Injective A := by
    intro i j h
    exact (clusterInsideIndex T).symm.injective (Subtype.ext
      ((clusterInsideIndex S).symm.injective (Subtype.ext (congrArg (fun q : {i // σ i = a} => q.val) h))))
  have hInjB : Function.Injective B := by
    intro i j h
    exact (clusterOutsideIndex S).symm.injective (Subtype.ext (congrArg (fun q : {i // σ i = b} => q.val) h))
  have hSurjA : Function.Surjective A := by
    rintro ⟨i, hi⟩
    have hS : i ∈ S := by
      by_contra h
      exact hab (hi.symm.trans (hThird ⟨i, h⟩))
    let j := clusterInsideIndex S ⟨i, hS⟩
    have hT : j ∈ T := by
      by_contra h
      exact (hPartner ⟨j, h⟩).1 (by simpa only [j, Equiv.symm_apply_apply] using hi)
    refine ⟨clusterInsideIndex T ⟨j, hT⟩, Subtype.ext ?_⟩
    simp only [A, j, Equiv.symm_apply_apply]
  have hSurjB : Function.Surjective B := by
    rintro ⟨i, hi⟩
    have hS : i ∉ S := by
      intro h
      let j := clusterInsideIndex S ⟨i, h⟩
      by_cases ht : j ∈ T
      · exact hab ((hActive ⟨j, ht⟩).symm.trans (by simpa only [j, Equiv.symm_apply_apply] using hi))
      · exact (hPartner ⟨j, ht⟩).2 (by simpa only [j, Equiv.symm_apply_apply] using hi)
    refine ⟨clusterOutsideIndex S ⟨i, hS⟩, Subtype.ext ?_⟩
    simp only [B, Equiv.symm_apply_apply]
  refine ⟨Equiv.ofBijective A ⟨hInjA, hSurjA⟩, Equiv.ofBijective B ⟨hInjB, hSurjB⟩, fun x y z => ?_⟩
  constructor
  · funext i
    change (electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)
      (((clusterInsideIndex S).symm ((clusterInsideIndex T).symm i).val).val) = x i
    simp only [electronicClusterFinSplit_symm_inside, Equiv.apply_symm_apply]
  · funext j
    change (electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)
      (((clusterOutsideIndex S).symm j).val) = z j
    simp only [electronicClusterFinSplit_symm_outside, Equiv.apply_symm_apply]

set_option maxHeartbeats 5500000 in
/-- The active multiplier left by spectator contraction is exactly the
induced pair's cross potential multiplied by the two active support conditions. -/
theorem assignedFragmentPairClippedCross_nested_eq_inducedPair
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) {a b : ι} (hab : a ≠ b) (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (hActive : ∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a)
    (hPartner : ∀ j : {j : Fin S.card // j ∉ T},
      σ ((clusterInsideIndex S).symm j.val).val ≠ a ∧ σ ((clusterInsideIndex S).symm j.val).val ≠ b)
    (hThird : ∀ i : {i : Fin n // i ∉ S}, σ i.val = b)
    (R : ℝ) (c : ι → Spatial)
    (x : Positions T.card) (y : Positions (S.card - T.card)) (z : Positions (n - S.card)) :
    assignedFragmentPairClippedCross m Y ν R c σ a b
      ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)) =
      if (∀ i, dist (x i) (c a) ≤ R) ∧ (∀ j, dist (z j) (c b) ≤ R) then
        clusterCrossCoulomb (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b})
          (nuclearSubsetInsertLabel m ν a {b}) x z
      else 0 := by
  classical
  obtain ⟨ea, eb, h⟩ := exists_nestedAssignedActivePairEnumeration σ hab S T hActive hPartner hThird
  let p := (electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)
  have hEq := assignedFragmentPairClippedCross_eq_inducedPair m Y ν σ p hab ea eb R c
  have hx : (fun i => p (ea i).val) = x := (h x y z).1
  have hz : (fun j => p (eb j).val) = z := (h x y z).2
  simpa only [hx, hz, congrFun hx, congrFun hz] using hEq

end Isomerization
