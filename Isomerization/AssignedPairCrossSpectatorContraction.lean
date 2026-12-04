import Isomerization.AssignedPairCrossComparison
import Isomerization.FiniteSpectatorContraction
import Isomerization.SpinorProductTensor

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

private def clusterJointMergeEquiv {n : ℕ} (S : Finset (Fin n)) :
    ((Spins S.card × Positions S.card) × (Spins (n - S.card) × Positions (n - S.card))) ≃ᵐ
      (Spins n × Positions n) := by
  let h : (Spins S.card × Spins (n - S.card)) ≃ᵐ Spins n :=
    { toEquiv := (electronicClusterSpinSplit S).symm
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  let j : ((Spins S.card × Positions S.card) × (Spins (n - S.card) × Positions (n - S.card))) ≃ᵐ
      ((Spins S.card × Spins (n - S.card)) × (Positions S.card × Positions (n - S.card))) :=
    { toEquiv := Equiv.prodProdProdComm _ _ _ _
      measurable_toFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd)
      measurable_invFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd) }
  exact j.trans (h.prodCongr (electronicClusterFinSplit S).symm)

private theorem measurePreserving_clusterJointMergeEquiv {n : ℕ} (S : Finset (Fin n)) :
    MeasurePreserving (clusterJointMergeEquiv S)
      ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))) (spinPositionMeasure n) :=
  measurePreserving_clusterSpinPositionMerge S

private theorem ae_spinorAmbientL2ToL2_clusterJointMergeEquiv {n : ℕ} (S : Finset (Fin n))
    (u : FermionAmbientL2 n) :
    (fun p => spinorAmbientL2ToL2 n u (clusterJointMergeEquiv S p)) =ᵐ[
      (spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))]
        fun p => spinorL2ClusterSplit S u p :=
  (Lp.coeFn_compMeasurePreserving _ (measurePreserving_clusterSpinPositionMerge S)).symm

private theorem integral_spinorAmbientJointDensity {n : ℕ} (f : Positions n → ℝ)
    (hf : Measurable f) {B : ℝ} (hBound : ∀ x, |f x| ≤ B) (u : FermionAmbientL2 n) :
    ∫ p : Spins n × Positions n, f p.2 * ‖spinorAmbientL2ToL2 n u p‖ ^ 2 ∂spinPositionMeasure n =
      ∑ s : Spins n, ∫ x, f x * ‖u s x‖ ^ 2 := by
  let w := spinorAmbientL2ToL2 n u
  have hSq : Integrable (fun p => ‖w p‖ ^ 2) (spinPositionMeasure n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have hInt : Integrable (fun p => f p.2 * ‖w p‖ ^ 2) (spinPositionMeasure n) := by
    apply (hSq.const_mul B).mono'
    · exact (hf.comp measurable_snd).aestronglyMeasurable.mul hSq.aestronglyMeasurable
    · refine .of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖w p‖)]
      exact mul_le_mul_of_nonneg_right (hBound p.2) (sq_nonneg _)
  have hAE : (fun p => f p.2 * ‖w p‖ ^ 2) =ᵐ[spinPositionMeasure n]
      fun p : Spins n × Positions n => f p.2 * ‖u p.1 p.2‖ ^ 2 :=
    (spinorAmbientL2ToL2_ae u).mono fun p hp => by simp only [w, hp]
  rw [integral_congr_ae hAE]
  exact (integral_prod _ (hInt.congr hAE)).trans (integral_count _)

private theorem assignedPairClippedCross_nestedSplit_independent {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (σ : Fin n → ι) (a b : ι) (R : ℝ)
    (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (hPartner : ∀ j : {j : Fin S.card // j ∉ T},
      σ ((clusterInsideIndex S).symm j.val).val ≠ a ∧ σ ((clusterInsideIndex S).symm j.val).val ≠ b)
    (x : Positions T.card) (y : Positions (S.card - T.card)) (z : Positions (n - S.card)) :
    assignedFragmentPairClippedCross m Y ν R c σ a b
      ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)) =
    assignedFragmentPairClippedCross m Y ν R c σ a b
      ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, 0), z)) := by
  apply assignedFragmentPairClippedCross_eq_of_eq_on_pair
  intro i hi
  by_cases hS : i ∈ S
  · let j := clusterInsideIndex S ⟨i, hS⟩
    simp only [electronicClusterFinSplit_symm_inside S _ _ ⟨i, hS⟩]
    change (electronicClusterFinSplit T).symm (x, y) j = (electronicClusterFinSplit T).symm (x, 0) j
    by_cases hT : j ∈ T
    · simp only [electronicClusterFinSplit_symm_inside T _ _ ⟨j, hT⟩]
    · have h := hPartner ⟨j, hT⟩
      change σ ((clusterInsideIndex S).symm (clusterInsideIndex S ⟨i, hS⟩)).val ≠ a ∧
        σ ((clusterInsideIndex S).symm (clusterInsideIndex S ⟨i, hS⟩)).val ≠ b at h
      rw [Equiv.symm_apply_apply] at h
      exact (hi.elim h.1 h.2).elim
  · simp only [electronicClusterFinSplit_symm_outside S _ _ ⟨i, hS⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10500000 in
/-- A physical observable independent of the inner partner coordinates
contracts over an exact orthonormal partner family. -/
theorem integral_nestedSpinorTensor_spectatorContraction
    {n : ℕ} {I : Type*} [Fintype I] (V : Positions n → ℝ) (hV : Measurable V)
    {L : ℝ} (hBound : ∀ x, |V x| ≤ L)
    (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (hIndependent : ∀ (x : Positions T.card) (y : Positions (S.card - T.card)) (z : Positions (n - S.card)),
      V ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)) =
        V ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, 0), z)))
    (u : I → FermionAmbientL2 T.card) (v : I → FermionAmbientL2 (S.card - T.card))
    (w : FermionAmbientL2 (n - S.card)) (hv : Orthonormal ℂ v) :
    let U := spinorAmbientProduct S (∑ j, spinorAmbientProduct T (u j) (v j)) w
    let g (p : (Spins T.card × Positions T.card) × (Spins (n - S.card) × Positions (n - S.card))) :=
      V ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (p.1.2, 0), p.2.2))
    (∑ s : Spins n, ∫ x, V x * ‖U s x‖ ^ 2) = ∑ j, ∫ p,
      g p * ‖l2ProductTensor (spinorAmbientL2ToL2 T.card (u j)) (spinorAmbientL2ToL2 (n - S.card) w) p‖ ^ 2
        ∂(spinPositionMeasure T.card).prod (spinPositionMeasure (n - S.card)) := by
  intro U g
  let A := spinPositionMeasure T.card
  let B := spinPositionMeasure (S.card - T.card)
  let C := spinPositionMeasure (n - S.card)
  let D := spinPositionMeasure S.card
  let J := spinorAmbientL2ToL2 n
  let J₀ := spinorAmbientL2ToL2 S.card
  let w₀ := ∑ j, spinorAmbientProduct T (u j) (v j)
  let u' j := spinorAmbientL2ToL2 T.card (u j)
  let v' j := spinorAmbientL2ToL2 (S.card - T.card) (v j)
  let w' := spinorAmbientL2ToL2 (n - S.card) w
  let W := l2ProductTensor (∑ j, l2ProductTensor (u' j) (v' j)) w'
  have hg : Measurable g :=
    hV.comp ((electronicClusterFinSplit S).symm.measurable.comp
      (((electronicClusterFinSplit T).symm.measurable.comp
        (measurable_fst.snd.prodMk measurable_const)).prodMk measurable_snd.snd))
  have hOuter := measurePreserving_clusterJointMergeEquiv S
  have hInner := (measurePreserving_clusterJointMergeEquiv T).prod (MeasurePreserving.id C)
  let M := (clusterJointMergeEquiv T).prodCongr
    (MeasurableEquiv.refl (Spins (n - S.card) × Positions (n - S.card)))
  have hv' : Orthonormal ℂ v' := hv.comp_linearIsometry (spinorAmbientL2ToL2 _)
  calc
    _ = ∫ p : Spins n × Positions n, V p.2 * ‖J U p‖ ^ 2 ∂spinPositionMeasure n :=
      (integral_spinorAmbientJointDensity V hV hBound U).symm
    _ = ∫ p, V (clusterJointMergeEquiv S p).2 * ‖J U (clusterJointMergeEquiv S p)‖ ^ 2 ∂D.prod C :=
      (hOuter.integral_comp' _).symm
    _ = ∫ p, V (clusterJointMergeEquiv S p).2 * ‖l2ProductTensor (J₀ w₀) w' p‖ ^ 2 ∂D.prod C := by
      apply integral_congr_ae
      filter_upwards [ae_spinorAmbientL2ToL2_clusterJointMergeEquiv S U] with p hp
      rw [hp]
      change V (clusterJointMergeEquiv S p).2 * ‖spinorL2ClusterSplit S
        (spinorAmbientProduct S w₀ w) p‖ ^ 2 = _
      rw [spinorL2ClusterSplit_product]
    _ = ∫ p, V (clusterJointMergeEquiv S (M p)).2 * ‖l2ProductTensor (J₀ w₀) w' (M p)‖ ^ 2 ∂(A.prod B).prod C :=
      ((show MeasurePreserving M ((A.prod B).prod C) (D.prod C) from hInner).integral_comp' _).symm
    _ = ∫ p, g (p.1.1, p.2) * ‖W p‖ ^ 2 ∂(A.prod B).prod C := by
      apply integral_congr_ae
      have hOuterRep := hInner.quasiMeasurePreserving.ae (l2ProductTensor_ae (J₀ w₀) w')
      have hInnerRep := (Measure.quasiMeasurePreserving_fst (μ := A.prod B) (ν := C)).ae
        (ae_spinorAmbientL2ToL2_clusterJointMergeEquiv T w₀)
      filter_upwards [hOuterRep, hInnerRep, l2ProductTensor_ae (∑ j, l2ProductTensor (u' j) (v' j)) w']
        with p hp hOld hNew
      have hPair := hIndependent p.1.1.2 p.1.2.2 p.2.2
      change V (clusterJointMergeEquiv S (M p)).2 = g (p.1.1, p.2) at hPair
      have hState : l2ProductTensor (J₀ w₀) w' (M p) = W p := by
        rw [show l2ProductTensor (J₀ w₀) w' (M p) = J₀ w₀ (clusterJointMergeEquiv T p.1) * w' p.2 from hp,
          show J₀ w₀ (clusterJointMergeEquiv T p.1) = (spinorL2ClusterSplit T w₀) p.1 from hOld,
          show W p = (∑ j, l2ProductTensor (u' j) (v' j)) p.1 * w' p.2 from hNew]
        simp only [w₀, map_sum, spinorL2ClusterSplit_product, u', v']
      rw [hPair, hState]
    _ = _ := integral_threeFactorSpectatorContraction g hg (fun p => hBound _) u' v' w' hv'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10500000 in
/-- Contract the old partner's orthonormal basis from an exact
three-fragment physical observable. The remaining multiplier is the
same literal clipped active-pair interaction in its spin-position coordinates. -/
theorem integral_assignedPairClippedCross_spectatorContraction
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {I : Type*} [Fintype I]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (σ : Fin n → ι) (a b : ι)
    {R F : ℝ} (hR : 0 ≤ R) (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (S : Finset (Fin n)) (T : Finset (Fin S.card))
    (hPartner : ∀ j : {j : Fin S.card // j ∉ T},
      σ ((clusterInsideIndex S).symm j.val).val ≠ a ∧ σ ((clusterInsideIndex S).symm j.val).val ≠ b)
    (u : I → FermionAmbientL2 T.card) (v : I → FermionAmbientL2 (S.card - T.card))
    (w : FermionAmbientL2 (n - S.card)) (hv : Orthonormal ℂ v) :
    let U := spinorAmbientProduct S (∑ j, spinorAmbientProduct T (u j) (v j)) w
    let V := assignedFragmentPairClippedCross m Y ν R c σ a b
    let g (p : (Spins T.card × Positions T.card) × (Spins (n - S.card) × Positions (n - S.card))) :=
      V ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (p.1.2, 0), p.2.2))
    (∑ s : Spins n, ∫ x, V x * ‖U s x‖ ^ 2) = ∑ j, ∫ p,
      g p * ‖l2ProductTensor (spinorAmbientL2ToL2 T.card (u j)) (spinorAmbientL2ToL2 (n - S.card) w) p‖ ^ 2
        ∂(spinPositionMeasure T.card).prod (spinPositionMeasure (n - S.card)) := by
  intro U V g
  exact integral_nestedSpinorTensor_spectatorContraction V
    (measurable_assignedFragmentPairClippedCross m Y ν R c σ a b)
    (abs_assignedFragmentPairClippedCross_le m Y ν c σ a b hR hF hRF hFar hY) S T
    (assignedPairClippedCross_nestedSplit_independent m Y ν c σ a b R S T hPartner)
    u v w hv

end Isomerization
