import Isomerization.SmoothAssignedPairCrossComparison

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The Coulomb interaction of the induced pair, set to zero if either
active electronic block is outside its assigned ball. -/
def clippedTwoFragmentCoulomb (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (R : ℝ) (c : Bool → Spatial) {k l : ℕ} (x : Positions k) (y : Positions l) : ℝ := by
  classical
  exact if (∀ i, dist (x i) (c false) ≤ R) ∧ (∀ j, dist (y j) (c true) ≤ R) then
    clusterCrossCoulomb m Y ν x y else 0

open private spinPosition_ae_of_spinwise_ae from Isomerization.SpinorProductL2 in
private theorem ae_spinorJoint_scaledCutoff {n : ℕ} (c : Positions n) (K : ℝ) (u : FermionAmbientL2 n) :
    (fun p => spinorAmbientL2ToL2 n (ambientScaledProductBallCutoff c K u) p) =ᵐ[spinPositionMeasure n]
      fun p => scaledProductBallCutoff c K p.2 • spinorAmbientL2ToL2 n u p := by
  let v := ambientScaledProductBallCutoff c K u
  have h := spinPosition_ae_of_spinwise_ae v (fun s x => scaledProductBallCutoff c K x • u s x)
    (ambientScaledProductBallCutoff_ae _ _ u)
  filter_upwards [spinorAmbientL2ToL2_ae v, h, spinorAmbientL2ToL2_ae u] with p hV hCut hU
  rw [show spinorAmbientL2ToL2 n v p = v p.1 p.2 from hV, hCut, hU]

private theorem ae_l2ProductTensor_scaledCutoff_norm_sq {k l : ℕ}
    (c₁ c₂ : Spatial) (K : ℝ) (u : FermionAmbientL2 k) (v : FermionAmbientL2 l) :
    let u' := spinorAmbientL2ToL2 k (ambientScaledProductBallCutoff (fun _ => c₁) K u)
    let v' := spinorAmbientL2ToL2 l (ambientScaledProductBallCutoff (fun _ => c₂) K v)
    (fun p => ‖l2ProductTensor u' v' p‖ ^ (2 : ℕ)) =ᵐ[
      (spinPositionMeasure k).prod (spinPositionMeasure l)]
        fun p => (scaledProductBallCutoff (fun _ => c₁) K p.1.2 *
          scaledProductBallCutoff (fun _ => c₂) K p.2.2) ^ (2 : ℕ) *
          ‖l2ProductTensor (spinorAmbientL2ToL2 k u) (spinorAmbientL2ToL2 l v) p‖ ^ (2 : ℕ) := by
  intro u' v'
  have hU := (Measure.quasiMeasurePreserving_fst (μ := spinPositionMeasure k)
    (ν := spinPositionMeasure l)).ae (ae_spinorJoint_scaledCutoff (fun _ => c₁) K u)
  have hV := (Measure.quasiMeasurePreserving_snd (μ := spinPositionMeasure k)
    (ν := spinPositionMeasure l)).ae (ae_spinorJoint_scaledCutoff (fun _ => c₂) K v)
  filter_upwards [l2ProductTensor_ae u' v',
    l2ProductTensor_ae (spinorAmbientL2ToL2 k u) (spinorAmbientL2ToL2 l v), hU, hV] with p hCut hRaw hu hv
  have hu' : u' p.1 = _ := hu
  have hv' : v' p.2 = _ := hv
  rw [hCut, hRaw, hu', hv']
  simp only [norm_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- The exact smooth weighted cross expectation of the projected
three-fragment state contracts to induced-pair expectations with the
active cutoff inserted separately into both physical factors. -/
theorem integral_smoothAssignedPairCross_spectatorContraction
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {I : Type*} [Fintype I]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (σ : Fin n → ι) {a b : ι} (hab : a ≠ b)
    {R F : ℝ} (hR : 0 ≤ R) (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (S : Finset (Fin n)) (T : Finset (Fin S.card)) (K : ℝ)
    (hActive : ∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a)
    (hPartner : ∀ j : {j : Fin S.card // j ∉ T},
      σ ((clusterInsideIndex S).symm j.val).val ≠ a ∧ σ ((clusterInsideIndex S).symm j.val).val ≠ b)
    (hThird : ∀ i : {i : Fin n // i ∉ S}, σ i.val = b)
    (u : I → FermionAmbientL2 T.card) (v : I → FermionAmbientL2 (S.card - T.card))
    (w : FermionAmbientL2 (n - S.card)) (hv : Orthonormal ℂ v) :
    let U := spinorAmbientProduct S (∑ j, spinorAmbientProduct T (u j) (v j)) w
    let G := smoothAssignedPairCross m Y ν c σ a b S T R K
    let cd (d : Bool) := c (closePairFragmentLabel a b d)
    let P := clippedTwoFragmentCoulomb (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b})
      (nuclearSubsetInsertLabel m ν a {b}) R cd
    let uK (j : I) := spinorAmbientL2ToL2 T.card (ambientScaledProductBallCutoff (fun _ => c a) K (u j))
    let wK := spinorAmbientL2ToL2 (n - S.card) (ambientScaledProductBallCutoff (fun _ => c b) K w)
    (∑ s : Spins n, ∫ x, G x * ‖U s x‖ ^ 2) = ∑ j, ∫ p,
      P p.1.2 p.2.2 * ‖l2ProductTensor (uK j) wK p‖ ^ 2
        ∂(spinPositionMeasure T.card).prod (spinPositionMeasure (n - S.card)) := by
  intro U G cd P uK wK
  have hNested (x : Positions T.card) (y : Positions (S.card - T.card)) (z : Positions (n - S.card)) :
      G ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)) =
        P x z * (scaledProductBallCutoff (fun _ => c a) K x * scaledProductBallCutoff (fun _ => c b) K z) ^ 2 := by
    change assignedFragmentPairClippedCross m Y ν R c σ a b
        ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)) *
        nestedActivePairScaledCutoff S T (c a) (c b) K
          ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)) ^ 2 = _
    rw [assignedFragmentPairClippedCross_nested_eq_inducedPair m Y ν σ hab S T hActive hPartner hThird R c]
    simp only [nestedActivePairScaledCutoff, MeasurableEquiv.apply_symm_apply, P,
      clippedTwoFragmentCoulomb, cd, closePairFragmentLabel]
  have hIndependent (x : Positions T.card) (y : Positions (S.card - T.card)) (z : Positions (n - S.card)) :
      G ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, y), z)) =
        G ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (x, 0), z)) :=
    (hNested x y z).trans (hNested x 0 z).symm
  rw [integral_nestedSpinorTensor_spectatorContraction G
    (measurable_smoothAssignedPairCross m Y ν c σ a b S T R K)
    (abs_smoothAssignedPairCross_le m Y ν c σ a b S T K hR hF hRF hFar hY) S T hIndependent u v w hv]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
  filter_upwards [ae_l2ProductTensor_scaledCutoff_norm_sq (c a) (c b) K (u j) w] with p hp
  rw [show G ((electronicClusterFinSplit S).symm ((electronicClusterFinSplit T).symm (p.1.2, 0), p.2.2)) = _
    from hNested p.1.2 0 p.2.2,
    show ‖l2ProductTensor (uK j) wK p‖ ^ 2 = _ from hp]
  ring

end Isomerization
