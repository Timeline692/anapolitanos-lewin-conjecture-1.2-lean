import Isomerization.SmoothAssignedPairCrossContraction
import Isomerization.AssignmentMultipoleEnergy

open Filter MeasureTheory Metric Set
open scoped BigOperators InnerProductSpace

noncomputable section
set_option warningAsError true
namespace Isomerization

open private ambientMultiplier_diag_eq_realIntegral from Isomerization.AssignedPairCrossComparison in
open private clusterJointMergeEquiv measurePreserving_clusterJointMergeEquiv
  ae_spinorAmbientL2ToL2_clusterJointMergeEquiv integral_spinorAmbientJointDensity
  from Isomerization.AssignedPairCrossSpectatorContraction in
open private ae_spinorJoint_scaledCutoff from Isomerization.SmoothAssignedPairCrossContraction in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
/-- On the smooth active product, the pair-only clipped multiplier is
exactly the bounded assignment operator of the physical expansion. Its
radius is at least one eighth of the positive cutoff scale. -/
theorem integral_clippedTwoFragmentCoulomb_smoothProduct_eq {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (σ : Fin n → Bool) (c : Bool → Spatial) {R d K : ℝ}
    (hd : 0 < d) (hK : 0 < K) (hKR : K / 8 ≤ R)
    (hSep : Pairwise fun i j => 2 * R + d ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : FermionAmbientL2 S.card) (v : FermionAmbientL2 (n - S.card)),
      let Q := clusterAssignmentAllocation σ
      let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) K
      let V := ambientAssignmentCrossOperator m Y ν hd c Q hSep hY
      let U := spinorAmbientProduct S u v
      let uK := spinorAmbientL2ToL2 S.card (ambientScaledProductBallCutoff (fun _ => c false) K u)
      let vK := spinorAmbientL2ToL2 (n - S.card) (ambientScaledProductBallCutoff (fun _ => c true) K v)
      ∫ p, clippedTwoFragmentCoulomb m Y ν R c p.1.2 p.2.2 * ‖l2ProductTensor uK vK p‖ ^ 2
        ∂(spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card)) = (inner ℂ (T U) (V (T U))).re := by
  intro S u v Q T V U uK vK
  let f := clusterSectorCrossPotential m Y ν R c Q
  have hf : Measurable f := clusterSectorCrossPotential_measurable m Y ν R c Q
  have hB (x : Positions n) : |f x| ≤ clusterCrossNormBound m n d :=
    clusterSectorCrossPotential_abs_le m Y ν hd c Q hSep hY x
  let J := spinorAmbientL2ToL2 n
  let E := clusterJointMergeEquiv S
  let χ := scaledProductBallCutoff (fun i => if i ∈ S then c false else c true) K
  let μ := (spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))
  have hE := measurePreserving_clusterJointMergeEquiv S
  have hFact : spinorL2ClusterSplit S (T U) = l2ProductTensor uK vK := by
    dsimp only [T, U, uK, vK]
    rw [ambientScaledProductBallCutoff_spinorAmbientProduct, spinorL2ClusterSplit_product]
  have hDis := pairwise_disjoint_clusterClosedBalls R c (fun i j hij => by
    linarith only [hSep hij, hd])
  symm
  calc
    _ = ∑ s : Spins n, ∫ x, f x * ‖T U s x‖ ^ 2 :=
      ambientMultiplier_diag_eq_realIntegral f hf.aestronglyMeasurable
        (fun x => by simpa only [Real.norm_eq_abs] using hB x) (T U)
    _ = ∫ p : Spins n × Positions n, f p.2 * ‖J (T U) p‖ ^ 2 ∂spinPositionMeasure n :=
      (integral_spinorAmbientJointDensity f hf hB (T U)).symm
    _ = ∫ p, f (E p).2 * ‖J (T U) (E p)‖ ^ 2 ∂μ :=
      (hE.integral_comp' _).symm
    _ = _ := by
      apply integral_congr_ae
      have hCut := hE.quasiMeasurePreserving.ae
        (ae_spinorJoint_scaledCutoff (fun i => if i ∈ S then c false else c true) K U)
      filter_upwards [ae_spinorAmbientL2ToL2_clusterJointMergeEquiv S (T U), hCut] with p hp hx
      have hp₀ : J (T U) (E p) = l2ProductTensor uK vK p :=
        hp.trans (congrArg (fun w => w p) hFact)
      rw [← hp₀]
      change J (T U) (E p) = χ (E p).2 • J U (E p) at hx
      by_cases hχ : χ (E p).2 = 0
      · simp only [hx, hχ, zero_smul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      · let x := (electronicClusterFinSplit S).symm (p.1.2, p.2.2)
        have hxCell : x ∈ clusterAssignmentCell R c σ :=
          scaledProductBallCutoff_nonzero_mem_assignment c σ S rfl hK hKR x hχ
        have hExact := clusterSectorCrossPotential_bool_eq_clusterCrossCoulomb m Y ν R c Q
          hDis σ rfl hxCell
        have hPos₁ : (electronicClusterFinSplit S x).1 = p.1.2 := by
          simp only [x, MeasurableEquiv.apply_symm_apply]
        have hPos₂ : (electronicClusterFinSplit S x).2 = p.2.2 := by
          simp only [x, MeasurableEquiv.apply_symm_apply]
        change f x = clusterCrossCoulomb m Y ν (electronicClusterFinSplit S x).1
          (electronicClusterFinSplit S x).2 at hExact
        rw [hPos₁, hPos₂] at hExact
        have hCutProd : χ x = scaledProductBallCutoff (fun _ => c false) K p.1.2 *
            scaledProductBallCutoff (fun _ => c true) K p.2.2 := by
          dsimp only [χ]
          rw [scaledProductBallCutoff_split S (c false) (c true) K x, hPos₁, hPos₂]
        have hBoth := mul_ne_zero_iff.mp (hCutProd ▸ hχ)
        have hInside₁ (i : Fin S.card) : dist (p.1.2 i) (c false) ≤ R :=
          (scaledProductBallCutoff_nonzero _ _ hK hBoth.1 i).le.trans hKR
        have hInside₂ (j : Fin (n - S.card)) : dist (p.2.2 j) (c true) ≤ R :=
          (scaledProductBallCutoff_nonzero _ _ hK hBoth.2 j).le.trans hKR
        rw [clippedTwoFragmentCoulomb, if_pos ⟨hInside₁, hInside₂⟩]
        change f x * _ = _
        rw [hExact]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 14000000 in
/-- The induced-pair integral from smooth spectator contraction has
the existing seventh-order error relative to the same permanent
Rayleigh form. The cutoff scale is eight tenths of the pair separation. -/
theorem exists_neutralSmoothPair_cross_sub_multipoleForm
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card →
      S.card = (nuclearFragment m ν false).electrons → n - S.card = (nuclearFragment m ν true).electrons →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i)) →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i)) →
      ∃ C ≥ 0, ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) (r : ℝ),
        10 * sourceScale m ν Z₁ Z₂ ≤ r → ‖e‖ = 1 → c true - c false = r • e →
        nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
        nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
        ∀ (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 →
          ∀ (A : FermionAmbientL2 S.card) (B : FermionAmbientL2 (n - S.card)),
            assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v = spinorAmbientProduct S A B →
            let K := 8 * (r / 10)
            let aK := spinorAmbientL2ToL2 S.card (ambientScaledProductBallCutoff (fun _ => c false) K A)
            let bK := spinorAmbientL2ToL2 (n - S.card) (ambientScaledProductBallCutoff (fun _ => c true) K B)
            |(∫ p, clippedTwoFragmentCoulomb m Y ν (r / 10) c p.1.2 p.2.2 * ‖l2ProductTensor aK bK p‖ ^ 2
              ∂(spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))) -
                (assignmentReferenceMultipoleForm m ν Z₁ Z₂ S u v e r z z).re| ≤ C * r⁻¹ ^ 7 := by
  intro S u v hn₁ hn₂ h₁ h₂ hu hv
  obtain ⟨C, hC, hCompare⟩ :=
    exists_assignmentNeutral_physical_cross_sub_multipoleForm m ν Z₁ Z₂ σ u v hn₁ hn₂ h₁ h₂ hu hv
  refine ⟨C, hC, fun Y c e r hr he hSep hY₁ hY₂ z hz A B hProduct => ?_⟩
  intro K aK bK
  have hrPos : 0 < r := (mul_pos (by norm_num) (sourceScale_pos m ν Z₁ Z₂)).trans_le hr
  have hCore (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ r / 10 :=
    (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans (sourceScale_le_tenth m ν Z₁ Z₂ hr)
  have hExact := integral_clippedTwoFragmentCoulomb_smoothProduct_eq m Y ν σ c
    (half_pos_of_sourceScale_le m ν Z₁ Z₂ hr) (show 0 < K by dsimp only [K]; positivity)
    (show K / 8 ≤ r / 10 by dsimp only [K]; linarith)
    (pairwise_separation_of_sourceScale_le m ν Z₁ Z₂ c e hr he hSep) hCore A B
  have h := hCompare Y c e hr he hSep hY₁ hY₂ z z hz hz
  dsimp only at h
  rw [hProduct] at h
  rw [hExact, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

end Isomerization
