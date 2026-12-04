import Isomerization.NeutralSmoothPairMultipole
import Isomerization.AssignmentGroundProductRankOne
import Isomerization.GroundNeutralExteriorEnsembleUpper

open Filter MeasureTheory
open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

private theorem mul_sq_norm_l2ProductTensor_scaled_left {a b : ℕ}
    (F : (Spins a × Positions a) × (Spins b × Positions b) → ℝ)
    (X : Lp ℂ 2 (spinPositionMeasure a)) (Y : Lp ℂ 2 (spinPositionMeasure b)) (t : ℝ) :
    (∫ x, F x * ‖l2ProductTensor ((t : ℂ) • X) Y x‖ ^ 2
      ∂(spinPositionMeasure a).prod (spinPositionMeasure b)) =
      t ^ 2 * ∫ x, F x * ‖l2ProductTensor X Y x‖ ^ 2
        ∂(spinPositionMeasure a).prod (spinPositionMeasure b) := by
  rw [← l2ProductTensorRight_apply, map_smul, l2ProductTensorRight_apply, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul (t : ℂ) (l2ProductTensor X Y)] with x hx
  rw [hx]
  simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxHeartbeats 4000000 in
private theorem assignmentReferenceMultipoleForm_re_eq_exteriorPermanent {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (z : EuclideanSpace ℂ ι) {e : Spatial} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    (assignmentReferenceMultipoleForm m ν Z₁ Z₂ S u v e r z z).re =
      bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S 1 1 u v z (r • e) := by
  have h := assignmentNeutralRayleigh_with_error_eq_exteriorPermanent m ν Z₁ Z₂ S 1 1 u v z
    hn₁ hn₂ h₁ h₂ hu hv he hr 0 0
  simpa only [assignmentNeutralRayleighValue, rotateConfiguration_one, rotateClosedForm_one, smul_zero,
    sub_zero, zero_mul, add_zero, Complex.zero_re, zero_div] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7500000 in
/-- A contracted spectator sum built from physical translated ground products
is the permanent expectation of an actual normalized ensemble to seventh order.
Its weights are the squared norms of the active components. -/
theorem exists_neutralSmoothPair_ensemble_close_exteriorPermanent
    {n : ℕ} {I J β : Type*} [Fintype I] [Fintype J] [Fintype β] [Nonempty I]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : I → sobolevGraphClosure S.card) (v : J → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card →
      S.card = (nuclearFragment m ν false).electrons → n - S.card = (nuclearFragment m ν true).electrons →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i)) →
      (∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v j)) →
      ∃ C ≥ 0, ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) (r : ℝ),
        10 * sourceScale m ν Z₁ Z₂ ≤ r → ‖e‖ = 1 → c true - c false = r • e →
        nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
        nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
        let U := fun i => (translateFermionL2 _ (c false) (formEmbedding _ (u i))).val
        let V := fun j => (translateFermionL2 _ (c true) (formEmbedding _ (v j))).val
        Orthonormal ℂ U → Orthonormal ℂ V →
        ∀ (A : β → FermionAmbientL2 S.card) (B : FermionAmbientL2 (n - S.card)),
          (∀ b, A b ∈ Submodule.span ℂ (Set.range U)) → B ∈ Submodule.span ℂ (Set.range V) →
          (∑ b, ‖A b‖ ^ 2) = 1 → ‖B‖ = 1 →
          let K := 8 * (r / 10)
          let aK b := spinorAmbientL2ToL2 S.card (ambientScaledProductBallCutoff (fun _ => c false) K (A b))
          let bK := spinorAmbientL2ToL2 (n - S.card) (ambientScaledProductBallCutoff (fun _ => c true) K B)
          ∃ z : β → EuclideanSpace ℂ (I × J), (∀ b, ‖z b‖ = 1) ∧
            |(∑ b, ∫ p, clippedTwoFragmentCoulomb m Y ν (r / 10) c p.1.2 p.2.2 * ‖l2ProductTensor (aK b) bK p‖ ^ 2
              ∂(spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))) -
              ∑ b, ‖A b‖ ^ 2 * bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S 1 1
                (fun i => u i.1) (fun i => v i.2) (z b) (r • e)| ≤ C * r⁻¹ ^ 7 := by
  intro S u v hn₁ hn₂ h₁ h₂ hu hv
  classical
  let up : I × J → sobolevGraphClosure S.card := fun i => u i.1
  let vp : I × J → sobolevGraphClosure (n - S.card) := fun i => v i.2
  obtain ⟨C, hC, hEstimate⟩ := exists_neutralSmoothPair_cross_sub_multipoleForm m ν Z₁ Z₂ σ
    up vp hn₁ hn₂ h₁ h₂ (fun i => hu i.1) (fun i => hv i.2)
  refine ⟨C, hC, ?_⟩
  intro Y c e r hr he hSep hY₁ hY₂ U V hU hV A B hA hB hSum hBnorm K aK bK
  let i₀ : I := Classical.choice inferInstance
  let Au (b : β) := if A b = 0 then U i₀ else ((‖A b‖⁻¹ : ℝ) : ℂ) • A b
  have hAu (b : β) : Au b ∈ Submodule.span ℂ (Set.range U) := by
    by_cases ha : A b = 0
    · simpa only [Au, if_pos ha] using Submodule.subset_span (Set.mem_range_self i₀)
    · simpa only [Au, if_neg ha] using (Submodule.span ℂ (Set.range U)).smul_mem _ (hA b)
  have hNorm (b : β) : ‖Au b‖ = 1 := by
    by_cases ha : A b = 0
    · simpa only [Au, if_pos ha] using hU.norm_eq_one i₀
    · dsimp only [Au]
      rw [if_neg ha, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have hRec (b : β) : A b = (‖A b‖ : ℂ) • Au b := by
    by_cases ha : A b = 0
    · simp only [ha, Au, if_pos, norm_zero, Complex.ofReal_zero, zero_smul]
    · dsimp only [Au]
      rw [if_neg ha, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha),
        Complex.ofReal_one, one_smul]
  obtain ⟨z, hz⟩ := Classical.skolem.mp
    (fun b => exists_assignmentGroundProductSum_rankOne_of_mem_spans σ c u v hU hV
      (Au b) B (hAu b) hB)
  have hUnit (b : β) : ‖z b‖ = 1 := by rw [(hz b).1, hNorm b, hBnorm, one_mul]
  let F (p : (Spins S.card × Positions S.card) × (Spins (n - S.card) × Positions (n - S.card))) :=
    clippedTwoFragmentCoulomb m Y ν (r / 10) c p.1.2 p.2.2
  let int (X : FermionAmbientL2 S.card) : ℝ := ∫ p, F p *
    ‖l2ProductTensor (spinorAmbientL2ToL2 S.card (ambientScaledProductBallCutoff (fun _ => c false) K X)) bK p‖ ^ 2
      ∂(spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))
  let P (b : β) := bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S 1 1 up vp (z b) (r • e)
  have hrPos : 0 < r := (mul_pos (by norm_num) (sourceScale_pos m ν Z₁ Z₂)).trans_le hr
  have hEach (b : β) : |int (Au b) - P b| ≤ C * r⁻¹ ^ 7 := by
    have h := hEstimate Y c e r hr he hSep hY₁ hY₂ (z b) (hUnit b).le (Au b) B (hz b).2
    rw [assignmentReferenceMultipoleForm_re_eq_exteriorPermanent m ν Z₁ Z₂ S up vp hn₁ hn₂ h₁.le h₂.le
      (fun i => hu i.1) (fun i => hv i.2) _ he hrPos] at h
    exact h
  have hScale (b : β) : int (A b) = ‖A b‖ ^ 2 * int (Au b) := by
    conv_lhs => rw [hRec b]
    dsimp only [int]
    rw [map_smul, map_smul]
    exact mul_sq_norm_l2ProductTensor_scaled_left _ _ _ _
  refine ⟨z, hUnit, ?_⟩
  change |(∑ b, int (A b)) - ∑ b, ‖A b‖ ^ 2 * P b| ≤ _
  simp only [hScale, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ b, |‖A b‖ ^ 2 * (int (Au b) - P b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, ‖A b‖ ^ 2 * (C * r⁻¹ ^ 7) := Finset.sum_le_sum fun b _ => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖A b‖)]
      exact mul_le_mul_of_nonneg_left (hEach b) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hSum, one_mul]

end Isomerization
