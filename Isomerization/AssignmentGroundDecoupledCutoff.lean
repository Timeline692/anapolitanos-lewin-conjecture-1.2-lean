import Isomerization.AssignmentGroundDipoleSource
import Isomerization.FullDecoupledGroundInverse
import Isomerization.FullProductGroundCutoffSum

open scoped BigOperators

noncomputable section

namespace Isomerization

private theorem groundMinimizer_translate_closed (m : Molecule) (Z : Configuration m)
    {k : ℕ} (c : Spatial) (u : sobolevGraphClosure k)
    (hu : IsClosedFragmentGroundMinimizer m Z k u) :
    IsClosedFragmentGroundMinimizer m (translate m c Z) k (translateClosedForm k c u) := by
  have hm : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hmt : closedMass (translateClosedForm k c u) = 1 := (closedMass_translateClosedForm k c u).trans hm
  refine ⟨?_, ?_⟩
  · rw [formEmbedding_translateClosedForm, LinearIsometry.norm_map]
    exact hu.1
  · rw [← closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m (translate m c Z) k _ _ hmt,
      closedFragmentEnergyForm_translate, closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m Z k
        (coulombFormShift m k) u hm,
      fragmentGroundEnergy_translate]
    exact hu.2

set_option maxHeartbeats 2400000 in
/-- The decoupled contribution for the same assignment product sums as the
physical Taylor and dipole terms, at the unshifted fragment threshold. -/
theorem exists_assignmentGroundProductSum_decoupled_cutoff_le_inv_seventh
    {n : ℕ} {ι : Type*} [Fintype ι] (σ : Fin n → Bool)
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card → S.card ≤ m₁.electrons → n - S.card ≤ m₂.electrons →
      (∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (u i)) →
      (∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (v i)) →
      ∀ (τ : ℝ), 0 < τ → ∃ A : ℝ, 0 ≤ A ∧ ∀ (c : Bool → Spatial) {r R : ℝ},
        0 < r → τ * r ≤ R → ∀ (hR : 0 < R) (z z' : PiLp 2 (fun _ : ι => ℂ)),
        ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → ∀ (p p' : fullProductFormDomain S),
          fullProductAmbientEmbedding S p = assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v →
          fullProductAmbientEmbedding S p' = assignmentGroundProductSum σ c Finset.univ (fun i => z' i) u v →
          let Y₁ := translate m₁ (c false) Z₁
          let Y₂ := translate m₂ (c true) Z₂
          let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
          let T := fullProductScaledGroundBallFormCutoff S (c false) (c true) hR
          ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (T p) (T p')‖ ≤ A * r⁻¹ ^ 7 := by
  classical
  intro S u v h₁ h₂ hZ₁ hZ₂ hu hv τ hτ
  obtain ⟨a, M, ha, hM, hDecay⟩ := exists_norm_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_sum_le
    (ι := ι) m₁ Z₁ m₂ Z₂ S h₁ hZ₁ h₂ hZ₂
  let B := (Fintype.card ι : ℝ) ^ 2 * M
  let C := (Nat.factorial 5 : ℝ) * B / a ^ 5
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C / τ ^ 7, by positivity, fun c r R hr hscale hR z z' hz hz' p p' hp hp' => ?_⟩
  let uc (i : ι) := translateClosedForm S.card (c false) (u i)
  let vc (i : ι) := translateClosedForm (n - S.card) (c true) (v i)
  have hEach (i : ι) : ∃ w : fullProductFormDomain S,
      fullProductAmbientEmbedding S w = spinorAmbientProduct S
        (formEmbedding S.card (uc i)).val (formEmbedding (n - S.card) (vc i)).val := by
    obtain ⟨w, hw, _⟩ := exists_fullProductTensorLift S (uc i) (vc i)
    refine ⟨w, (spinorL2ClusterSplit S).injective ?_⟩
    exact hw.trans (spinorL2ClusterSplit_product S _ _).symm
  choose w hw using hEach
  have hRef (i : ι) : fullProductAmbientEmbedding S (w i) = assignmentGroundProduct σ c (u i) (v i) := by
    rw [hw i]
    dsimp only [uc, vc, assignmentGroundProduct, S]
    rw [formEmbedding_translateClosedForm, formEmbedding_translateClosedForm]
  have hLift (x : PiLp 2 (fun _ : ι => ℂ)) (q : fullProductFormDomain S)
      (hq : fullProductAmbientEmbedding S q = assignmentGroundProductSum σ c Finset.univ (fun i => x i) u v) :
      q = ∑ i, x i • w i := by
    apply fullProductAmbientEmbedding_injective S
    rw [hq, map_sum]
    simp only [map_smul, hRef, assignmentGroundProductSum]
  rw [hLift z p hp, hLift z' p' hp']
  refine (hDecay (c false) (c true) hR uc vc w z z' hz hz'
    (fun i => groundMinimizer_translate_closed m₁ Z₁ (c false) (u i) (hu i))
    (fun i => groundMinimizer_translate_closed m₂ Z₂ (c true) (v i) (hv i)) hw).trans ?_
  calc
    B / R ^ 2 * Real.exp (-a * R) ≤ C / R ^ 7 := scaledGroundCutoffEnergy_rate_le_inv_seventh ha hB hR
    _ ≤ C / (τ * r) ^ 7 := div_le_div_of_nonneg_left hC (pow_pos (mul_pos hτ hr) 7)
      (pow_le_pow_left₀ (mul_nonneg hτ.le hr.le) hscale 7)
    _ = (C / τ ^ 7) * r⁻¹ ^ 7 := by rw [mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow]; ring

end Isomerization
