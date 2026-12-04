import Isomerization.ScaledGroundCutoffEnergy
import Isomerization.FullDecoupledGroundTensor
import Isomerization.FullProductCutoffWeak

open scoped ContDiff ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The same physical scaled cutoff, realized on the full product graph. -/
def fullProductScaledGroundBallFormCutoff (S : Finset (Fin n)) (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R) :
    fullProductFormDomain S →L[ℂ] fullProductFormDomain S :=
  let c (i : Fin n) := if i ∈ S then c₁ else c₂
  fullProductScalarMultiplier S (scaledProductBallCutoff c R) (scaledProductBallCutoff_contDiff c R)
    (scaledProductBallCutoff_blockPerm S c₁ c₂ R) (scaledProductBallCutoff_norm_le_one c R)
    ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 c hR).1

theorem fullProductScaledGroundBallFormCutoff_ambient (S : Finset (Fin n)) (c₁ c₂ : Spatial)
    {R : ℝ} (hR : 0 < R) (u : fullProductFormDomain S) :
    fullProductAmbientEmbedding S (fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u) =
      ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R (fullProductAmbientEmbedding S u) :=
  fullProductAmbientEmbedding_cutoff S _ _ (scaledProductBallCutoff_blockPerm S c₁ c₂ R) _ _ u

set_option maxHeartbeats 3500000 in
/-- The decoupled cutoff product has the exact sum of the fragment cutoff
quadratic energies, each weighted by the other fragment's remaining mass. -/
theorem fullDecoupledAtEnergyPair_scaledGroundBallFormCutoff_product_diag
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (E : ℝ) (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R) (v : sobolevGraphClosure S.card)
    (w : sobolevGraphClosure (n - S.card)) (u : fullProductFormDomain S)
    (hu : fullProductAmbientEmbedding S u = spinorAmbientProduct S (formEmbedding S.card v).val
      (formEmbedding (n - S.card) w).val) :
    let vR := scaledGroundBallFormCutoff c₁ hR v
    let wR := scaledGroundBallFormCutoff c₂ hR w
    let uR := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u
    (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E uR uR).re =
      closedFragmentEnergyForm m₁ Y₁ S.card vR * closedMass wR +
        closedMass vR * closedFragmentEnergyForm m₂ Y₂ (n - S.card) wR -
        E * (closedMass vR * closedMass wR) := by
  let vR := scaledGroundBallFormCutoff c₁ hR v
  let wR := scaledGroundBallFormCutoff c₂ hR w
  let uR := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u
  obtain ⟨z, hz, hdiag⟩ := exists_fullProductTensorLift_energy_diag m₁ Y₁ m₂ Y₂ S E vR wR
  have hRep : fullProductJointEmbedding S uR = fullProductJointEmbedding S z := by
    rw [hz]
    change spinorL2ClusterSplit S (fullProductAmbientEmbedding S uR) = _
    have h := fullProductScaledGroundBallFormCutoff_ambient S c₁ c₂ hR u
    change fullProductAmbientEmbedding S uR = _ at h
    rw [h, hu, ambientScaledProductBallCutoff_spinorAmbientProduct, spinorL2ClusterSplit_product,
      ← scaledGroundBallFormCutoff_ambient, ← scaledGroundBallFormCutoff_ambient]
    rfl
  change (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E uR uR).re = _
  rw [fullProductJointEmbedding_injective S hRep]
  exact hdiag

private theorem closedMass_one_of_groundMinimizer (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) (hu : IsClosedFragmentGroundMinimizer m Y n u) : closedMass u = 1 := by
  rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]

set_option maxHeartbeats 4000000 in
/-- For actual isolated ground products, the low-block decoupled excess is
exponentially small, uniformly in the positions of the two fragments. -/
theorem exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_excess_le
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R)
      (v : sobolevGraphClosure S.card) (w : sobolevGraphClosure (n - S.card)) (u : fullProductFormDomain S),
      IsClosedFragmentGroundMinimizer m₁ (translate m₁ c₁ Z₁) S.card v →
      IsClosedFragmentGroundMinimizer m₂ (translate m₂ c₂ Z₂) (n - S.card) w →
      fullProductAmbientEmbedding S u = spinorAmbientProduct S (formEmbedding S.card v).val
        (formEmbedding (n - S.card) w).val →
      let E := fragmentGroundEnergy m₁ (translate m₁ c₁ Z₁) S.card +
        fragmentGroundEnergy m₂ (translate m₂ c₂ Z₂) (n - S.card)
      let uR := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u
      (fullDecoupledAtEnergyPair m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S E uR uR).re ≤
        M / R ^ 2 * Real.exp (-a * R) := by
  obtain ⟨a₁, M₁, ha₁, hM₁, hCut₁⟩ := exists_closedFragmentEnergy_scaledGroundBallCutoff_excess_le m₁ Z₁ hn₁ hZ₁
  obtain ⟨a₂, M₂, ha₂, hM₂, hCut₂⟩ := exists_closedFragmentEnergy_scaledGroundBallCutoff_excess_le m₂ Z₂ hn₂ hZ₂
  let a := min a₁ a₂
  refine ⟨a, M₁ + M₂, lt_min ha₁ ha₂, add_nonneg hM₁ hM₂, fun c₁ c₂ R hR v w u hv hw hu => ?_⟩
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let E₁ := fragmentGroundEnergy m₁ Y₁ S.card
  let E₂ := fragmentGroundEnergy m₂ Y₂ (n - S.card)
  let vR := scaledGroundBallFormCutoff c₁ hR v
  let wR := scaledGroundBallFormCutoff c₂ hR w
  let uR := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u
  let e₁ := closedFragmentEnergyForm m₁ Y₁ S.card vR - E₁ * closedMass vR
  let e₂ := closedFragmentEnergyForm m₂ Y₂ (n - S.card) wR - E₂ * closedMass wR
  let t := Real.exp (-a * R)
  have hMass₁ : closedMass vR ≤ 1 := (closedMass_scaledGroundBallFormCutoff_le c₁ hR v).trans_eq
    (closedMass_one_of_groundMinimizer m₁ Y₁ v hv)
  have hMass₂ : closedMass wR ≤ 1 := (closedMass_scaledGroundBallFormCutoff_le c₂ hR w).trans_eq
    (closedMass_one_of_groundMinimizer m₂ Y₂ w hw)
  have hm₁ : 0 ≤ closedMass vR := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hm₂ : 0 ≤ closedMass wR := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have he₁ : e₁ ≤ M₁ / R ^ 2 * t := (hCut₁ c₁ hR v hv).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_left a₁ a₂) hR.le]))
    (div_nonneg hM₁ (sq_nonneg R)))
  have he₂ : e₂ ≤ M₂ / R ^ 2 * t := (hCut₂ c₂ hR w hw).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right (min_le_right a₁ a₂) hR.le]))
    (div_nonneg hM₂ (sq_nonneg R)))
  change (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (E₁ + E₂) uR uR).re ≤ (M₁ + M₂) / R ^ 2 * t
  calc
    _ = e₁ * closedMass wR + closedMass vR * e₂ := by
      rw [fullDecoupledAtEnergyPair_scaledGroundBallFormCutoff_product_diag m₁ Y₁ m₂ Y₂ S
        (E₁ + E₂) c₁ c₂ hR v w u hu]
      dsimp only [e₁, e₂, vR, wR]
      ring
    _ ≤ (M₁ / R ^ 2 * t) * 1 + 1 * (M₂ / R ^ 2 * t) := add_le_add
      (mul_le_mul he₁ hMass₂ hm₂ (mul_nonneg (div_nonneg hM₁ (sq_nonneg R)) (Real.exp_nonneg _)))
      (by
        rw [mul_comm (closedMass vR) e₂, mul_comm (1 : ℝ) (M₂ / R ^ 2 * t)]
        exact mul_le_mul he₂ hMass₁ hm₁ (mul_nonneg (div_nonneg hM₂ (sq_nonneg R)) (Real.exp_nonneg _)))
    _ = _ := by rw [add_div]; ring

private theorem norm_nonnegative_hermitianPair_le_half_diagonals {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (hHerm : ∀ u v, conj (B u v) = B v u) (hpos : ∀ u, 0 ≤ (B u u).re) (u v : Q) :
    ‖B u v‖ ≤ ((B u u).re + (B v v).re) / 2 := by
  let z := B u v
  let r := ‖z‖
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz, norm_zero]
    exact div_nonneg (add_nonneg (hpos u) (hpos v)) (by norm_num)
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hSq : z * conj z = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hZ : B u v = z := rfl
  have hZ' : B v u = conj z := (hHerm u v).symm
  have hStarR : conj (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hArg : B ((r : ℂ) • u - conj z • v) ((r : ℂ) • u - conj z • v) =
      (r : ℂ) ^ 2 * (B u u + B v v) - 2 * (r : ℂ) ^ 3 := calc
    _ = (r : ℂ) ^ 2 * B u u + (z * conj z) * B v v - 2 * (r : ℂ) * (z * conj z) := by
      simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.map_smulₛₗ,
        ContinuousLinearMap.smul_apply, smul_eq_mul, hStarR, Complex.conj_conj, hZ, hZ']
      ring
    _ = _ := by rw [hSq]; ring
  have hC : (2 : ℂ) * (r : ℂ) ^ 3 = ((2 * r ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  have hh := hpos ((r : ℂ) • u - conj z • v)
  rw [hArg, hC, ← Complex.ofReal_pow, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.add_re, Complex.ofReal_re] at hh
  change r ≤ _
  apply (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  nlinarith only [hh]

set_option maxHeartbeats 4500000 in
/-- Every mixed entry of the decoupled threshold matrix between clipped
normalized product ground states obeys the same exponential energy bound. -/
theorem exists_norm_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_matrix_le
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R)
      (v₁ v₂ : sobolevGraphClosure S.card) (w₁ w₂ : sobolevGraphClosure (n - S.card)) (u₁ u₂ : fullProductFormDomain S),
      IsClosedFragmentGroundMinimizer m₁ (translate m₁ c₁ Z₁) S.card v₁ →
      IsClosedFragmentGroundMinimizer m₁ (translate m₁ c₁ Z₁) S.card v₂ →
      IsClosedFragmentGroundMinimizer m₂ (translate m₂ c₂ Z₂) (n - S.card) w₁ →
      IsClosedFragmentGroundMinimizer m₂ (translate m₂ c₂ Z₂) (n - S.card) w₂ →
      fullProductAmbientEmbedding S u₁ = spinorAmbientProduct S (formEmbedding S.card v₁).val
        (formEmbedding (n - S.card) w₁).val →
      fullProductAmbientEmbedding S u₂ = spinorAmbientProduct S (formEmbedding S.card v₂).val
        (formEmbedding (n - S.card) w₂).val →
      let E := fragmentGroundEnergy m₁ (translate m₁ c₁ Z₁) S.card +
        fragmentGroundEnergy m₂ (translate m₂ c₂ Z₂) (n - S.card)
      let F := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
      ‖fullDecoupledAtEnergyPair m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S E (F u₁) (F u₂)‖ ≤
        M / R ^ 2 * Real.exp (-a * R) := by
  obtain ⟨a, M, ha, hM, h⟩ := exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_excess_le
    m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  refine ⟨a, M, ha, hM, fun c₁ c₂ R hR v₁ v₂ w₁ w₂ u₁ u₂ hv₁ hv₂ hw₁ hw₂ hu₁ hu₂ => ?_⟩
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let E := fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)
  let F := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  change ‖B (F u₁) (F u₂)‖ ≤ _
  refine (norm_nonnegative_hermitianPair_le_half_diagonals B
    (fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E)
    (fullDecoupledAtGroundPair_nonneg m₁ Y₁ m₂ Y₂ S) (F u₁) (F u₂)).trans ?_
  have h₁ := h c₁ c₂ hR v₁ w₁ u₁ hv₁ hw₁ hu₁
  have h₂ := h c₁ c₂ hR v₂ w₂ u₂ hv₂ hw₂ hu₂
  change (B (F u₁) (F u₁)).re ≤ _ at h₁
  change (B (F u₂) (F u₂)).re ≤ _ at h₂
  linarith only [h₁, h₂]

/-- Conversion of the cutoff-excess estimate to a strictly higher inverse
power than the sixth-order interaction scale. -/
theorem scaledGroundCutoffEnergy_rate_le_inv_seventh {a M R : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hR : 0 < R) :
    M / R ^ 2 * Real.exp (-a * R) ≤ (Nat.factorial 5 : ℝ) * M / a ^ 5 / R ^ 7 := by
  have hPos : 0 < a * R := mul_pos ha hR
  have hExp := Real.pow_div_factorial_le_exp (a * R) hPos.le 5
  have hFact : 0 < (Nat.factorial 5 : ℝ) := by exact_mod_cast Nat.factorial_pos 5
  have hStep : Real.exp (-(a * R)) ≤ (Nat.factorial 5 : ℝ) / (a * R) ^ 5 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hPos 5)).mpr
    simpa only [one_mul, mul_one, mul_comm] using (div_le_iff₀ hFact).mp hExp
  calc
    _ ≤ M / R ^ 2 * ((Nat.factorial 5 : ℝ) / (a * R) ^ 5) :=
      mul_le_mul_of_nonneg_left (by rwa [show -a * R = -(a * R) by ring]) (div_nonneg hM (sq_nonneg _))
    _ = _ := by field_simp

end Isomerization
