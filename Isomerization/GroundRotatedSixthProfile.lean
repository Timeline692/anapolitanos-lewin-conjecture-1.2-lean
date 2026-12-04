import Isomerization.GroundRotatedPermanentContinuity
import Isomerization.AssignmentNeutralUniformSixth
import Isomerization.GroundDipoleBodyTensorField
import Isomerization.GroundNeutralRayleighLeadingSign
import Isomerization.SpatialSO3Topology

open Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxHeartbeats 4200000 in
/-- The sixth-order buffered inequality at a direction where all lower
permanent terms vanish gives a strictly negative sixth coefficient. -/
theorem neutralRayleighCoefficient_sixth_le_neg_of_buffered_lower_zero
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (e : Spatial) (z : EuclideanSpace ℂ ι) (d : ℂ) (C T δ : ℝ) :
    let A := neutralRayleighCoefficient m ν Z₁ Z₂ S u v e z d
    (∀ j < (3 : Fin 4), A j = 0) →
    (∀ r > T, assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e r (fun _ => d) z +
      C * r⁻¹ ^ 7 ≤ -(δ / r ^ (6 : ℕ))) → A 3 ≤ -δ := by
  intro A hLow hTrial
  have hSeries (r : ℝ) :
      assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e r (fun _ => d) z + C * r⁻¹ ^ 7 =
        A 3 / r ^ (6 : ℕ) + C / r ^ (7 : ℕ) := by
    rw [assignmentNeutralRayleighValue, assignmentNeutralRayleigh_with_error_eq_inverse_power_series,
      Fin.sum_univ_four]
    change A 0 / _ + A 1 / _ + A 2 / _ + A 3 / _ + C / _ = _
    simp only [hLow 0 (by decide), hLow 1 (by decide), hLow 2 (by decide), zero_div, zero_add]
    rfl
  have hA : A 3 + δ ≤ 0 := by
    refine leadingCoefficientNonpositive (A 3 + δ) (max 1 (T + 1)) |C|
      (fun r => A 3 + δ + C / r) ?_ ?_
    · intro r hr
      have hr₀ : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
      rw [add_sub_cancel_left, abs_div, abs_of_pos hr₀]
    · intro r hr
      have hr₀ : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
      have hT : T < r := (lt_add_one T).trans_le ((le_max_right _ _).trans hr)
      have h := hTrial r hT
      rw [hSeries] at h
      have hScale := mul_le_mul_of_nonneg_left h (pow_nonneg hr₀.le (6 : ℕ))
      have hL : r ^ (6 : ℕ) * (A 3 / r ^ (6 : ℕ) + C / r ^ (7 : ℕ)) = A 3 + C / r := by
        field_simp [hr₀.ne']
      have hR : r ^ (6 : ℕ) * -(δ / r ^ (6 : ℕ)) = -δ := by
        field_simp [hr₀.ne']
      rw [hL, hR] at hScale
      linarith only [hScale]
  linarith only [hA]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 19000000 in
/-- When the degree-two and degree-three diagonal terms vanish, the
actual normalized trial has a continuous sixth-order margin in all
independent rigid rotations. Its value above the quartic term is the
physical degree-five permanent coefficient less the physical dispersion. -/
theorem exists_continuous_groundProduct_scaled_sixth_upper_rigid
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (C r₀ : ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (h₁ : S.card ≤ m₁.electrons) (h₂ : n - S.card ≤ m₂.electrons)
      (_ : 0 < S.card) (_ : 0 < n - S.card)
      (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (_ : ∀ i, IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u i))
      (_ : ∀ i, IsClosedFragmentGroundMinimizer m₂ (Q true) (n - S.card) (v i))
      (D : (Spatial ≃ₗᵢ[ℝ] Spatial) → (Spatial ≃ₗᵢ[ℝ] Spatial) →
        (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → EuclideanSpace ℂ ι → ℂ),
    let ZA (A : Spatial ≃ₗᵢ[ℝ] Spatial) := rotateConfiguration m₁ A (Q false)
    let ZB (B : Spatial ≃ₗᵢ[ℝ] Spatial) := rotateConfiguration m₂ B (Q true)
    let uA (A : Spatial ≃ₗᵢ[ℝ] Spatial) (i : ι) := rotateClosedForm S.card A (u i)
    let vB (B : Spatial ≃ₗᵢ[ℝ] Spatial) (i : ι) := rotateClosedForm (n - S.card) B (v i)
    (∀ A B, AssignmentNeutralDispersionModel m ν σ (ZA A) (ZB B) h₁ h₂ (uA A) (vB B) (D A B)) →
    (∀ A B, AssignmentNeutralExpansionBound m ν σ (ZA A) (ZB B) (uA A) (vB B) (D A B)
      (fun Y _ _ => groundEnergy m Y) C r₀) →
    ∀ (e : {e : Spatial // ‖e‖ = 1}) (ψ : EuclideanSpace ℂ ι), ‖ψ‖ = 1 →
    let P (A B : SpatialSO3) (k : Fin 6) :=
      (bodyFrameMultipoleMatrixCoefficient m ν (ZA A.toIsometry) (ZB B.toIsometry) S
        (uA A.toIsometry) (vB B.toIsometry) (fun i => ψ i) (fun i => ψ i) e.val k).re
    let E := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
    (∀ A B, P A B 2 = 0 ∧ P A B 3 = 0) →
      ∃ margin : SpatialSO3 × SpatialSO3 → ℝ, Continuous margin ∧
        (∀ A B, margin (A, B) = P A B 5 - (D A.toIsometry B.toIsometry (fun _ => 0) e ψ).re) ∧
        ∀ (A B : SpatialSO3) (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
          r₀ ≤ r → c true - c false = r • e.val →
          nuclearFragmentConfiguration m Y ν false = translate m₁ (c false) (ZA A.toIsometry) →
          nuclearFragmentConfiguration m Y ν true = translate m₂ (c true) (ZB B.toIsometry) →
          r ^ (6 : ℕ) * (groundEnergy m Y - E) ≤ r * P A B 4 + margin (A, B) + C / r := by
  intro S m₁ m₂ h₁ h₂ hn₁ hn₂ u v hu hv D ZA ZB uA vB hD hBound e ψ hψ P E hLow
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂
  obtain ⟨_, _, U, hU, _, _⟩ := exists_fullDecoupledAmbientReducedInverse m₁ (Q false) m₂ (Q true) S hb₁ hb₂
  obtain ⟨F, hF, hEval⟩ := exists_continuous_assignmentDispersion_bodyTensor
    (m := m) (ν := ν) (σ := σ) (Z₁ := Q false) (Z₂ := Q true) (h₁ := h₁) (h₂ := h₂)
    (u := u) (v := v) D hD U hU
  let m6 (p : SpatialSO3 × SpatialSO3) := P p.1 p.2 5 - (F (p.1, p.2, e, ψ)).re
  have hP : Continuous (fun p : SpatialSO3 × SpatialSO3 => P p.1 p.2 5) :=
    continuous_bodyFrameMultipoleMatrixCoefficient_real_rotations m ν (Q false) (Q true) S u v
      hn₁ hn₂ h₁ h₂ hu hv (fun i => ψ i) (fun i => ψ i) e.val e.property 5
  have hM : Continuous m6 := hP.sub
    (Complex.continuous_re.comp (hF.comp (continuous_fst.prodMk
      (continuous_snd.prodMk continuous_const))))
  have hEvalM (A B : SpatialSO3) :
      m6 (A, B) = P A B 5 - (D A.toIsometry B.toIsometry (fun _ => 0) e ψ).re := by
    dsimp only [m6]
    rw [hEval]
  refine ⟨m6, hM, hEvalM, fun A B Y c r hr hSep hY₁ hY₂ => ?_⟩
  let A' := A.toIsometry
  let B' := B.toIsometry
  have hU' (i : ι) : IsClosedFragmentGroundMinimizer m₁ (ZA A') S.card (uA A' i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ (Q false) A' _ (hu i)
  have hV' (i : ι) : IsClosedFragmentGroundMinimizer m₂ (ZB B') (n - S.card) (vB B' i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ (Q true) B' _ (hv i)
  have hBelow := (hBound A' B').fixed_unit_rayleigh_upper_scaled_fifth (hD A' B') hn₁ hn₂ hU' hV'
    Y c e r hr hSep hY₁ hY₂ ψ hψ
  have hY₀ : neutralRayleighCoefficient m ν (ZA A') (ZB B') S (uA A') (vB B') e.val ψ (D A' B' c e ψ) 0 = 0 := by
    simpa only [neutralRayleighCoefficient, show (0 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using (hLow A B).1
  have hY₁' : neutralRayleighCoefficient m ν (ZA A') (ZB B') S (uA A') (vB B') e.val ψ (D A' B' c e ψ) 1 = 0 := by
    simpa only [neutralRayleighCoefficient, show (1 : Fin 4) ≠ 3 by decide, if_false, sub_zero] using (hLow A B).2
  have hE₀ : fullProductGroundEnergy m₁ (ZA A') m₂ (ZB B') S = E := by
    simp only [E, ZA, ZB, fullProductGroundEnergy, fragmentGroundEnergy_rotate]
  have h5 := hBelow hY₀ hY₁'
  rw [hE₀, (hD A' B').eq_at_zero_centers c e ψ] at h5
  have h5' : r ^ (5 : ℕ) * (groundEnergy m Y - E) ≤ P A B 4 + m6 (A, B) * r⁻¹ + C * r⁻¹ ^ 2 := by
    rw [hEvalM]
    simpa only [neutralRayleighCoefficient, show (2 : Fin 4) ≠ 3 by decide, if_false, sub_zero, if_pos rfl] using h5
  have hr₀ : 0 < r := zero_lt_one.trans_le ((hBound A' B').2.1.trans hr)
  calc
    _ = r * (r ^ (5 : ℕ) * (groundEnergy m Y - E)) := by ring
    _ ≤ r * (P A B 4 + m6 (A, B) * r⁻¹ + C * r⁻¹ ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left h5' hr₀.le
    _ = _ := by field_simp [hr₀.ne']

end Isomerization
