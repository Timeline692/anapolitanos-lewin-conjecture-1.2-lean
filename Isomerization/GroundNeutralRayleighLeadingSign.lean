import Isomerization.GroundNeutralAngularExpansion
import Isomerization.Bridge

open scoped BigOperators

noncomputable section
namespace Isomerization

/-- At any fixed direction, a nonpositive exterior trial has nonpositive
first surviving coefficient. The lower coefficients need only vanish
at the direction being tested. -/
theorem neutralRayleighCoefficient_nonpositive_of_exterior_trial
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (e : Spatial) (z : PiLp 2 (fun _ : ι => ℂ)) (d : ℂ) (C T : ℝ) (k : Fin 4) :
    let A := neutralRayleighCoefficient m ν Z₁ Z₂ S u v e z d
    (∀ j < k, A j = 0) →
    (∀ r > T, assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e r (fun _ => d) z + C * r⁻¹ ^ 7 ≤ 0) →
    A k ≤ 0 := by
  intro A hZero hTrial
  let J (r : ℝ) (_ : Unit) :=
    assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e r (fun _ => d) z + C * r⁻¹ ^ 7
  let power : Fin 4 ⊕ Unit → ℕ := Sum.elim (fun j => j.val + 3) (fun _ => 7)
  let coeff (i : Fin 4 ⊕ Unit) (_ : Unit) : ℝ := Sum.elim A (fun _ => C) i
  have hLower (i : Fin 4 ⊕ Unit) (hne : i ≠ Sum.inl k)
      (hle : power i ≤ power (Sum.inl k)) (x : Unit) : coeff i x = 0 := by
    cases i with
    | inl j =>
      have hj : j.val ≠ k.val := fun h => hne (congrArg Sum.inl (Fin.ext h))
      change j.val + 3 ≤ k.val + 3 at hle
      exact hZero j (show j.val < k.val by omega)
    | inr j =>
      change 7 ≤ k.val + 3 at hle
      omega
  have hExact (r : ℝ) (x : Unit) : J r x = ∑ i : Fin 4 ⊕ Unit, coeff i x / r ^ power i := by
    rw [Fintype.sum_sum_type]
    simpa only [J, assignmentNeutralRayleighValue, A, coeff, power, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul] using
      assignmentNeutralRayleigh_with_error_eq_inverse_power_series m ν Z₁ Z₂ S u v e r C z d
  obtain ⟨B, _, hApprox⟩ := exists_uniform_scaled_inverse_power_of_vanishing_lower Finset.univ
    (Sum.inl k) (Finset.mem_univ _) power coeff J 1 (fun _ _ => continuous_const)
    (fun i _ => hLower i) (fun r _ => hExact r)
  refine leadingCoefficientNonpositive (A k) (max (T + 1) 1) B
    (fun r => r ^ (k.val + 3) * J r ()) ?_ ?_
  · intro r hr
    exact hApprox r (by rw [max_self]; exact (le_max_right _ _).trans hr) ()
  · intro r hr
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (zero_le_one.trans ((le_max_right _ _).trans hr)) _)
      (hTrial r ((lt_add_one T).trans_le ((le_max_left _ _).trans hr)))

end Isomerization
