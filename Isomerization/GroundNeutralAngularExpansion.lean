import Isomerization.AssignmentNeutralFixedRayleigh
import Isomerization.ExteriorAngularExpansion
import Isomerization.PuncturedSpatialSphere

noncomputable section
namespace Isomerization

/-- The exact neutral trial has a uniform normalized angular expansion.
The leading index is the first nonzero permanent coefficient through
order five, or the sixth-order coefficient if those three vanish. -/
theorem exists_assignmentNeutralRayleigh_normalized_angular_expansion
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z : PiLp 2 (fun _ : ι => ℂ)) (dispersion : UnitSpatialSphere → ℂ) (C : ℝ) :
    let A (j : Fin 4) (e : UnitSpatialSphere) :=
      neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z (dispersion e) j
    let J (r : ℝ) (e : UnitSpatialSphere) :=
      assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e.val r (fun _ => dispersion e) z + C * r⁻¹ ^ 7
    (∀ j, Continuous (A j)) →
    ∃ k : Fin 4, (∀ j < k, ∀ e, A j e = 0) ∧ (k = 3 ∨ ∃ e, A k e ≠ 0) ∧
      ∃ B ≥ 0, ∀ r, 1 ≤ r → ∀ e, |r ^ (k.val + 3) * J r e - A k e| ≤ B / r := by
  classical
  intro A J hA
  let lower := Finset.univ.filter (fun j : Fin 4 => j < 3 ∧ ∃ e, A j e ≠ 0)
  have hLead : ∃ k : Fin 4, (∀ j < k, ∀ e, A j e = 0) ∧ (k = 3 ∨ ∃ e, A k e ≠ 0) := by
    by_cases h : lower.Nonempty
    · let k := lower.min' h
      have hk : k ∈ lower := Finset.min'_mem lower h
      have hk' := (Finset.mem_filter.mp hk).2
      refine ⟨k, fun j hj e => ?_, Or.inr hk'.2⟩
      by_contra hne
      exact (not_lt_of_ge (Finset.min'_le lower j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.trans hk'.1, e, hne⟩))) hj
    · refine ⟨3, fun j hj e => ?_, Or.inl rfl⟩
      by_contra hne
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, e, hne⟩⟩
  obtain ⟨k, hZero, hKind⟩ := hLead
  let powers : Fin 4 ⊕ Unit → ℕ := Sum.elim (fun j => j.val + 3) (fun _ => 7)
  let coeff : Fin 4 ⊕ Unit → UnitSpatialSphere → ℝ := Sum.elim A (fun _ _ => C)
  have hCoeff (i : Fin 4 ⊕ Unit) : Continuous (coeff i) := by
    cases i with
    | inl j => exact hA j
    | inr _ => exact continuous_const
  have hLower (i : Fin 4 ⊕ Unit) (hne : i ≠ Sum.inl k)
      (hLe : powers i ≤ powers (Sum.inl k)) (e : UnitSpatialSphere) : coeff i e = 0 := by
    cases i with
    | inl j =>
      have hj : j.val ≠ k.val := fun h => hne (congrArg Sum.inl (Fin.ext h))
      change j.val + 3 ≤ k.val + 3 at hLe
      exact hZero j (show j.val < k.val by omega) e
    | inr j =>
      change 7 ≤ k.val + 3 at hLe
      omega
  have hExact (r : ℝ) (e : UnitSpatialSphere) : J r e =
      ∑ i : Fin 4 ⊕ Unit, coeff i e / r ^ powers i := by
    rw [Fintype.sum_sum_type]
    simpa only [J, assignmentNeutralRayleighValue, A, coeff, powers, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul] using
      assignmentNeutralRayleigh_with_error_eq_inverse_power_series m ν Z₁ Z₂ S u v e.val r C z (dispersion e)
  refine ⟨k, hZero, hKind, ?_⟩
  simpa only [max_self] using
    exists_uniform_scaled_inverse_power_of_vanishing_lower Finset.univ (Sum.inl k) (Finset.mem_univ _)
      powers coeff J 1 (fun i _ => hCoeff i) (fun i _ => hLower i) (fun r _ => hExact r)

end Isomerization
