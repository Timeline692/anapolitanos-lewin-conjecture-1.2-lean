import Isomerization.ComplementResolventBound

open ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {Q H P : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- Restrict a bounded physical perturbation through the fixed complement embedding. -/
def complementPhysicalPair (J : Q →L[ℂ] H) (V : H →L[ℂ] H) :
    Q →L⋆[ℂ] Q →L[ℂ] ℂ :=
  (toSesqForm (V.comp J)).comp J

theorem complementPhysicalPair_apply (J : Q →L[ℂ] H) (V : H →L[ℂ] H) (u v : Q) :
    complementPhysicalPair J V u v = inner ℂ (J u) (V (J v)) := rfl

theorem norm_complementPhysicalPair_apply_le (J : Q →L[ℂ] H) (V : H →L[ℂ] H) (u v : Q) :
    ‖complementPhysicalPair J V u v‖ ≤ ‖J‖ ^ 2 * ‖V‖ * ‖u‖ * ‖v‖ := by
  rw [complementPhysicalPair_apply]
  calc
    _ ≤ ‖J u‖ * ‖V (J v)‖ := norm_inner_le_norm _ _
    _ ≤ (‖J‖ * ‖u‖) * (‖V‖ * (‖J‖ * ‖v‖)) :=
      mul_le_mul (J.le_opNorm u) ((V.le_opNorm (J v)).trans
        (mul_le_mul_of_nonneg_left (J.le_opNorm v) (norm_nonneg V))) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem norm_complementPhysicalPair_le (J : Q →L[ℂ] H) (V : H →L[ℂ] H) :
    ‖complementPhysicalPair J V‖ ≤ ‖J‖ ^ 2 * ‖V‖ :=
  (complementPhysicalPair J V).opNorm_le_bound₂ (by positivity)
    (norm_complementPhysicalPair_apply_le J V)

theorem complementPhysicalPair_hermitian (J : Q →L[ℂ] H) (V : H →L[ℂ] H)
    (hV : ∀ u v, inner ℂ (V u) v = inner ℂ u (V v)) (u v : Q) :
    conj (complementPhysicalPair J V u v) = complementPhysicalPair J V v u := by
  rw [complementPhysicalPair_apply, complementPhysicalPair_apply, inner_conj_symm, hV]

/-- The shifted complementary form on a common graph Hilbert space. -/
def complementAtEnergyForm (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) (J : Q →L[ℂ] H)
    (V : H →L[ℂ] H) (energy : ℝ) : Q →L⋆[ℂ] Q →L[ℂ] ℂ :=
  B + complementPhysicalPair J V -
    (energy : ℂ) • complementPhysicalPair J (ContinuousLinearMap.id ℂ H)

theorem complementAtEnergyForm_apply (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) (J : Q →L[ℂ] H)
    (V : H →L[ℂ] H) (energy : ℝ) (u v : Q) :
    complementAtEnergyForm B J V energy u v =
      B u v + inner ℂ (J u) (V (J v)) - (energy : ℂ) * inner ℂ (J u) (J v) := by
  simp only [complementAtEnergyForm, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, complementPhysicalPair_apply,
    ContinuousLinearMap.id_apply]

/-- Size of a physical perturbation and of the energy parameter as forms in graph norm. -/
def complementPerturbationSize (J : Q →L[ℂ] H) (V : H →L[ℂ] H) (energy : ℝ) : ℝ :=
  ‖J‖ ^ 2 * (‖V‖ + |energy|)

theorem complementPerturbationSize_nonneg (J : Q →L[ℂ] H) (V : H →L[ℂ] H) (energy : ℝ) :
    0 ≤ complementPerturbationSize J V energy :=
  mul_nonneg (sq_nonneg _) (add_nonneg (norm_nonneg _) (abs_nonneg _))

theorem norm_complementAtEnergyForm_sub_apply_le (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (J : Q →L[ℂ] H) (V₁ V₂ : H →L[ℂ] H) (energy₁ energy₂ : ℝ) (u v : Q) :
    ‖complementAtEnergyForm B J V₂ energy₂ u v - complementAtEnergyForm B J V₁ energy₁ u v‖ ≤
      complementPerturbationSize J (V₂ - V₁) (energy₂ - energy₁) * ‖u‖ * ‖v‖ := by
  have hdiff :
      complementAtEnergyForm B J V₂ energy₂ u v - complementAtEnergyForm B J V₁ energy₁ u v =
        inner ℂ (J u) ((V₂ - V₁) (J v)) - ((energy₂ - energy₁ : ℝ) : ℂ) * inner ℂ (J u) (J v) := by
    simp only [complementAtEnergyForm_apply, ContinuousLinearMap.sub_apply, inner_sub_right,
      Complex.ofReal_sub]
    ring
  have hmass : ‖inner ℂ (J u) (J v)‖ ≤ ‖J‖ ^ 2 * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ‖J u‖ * ‖J v‖ := norm_inner_le_norm _ _
      _ ≤ (‖J‖ * ‖u‖) * (‖J‖ * ‖v‖) :=
        mul_le_mul (J.le_opNorm u) (J.le_opNorm v) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hdiff]
  calc
    _ ≤ ‖inner ℂ (J u) ((V₂ - V₁) (J v))‖ +
        ‖((energy₂ - energy₁ : ℝ) : ℂ) * inner ℂ (J u) (J v)‖ := norm_sub_le _ _
    _ ≤ ‖J‖ ^ 2 * ‖V₂ - V₁‖ * ‖u‖ * ‖v‖ + |energy₂ - energy₁| * (‖J‖ ^ 2 * ‖u‖ * ‖v‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add (by
        rw [← complementPhysicalPair_apply]
        exact norm_complementPhysicalPair_apply_le J (V₂ - V₁) u v)
        (mul_le_mul_of_nonneg_left hmass (abs_nonneg _))
    _ = _ := by unfold complementPerturbationSize; ring

theorem complementAtEnergyForm_coercive (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) {c : ℝ}
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) (J : Q →L[ℂ] H) (V : H →L[ℂ] H) (energy : ℝ) :
    ∀ u, (c - complementPerturbationSize J V energy) * ‖u‖ ^ 2 ≤
      (complementAtEnergyForm B J V energy u u).re := by
  intro u
  have h := norm_complementAtEnergyForm_sub_apply_le B J 0 V 0 energy u u
  have hzero : complementAtEnergyForm B J 0 0 u u = B u u := by simp [complementAtEnergyForm_apply]
  rw [hzero, sub_zero, sub_zero] at h
  have hre := (Complex.abs_re_le_norm (complementAtEnergyForm B J V energy u u - B u u)).trans h
  rw [Complex.sub_re] at hre
  nlinarith only [hB u, (abs_le.mp hre).1]

theorem complementAtEnergyForm_hermitian (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (hB : ∀ u v, conj (B u v) = B v u) (J : Q →L[ℂ] H) (V : H →L[ℂ] H)
    (hV : ∀ u v, inner ℂ (V u) v = inner ℂ u (V v)) (energy : ℝ) (u v : Q) :
    conj (complementAtEnergyForm B J V energy u v) = complementAtEnergyForm B J V energy v u := by
  simp only [complementAtEnergyForm_apply, map_sub, map_add, map_mul, Complex.conj_ofReal, hB,
    inner_conj_symm, hV]

variable [CompleteSpace Q]

/-- Actual inverse at the shifted energy on the fixed complementary form domain. -/
def complementAtEnergyInverse (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) {c : ℝ}
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) (J : Q →L[ℂ] H) (V : H →L[ℂ] H) (energy : ℝ)
    (hsmall : complementPerturbationSize J V energy < c) : Q →L[ℂ] Q :=
  coerciveFormInverse (complementAtEnergyForm B J V energy) (sub_pos.mpr hsmall)
    (complementAtEnergyForm_coercive B hB J V energy)

theorem complementAtEnergyInverse_weak (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) {c : ℝ}
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) (hHerm : ∀ u v, conj (B u v) = B v u)
    (J : Q →L[ℂ] H) (V : H →L[ℂ] H) (hV : ∀ u v, inner ℂ (V u) v = inner ℂ u (V v))
    (energy : ℝ) (hsmall : complementPerturbationSize J V energy < c) (f v : Q) :
    complementAtEnergyForm B J V energy v (complementAtEnergyInverse B hB J V energy hsmall f) = inner ℂ v f :=
  coerciveFormInverse_weak _ _ _ (complementAtEnergyForm_hermitian B hHerm J V hV energy) f v

theorem norm_complementAtEnergyInverse_sub_le (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) {c : ℝ}
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) (J : Q →L[ℂ] H) (V₁ V₂ : H →L[ℂ] H)
    (energy₁ energy₂ : ℝ) (h₁ : complementPerturbationSize J V₁ energy₁ < c)
    (h₂ : complementPerturbationSize J V₂ energy₂ < c) :
    ‖complementAtEnergyInverse B hB J V₁ energy₁ h₁ - complementAtEnergyInverse B hB J V₂ energy₂ h₂‖ ≤
      complementPerturbationSize J (V₂ - V₁) (energy₂ - energy₁) /
        ((c - complementPerturbationSize J V₁ energy₁) * (c - complementPerturbationSize J V₂ energy₂)) :=
  norm_coerciveFormInverse_sub_le_of_form_bound _ _ (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    (complementAtEnergyForm_coercive B hB J V₁ energy₁) (complementAtEnergyForm_coercive B hB J V₂ energy₂)
    (complementPerturbationSize_nonneg J _ _) (norm_complementAtEnergyForm_sub_apply_le B J V₁ V₂ energy₁ energy₂)

section Schur

variable (a : P →L⋆[ℂ] P →L[ℂ] ℂ) (C : P →L[ℂ] Q) (D : Q →L⋆[ℂ] Q →L[ℂ] ℂ)

/-- The full shifted form in ground and fixed complementary variables, with
the Riesz source for the off-diagonal block. -/
def realSchurBlock (u : P) (v : Q) : ℝ :=
  (a u u).re + 2 * (inner ℂ v (C u)).re + (D v v).re

/-- The reduced ground block after minimizing over the complement. -/
def realSchurReduced (G : Q →L[ℂ] Q) (u : P) : ℝ :=
  (a u u).re - (inner ℂ (G (C u)) (C u)).re

/-- Schur completion with the actual inverse solving the weak equation. -/
theorem realSchurBlock_eq_reduced_add {c : ℝ} (hc : 0 < c) (hD : ∀ v, c * ‖v‖ ^ 2 ≤ (D v v).re)
    (hHerm : ∀ v w, conj (D v w) = D w v) (u : P) (v : Q) :
    let G := coerciveFormInverse D hc hD
    realSchurBlock a C D u v = realSchurReduced a C G u +
      (D (v + G (C u)) (v + G (C u))).re := by
  let w := coerciveFormInverse D hc hD (C u)
  have hvw : D v w = inner ℂ v (C u) := coerciveFormInverse_weak D hc hD hHerm _ _
  have hww : D w w = inner ℂ w (C u) := coerciveFormInverse_weak D hc hD hHerm _ _
  have hwv : (D w v).re = (inner ℂ v (C u)).re := by
    rw [← hHerm v w, hvw, Complex.conj_re]
  change (a u u).re + 2 * (inner ℂ v (C u)).re + (D v v).re =
    (a u u).re - (inner ℂ w (C u)).re + (D (v + w) (v + w)).re
  simp only [map_add, ContinuousLinearMap.add_apply, Complex.add_re, hvw, hwv, hww]
  ring

/-- The reduced value is attained by the weak-inverse lift and bounds every
complementary choice from below. -/
theorem realSchurBlock_isLeast {c : ℝ} (hc : 0 < c) (hD : ∀ v, c * ‖v‖ ^ 2 ≤ (D v v).re)
    (hHerm : ∀ v w, conj (D v w) = D w v) (u : P) :
    IsLeast (Set.range (realSchurBlock a C D u))
      (realSchurReduced a C (coerciveFormInverse D hc hD) u) := by
  constructor
  · refine ⟨-coerciveFormInverse D hc hD (C u), ?_⟩
    rw [realSchurBlock_eq_reduced_add a C D hc hD hHerm]
    simp
  · rintro _ ⟨v, rfl⟩
    rw [realSchurBlock_eq_reduced_add a C D hc hD hHerm]
    exact le_add_of_nonneg_right ((mul_nonneg hc.le (sq_nonneg _)).trans (hD _))

theorem realSchurBlock_nonneg_iff {c : ℝ} (hc : 0 < c) (hD : ∀ v, c * ‖v‖ ^ 2 ≤ (D v v).re)
    (hHerm : ∀ v w, conj (D v w) = D w v) :
    (∀ u v, 0 ≤ realSchurBlock a C D u v) ↔
      ∀ u, 0 ≤ realSchurReduced a C (coerciveFormInverse D hc hD) u := by
  constructor
  · intro h u
    obtain ⟨v, hv⟩ := (realSchurBlock_isLeast a C D hc hD hHerm u).1
    exact hv ▸ h u v
  · intro h u v
    exact (h u).trans ((realSchurBlock_isLeast a C D hc hD hHerm u).2 ⟨v, rfl⟩)

end Schur

/-- At the chosen energy, the minimum along each complementary fiber is
exactly the reduced ground form computed by the shifted weak inverse. -/
theorem realSchurBlock_atEnergy_isLeast (a : P →L⋆[ℂ] P →L[ℂ] ℂ) (C : P →L[ℂ] Q)
    (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) {c : ℝ} (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re)
    (hHerm : ∀ u v, conj (B u v) = B v u) (J : Q →L[ℂ] H) (V : H →L[ℂ] H)
    (hV : ∀ u v, inner ℂ (V u) v = inner ℂ u (V v)) (energy : ℝ)
    (hsmall : complementPerturbationSize J V energy < c) (u : P) :
    IsLeast (Set.range (realSchurBlock a C (complementAtEnergyForm B J V energy) u))
      (realSchurReduced a C (complementAtEnergyInverse B hB J V energy hsmall) u) :=
  realSchurBlock_isLeast a C _ (sub_pos.mpr hsmall) (complementAtEnergyForm_coercive B hB J V energy)
    (complementAtEnergyForm_hermitian B hHerm J V hV energy) u

/-- A full lower form bound at the chosen energy is equivalent to
nonnegativity of the reduced ground form. -/
theorem realSchurBlock_atEnergy_nonneg_iff (a : P →L⋆[ℂ] P →L[ℂ] ℂ) (C : P →L[ℂ] Q)
    (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) {c : ℝ} (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re)
    (hHerm : ∀ u v, conj (B u v) = B v u) (J : Q →L[ℂ] H) (V : H →L[ℂ] H)
    (hV : ∀ u v, inner ℂ (V u) v = inner ℂ u (V v)) (energy : ℝ)
    (hsmall : complementPerturbationSize J V energy < c) :
    (∀ u v, 0 ≤ realSchurBlock a C (complementAtEnergyForm B J V energy) u v) ↔
      ∀ u, 0 ≤ realSchurReduced a C (complementAtEnergyInverse B hB J V energy hsmall) u :=
  realSchurBlock_nonneg_iff a C _ (sub_pos.mpr hsmall) (complementAtEnergyForm_coercive B hB J V energy)
    (complementAtEnergyForm_hermitian B hHerm J V hV energy)

end Isomerization
