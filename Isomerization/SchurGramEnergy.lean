import Isomerization.SchurEffectiveEnergy

noncomputable section

namespace Isomerization

section Cutoff

variable {H P : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup P] [NormedSpace ℂ P]

/-- The coefficient-to-physical map with codomain the exact cutoff image. -/
def cutoffRangeMap (T : P →L[ℂ] H) : P →L[ℂ] LinearMap.range T.toLinearMap :=
  T.codRestrict _ fun p => ⟨p, rfl⟩

theorem cutoffRangeMap_surjective (T : P →L[ℂ] H) : Function.Surjective (cutoffRangeMap T) := by
  intro p
  obtain ⟨z, hz⟩ := p.property
  exact ⟨z, Subtype.ext hz⟩

end Cutoff

/-- The physical threshold form is pulled back by the cutoff map. At a unit
reference vector the energy shift acts on the cutoff mass. Its difference
from the scalar shift costs the product of the energy and mass errors. -/
theorem schur_threshold_abs_sub_effective_min_of_cutoff_mass
    {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (T : P →L[ℂ] K) (hT : Function.Surjective T)
    (C : K →L⋆[ℂ] K →L[ℂ] ℂ)
    (hPSD : ∀ p, 0 ≤ (C p p).re)
    (hKer : ∃ p : K, p ≠ 0 ∧ ∀ q : K, C q p = 0)
    (low correction lowModel correctionModel : P → ℂ)
    (E E₀ : ℝ) {r A B I M : ℝ} (hShift : |E - E₀| ≤ I * r⁻¹)
    (hMass : ∀ p : P, ‖p‖ = 1 → |‖T p‖ ^ 2 - 1| ≤ M * r⁻¹ ^ 6)
    (hSchur : ∀ p : P, ‖p‖ = 1 →
      C (T p) (T p) = ((E₀ - E : ℝ) : ℂ) * ((‖T p‖ ^ 2 : ℝ) : ℂ) + low p - correction p)
    (hLow : ∀ p : P, ‖p‖ = 1 → ‖low p - lowModel p‖ ≤ A * r⁻¹ ^ 7)
    (hCorr : ∀ p : P, ‖p‖ = 1 → ‖correction p - correctionModel p‖ ≤ B * r⁻¹ ^ 7) :
    |E - E₀ - sInf {a : ℝ | ∃ p : P, ‖p‖ = 1 ∧ a = (lowModel p - correctionModel p).re}| ≤
      (A + I * M + B) * r⁻¹ ^ 7 := by
  let C' : P →L⋆[ℂ] P →L[ℂ] ℂ := ((C.flip.comp T).flip).comp T
  have hPSD' (p : P) : 0 ≤ (C' p p).re := hPSD (T p)
  have hKer' : ∃ p : P, p ≠ 0 ∧ ∀ q : P, C' q p = 0 := by
    obtain ⟨k, hk, hz⟩ := hKer
    obtain ⟨p, hp⟩ := hT k
    refine ⟨p, ?_, fun q => ?_⟩
    · rintro rfl
      exact hk (hp.symm.trans T.map_zero)
    · change C (T q) (T p) = 0
      rw [hp]
      exact hz (T q)
  let defect (p : P) : ℂ := ((E₀ - E : ℝ) : ℂ) * ((‖T p‖ ^ 2 - 1 : ℝ) : ℂ)
  refine schur_threshold_abs_sub_effective_min_le C' hPSD' hKer'
    (fun p => low p + defect p) correction lowModel correctionModel E E₀ ?_ ?_ hCorr
  · intro p hp
    change C (T p) (T p) = _
    rw [hSchur p hp]
    simp only [defect, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · intro p hp
    have hDefect : ‖defect p‖ ≤ I * M * r⁻¹ ^ 7 := by
      simp only [defect, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm E₀ E]
      calc
        |E - E₀| * |‖T p‖ ^ 2 - 1| ≤ (I * r⁻¹) * (M * r⁻¹ ^ 6) :=
          mul_le_mul hShift (hMass p hp) (abs_nonneg _) ((abs_nonneg _).trans hShift)
        _ = _ := by ring
    calc
      ‖low p + defect p - lowModel p‖ = ‖low p - lowModel p + defect p‖ := by
        congr 1
        ring
      _ ≤ ‖low p - lowModel p‖ + ‖defect p‖ := norm_add_le _ _
      _ ≤ (A + I * M) * r⁻¹ ^ 7 := by
        rw [add_mul]
        exact add_le_add (hLow p hp) hDefect

end Isomerization
