import Isomerization.SchurGramEnergy
import Isomerization.PhysicalSchurWeakSolution

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

/-- Combine the true threshold witness with the physical low form and the
pointwise weak solutions on its complement. The model is minimized over
the uncut reference sphere, using the actual cutoff range for the Schur form. -/
theorem abs_sub_effective_min_of_cutoff_weakSolutions
    {P D H : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : D →L[ℂ] H) (T : P →L[ℂ] H)
    (L : LinearMap.range T.toLinearMap →L[ℂ] D)
    (hL : ∀ p : LinearMap.range T.toLinearMap, J (L p) = p.val)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (hF : ∀ u v, conj (F u v) = F v u)
    (hThreshold : (∀ u, 0 ≤ (F u u).re) ∧ ∃ u, ‖J u‖ = 1 ∧ (F u u).re = 0)
    {g : ℝ} (hg : 0 < g)
    (hG : ∀ w : physicalLowComplementFormDomain J (LinearMap.range T.toLinearMap),
      g * ‖w‖ ^ 2 ≤ (F w.val w.val).re)
    (low lowModel correctionModel : P → ℂ) (E E₀ : ℝ) {r A B I M : ℝ}
    (hShift : |E - E₀| ≤ I * r⁻¹)
    (hMass : ∀ p : P, ‖p‖ = 1 → |‖T p‖ ^ 2 - 1| ≤ M * r⁻¹ ^ 6)
    (hLowForm : ∀ p : P, ‖p‖ = 1 →
      F (L (cutoffRangeMap T p)) (L (cutoffRangeMap T p)) =
        ((E₀ - E : ℝ) : ℂ) * ((‖T p‖ ^ 2 : ℝ) : ℂ) + low p)
    (hLow : ∀ p : P, ‖p‖ = 1 → ‖low p - lowModel p‖ ≤ A * r⁻¹ ^ 7)
    (hWeak : ∀ p : P, ‖p‖ = 1 →
      ∃ z : physicalLowComplementFormDomain J (LinearMap.range T.toLinearMap),
        (∀ w : physicalLowComplementFormDomain J (LinearMap.range T.toLinearMap),
          F w.val z.val = F w.val (L (cutoffRangeMap T p))) ∧
        ‖F z.val z.val - correctionModel p‖ ≤ B * r⁻¹ ^ 7) :
    |E - E₀ - sInf {a : ℝ | ∃ p : P, ‖p‖ = 1 ∧ a = (lowModel p - correctionModel p).re}| ≤
      (A + I * M + B) * r⁻¹ ^ 7 := by
  classical
  let K := LinearMap.range T.toLinearMap
  letI : FiniteDimensional ℂ K := Module.Finite.range T.toLinearMap
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  let C := physicalSchurPair J K L F hg hG
  have hTrue := (physicalSchurPair_ground_threshold_iff J K L F hg hG hL hF).mp hThreshold
  choose z hEq hBound using hWeak
  let correction (p : P) : ℂ := if hp : ‖p‖ = 1 then F (z p hp).val (z p hp).val else 0
  refine schur_threshold_abs_sub_effective_min_of_cutoff_mass (cutoffRangeMap T)
    (cutoffRangeMap_surjective T) C hTrue.1 hTrue.2 low correction lowModel correctionModel E E₀
    hShift hMass ?_ hLow ?_
  · intro p hp
    change C (cutoffRangeMap T p) (cutoffRangeMap T p) =
      ((E₀ - E : ℝ) : ℂ) * ((‖T p‖ ^ 2 : ℝ) : ℂ) + low p - correction p
    calc
      _ = F (L (cutoffRangeMap T p)) (L (cutoffRangeMap T p)) - F (z p hp).val (z p hp).val :=
        physicalSchurDiagonal_eq_sub_of_weakSolution J K L F hF hg hG (cutoffRangeMap T p) (z p hp) (hEq p hp)
      _ = _ := by rw [hLowForm p hp]; simp only [correction, dif_pos hp]
  · intro p hp
    simpa only [correction, dif_pos hp] using hBound p hp

end Isomerization
