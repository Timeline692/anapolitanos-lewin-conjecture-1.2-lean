import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open Set Filter
open scoped Topology

namespace Isomerization

/-- The complex quadratic cone for the highest spherical harmonic component. -/
def complexNullCone : Set (Fin 3 → ℂ) := {z | ∑ i, z i ^ 2 = 0}

private def nullConeParam (p : ℂ × ℂ) : Fin 3 → ℂ :=
  ![p.1 ^ 2 - p.2 ^ 2, Complex.I * (p.1 ^ 2 + p.2 ^ 2), 2 * p.1 * p.2]

private theorem nullConeParam_mem (p : ℂ × ℂ) : nullConeParam p ∈ complexNullCone := by
  change ∑ i, nullConeParam p i ^ 2 = 0
  rw [Fin.sum_univ_three]
  change (p.1 ^ 2 - p.2 ^ 2) ^ 2 + (Complex.I * (p.1 ^ 2 + p.2 ^ 2)) ^ 2 +
    (2 * p.1 * p.2) ^ 2 = 0
  linear_combination (p.1 ^ 2 + p.2 ^ 2) ^ 2 * Complex.I_sq

private theorem exists_nullConeParam {z : Fin 3 → ℂ} (hz : z ∈ complexNullCone) :
    ∃ p, nullConeParam p = z := by
  change ∑ i, z i ^ 2 = 0 at hz
  rw [Fin.sum_univ_three] at hz
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((z 0 - Complex.I * z 1) / 2) zero_lt_two
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-(z 0 + Complex.I * z 1) / 2) zero_lt_two
  have hsq : (2 * s * t) ^ 2 = z 2 ^ 2 := calc
    _ = 4 * (s ^ 2 * t ^ 2) := by ring
    _ = _ := by
      rw [hs, ht]
      linear_combination -hz + z 1 ^ 2 * Complex.I_sq
  obtain ⟨t', ht', hm⟩ : ∃ t', t' ^ 2 = t ^ 2 ∧ 2 * s * t' = z 2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨t, rfl, h⟩
    · refine ⟨-t, neg_sq t, ?_⟩
      linear_combination -h
  refine ⟨(s, t'), ?_⟩
  funext i
  fin_cases i
  · change s ^ 2 - t' ^ 2 = z 0
    rw [ht', hs, ht]
    ring
  · change Complex.I * (s ^ 2 + t' ^ 2) = z 1
    rw [ht', hs, ht]
    linear_combination -(z 1) * Complex.I_sq
  · exact hm

private theorem analyticOnNhd_nullConeParam : AnalyticOnNhd ℂ nullConeParam univ := by
  apply analyticOnNhd_pi_iff.2
  intro i
  have hs := (analyticOnNhd_fst (𝕜 := ℂ) (t := (univ : Set (ℂ × ℂ)))).pow
  have ht := (analyticOnNhd_snd (𝕜 := ℂ) (t := (univ : Set (ℂ × ℂ)))).pow
  fin_cases i
  · change AnalyticOnNhd ℂ (fun p : ℂ × ℂ => p.1 ^ 2 - p.2 ^ 2) univ
    exact (hs 2).sub (ht 2)
  · change AnalyticOnNhd ℂ (fun p : ℂ × ℂ => Complex.I * (p.1 ^ 2 + p.2 ^ 2)) univ
    exact analyticOnNhd_const.mul ((hs 2).add (ht 2))
  · change AnalyticOnNhd ℂ (fun p : ℂ × ℂ => 2 * p.1 * p.2) univ
    exact (analyticOnNhd_const.mul analyticOnNhd_fst).mul analyticOnNhd_snd

/-- An ambient analytic function which vanishes where a continuous test is
nonzero on the cone vanishes everywhere on the cone, provided the test is
nonzero at some cone point. The polynomial parametrization also covers the vertex. -/
theorem eq_zero_on_complexNullCone_of_nonzero_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : (Fin 3 → ℂ) → ℂ} {g : (Fin 3 → ℂ) → E}
    (hf : Continuous f) (hg : AnalyticOnNhd ℂ g univ)
    {z₀ : Fin 3 → ℂ} (hz₀ : z₀ ∈ complexNullCone) (hn₀ : f z₀ ≠ 0)
    (hzero : ∀ z ∈ complexNullCone, f z ≠ 0 → g z = 0) :
    ∀ z ∈ complexNullCone, g z = 0 := by
  obtain ⟨q₀, hq₀⟩ := exists_nullConeParam hz₀
  have ha : AnalyticOnNhd ℂ (g ∘ nullConeParam) univ :=
    fun q hq => (hg _ (mem_univ _)).comp (analyticOnNhd_nullConeParam q hq)
  have hop : IsOpen {q | f (nullConeParam q) ≠ 0} :=
    isOpen_ne_fun (hf.comp (continuousOn_univ.mp analyticOnNhd_nullConeParam.continuousOn))
      continuous_const
  have hn : {q | f (nullConeParam q) ≠ 0} ∈ 𝓝 q₀ := hop.mem_nhds (by
    change f (nullConeParam q₀) ≠ 0
    rwa [hq₀])
  have hLocal : g ∘ nullConeParam =ᶠ[𝓝 q₀] 0 := by
    filter_upwards [hn] with q hq
    exact hzero _ (nullConeParam_mem q) hq
  have hAll := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ q₀) hLocal
  intro z hz
  obtain ⟨q, rfl⟩ := exists_nullConeParam hz
  exact hAll (mem_univ q)

end Isomerization
