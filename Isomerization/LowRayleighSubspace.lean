import Isomerization.FixedComplementSchur
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

open ContinuousLinearMap

noncomputable section

namespace Isomerization

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Add a bounded physical perturbation to the real energy on a common
form domain. -/
def physicalPerturbedEnergy (J : D →L[ℂ] H) (V : H →L[ℂ] H) (q : D → ℝ) (u : D) : ℝ :=
  q u + (inner ℂ (J u) (V (J u))).re

theorem physicalPerturbedEnergy_abs_sub_le (J : D →L[ℂ] H) (V : H →L[ℂ] H) (q : D → ℝ) (u : D) :
    |physicalPerturbedEnergy J V q u - q u| ≤ ‖V‖ * ‖J u‖ ^ 2 := by
  rw [physicalPerturbedEnergy, add_sub_cancel_left]
  calc
    _ ≤ ‖inner ℂ (J u) (V (J u))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖J u‖ * ‖V (J u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖J u‖ * (‖V‖ * ‖J u‖) := mul_le_mul_of_nonneg_left (V.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

section Gap

variable (J : D →L[ℂ] H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
  (q₀ q₁ : D → ℝ) {E₀ g δ ε : ℝ}
  (hg : 0 < g)
  (hgap : ∀ u, g * ‖J u - K.starProjection (J u)‖ ^ 2 ≤ q₀ u - E₀ * ‖J u‖ ^ 2)
  (hperturb : ∀ u, |q₁ u - q₀ u| ≤ δ * ‖J u‖ ^ 2)

include hg hgap hperturb

/-- A low perturbed Rayleigh vector is close to the reference ground range. -/
theorem lowRayleigh_distance_sq_le (u : D) (hlow : q₁ u ≤ (E₀ + δ + ε) * ‖J u‖ ^ 2) :
    ‖J u - K.starProjection (J u)‖ ^ 2 ≤ ((2 * δ + ε) / g) * ‖J u‖ ^ 2 := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hg).mpr
  have h := (abs_le.mp (hperturb u)).1
  nlinarith only [hgap u, hlow, h]

/-- For a linear low-Rayleigh subspace, projecting its physical values
onto the reference ground space is injective when the energy window is small. -/
theorem lowRayleighOrthogonalProjection_injective (S : Submodule ℂ D) (hJ : Function.Injective J)
    (hsmall : 2 * δ + ε < g) (hS : ∀ u ∈ S, q₁ u ≤ (E₀ + δ + ε) * ‖J u‖ ^ 2) :
    Function.Injective ((K.orthogonalProjection.comp J).comp S.subtypeL) := by
  intro x y hxy
  let u : D := x.val - y.val
  have hu : u ∈ S := S.sub_mem x.property y.property
  have hz : K.orthogonalProjection (J u) = 0 := by
    change K.orthogonalProjection (J x.val) = K.orthogonalProjection (J y.val) at hxy
    dsimp only [u]
    rw [map_sub, map_sub, hxy, sub_self]
  have hz' : K.starProjection (J u) = 0 := by
    rw [Submodule.starProjection_apply, hz, Submodule.coe_zero]
  have hd := lowRayleigh_distance_sq_le J K q₀ q₁ hg hgap hperturb u (hS u hu)
  rw [hz', sub_zero] at hd
  have hJu : J u = 0 := by
    by_contra hne
    have hlt := mul_lt_mul_of_pos_right ((div_lt_one hg).mpr hsmall)
      (pow_pos (norm_pos_iff.mpr hne) 2)
    exact (not_lt_of_ge hd) (by simpa only [one_mul] using hlt)
  exact Subtype.ext (sub_eq_zero.mp (hJ (hJu.trans (map_zero J).symm)))

theorem lowRayleigh_finiteDimensional (S : Submodule ℂ D) [FiniteDimensional ℂ K]
    (hJ : Function.Injective J) (hsmall : 2 * δ + ε < g)
    (hS : ∀ u ∈ S, q₁ u ≤ (E₀ + δ + ε) * ‖J u‖ ^ 2) :
    FiniteDimensional ℂ S := by
  let f := (K.orthogonalProjection.comp J).comp S.subtypeL
  have hInjective : Function.Injective f :=
    lowRayleighOrthogonalProjection_injective J K q₀ q₁ hg hgap hperturb S hJ hsmall hS
  exact FiniteDimensional.of_injective f.toLinearMap hInjective

/-- The low Rayleigh subspace has dimension at most the multiplicity of the
reference ground range. -/
theorem lowRayleigh_finrank_le (S : Submodule ℂ D) [FiniteDimensional ℂ K]
    (hJ : Function.Injective J) (hsmall : 2 * δ + ε < g)
    (hS : ∀ u ∈ S, q₁ u ≤ (E₀ + δ + ε) * ‖J u‖ ^ 2) :
    Module.finrank ℂ S ≤ Module.finrank ℂ K := by
  let f := (K.orthogonalProjection.comp J).comp S.subtypeL
  have hInjective : Function.Injective f :=
    lowRayleighOrthogonalProjection_injective J K q₀ q₁ hg hgap hperturb S hJ hsmall hS
  exact LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) hInjective

end Gap

/-- Rayleigh bottom formed by graph-domain vectors of physical norm one. -/
def physicalRayleighBottom (J : D →L[ℂ] H) (q : D → ℝ) : ℝ :=
  sInf (q '' {u | ‖J u‖ = 1})

/-- A uniformly bounded perturbation shifts a reference Rayleigh bottom
by at most its size if a normalized reference trial attains the bottom. -/
theorem physicalRayleighBottom_bounds_of_reference_trial (J : D →L[ℂ] H) (q₀ q₁ : D → ℝ)
    {E₀ δ : ℝ} (hbase : ∀ u, E₀ * ‖J u‖ ^ 2 ≤ q₀ u)
    (hperturb : ∀ u, |q₁ u - q₀ u| ≤ δ * ‖J u‖ ^ 2)
    (u₀ : D) (hm₀ : ‖J u₀‖ = 1) (he₀ : q₀ u₀ = E₀) :
    E₀ - δ ≤ physicalRayleighBottom J q₁ ∧ physicalRayleighBottom J q₁ ≤ E₀ + δ := by
  have hLow (e : ℝ) (he : e ∈ q₁ '' {u | ‖J u‖ = 1}) : E₀ - δ ≤ e := by
    obtain ⟨u, hu, rfl⟩ := he
    have hm : ‖J u‖ = 1 := hu
    have hb := hbase u
    have hp := (abs_le.mp (hperturb u)).1
    rw [hm, one_pow, mul_one] at hb hp
    linarith only [hb, hp]
  have hmem : q₁ u₀ ∈ q₁ '' {u | ‖J u‖ = 1} := ⟨u₀, hm₀, rfl⟩
  have hUpper : q₁ u₀ ≤ E₀ + δ := by
    have hp := (abs_le.mp (hperturb u₀)).2
    rw [hm₀, one_pow, mul_one, he₀] at hp
    linarith only [hp]
  exact ⟨le_csInf ⟨_, hmem⟩ hLow, (csInf_le ⟨_, hLow⟩ hmem).trans hUpper⟩

/-- A normalized perturbed minimizer lies within the reference ground-space
distance bound obtained with zero additional Rayleigh error. -/
theorem perturbedRayleighMinimizer_distance_sq_le (J : D →L[ℂ] H)
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (q₀ q₁ : D → ℝ) {E₀ g δ : ℝ} (hg : 0 < g)
    (hgap : ∀ u, g * ‖J u - K.starProjection (J u)‖ ^ 2 ≤ q₀ u - E₀ * ‖J u‖ ^ 2)
    (hperturb : ∀ u, |q₁ u - q₀ u| ≤ δ * ‖J u‖ ^ 2)
    (u₀ : D) (hm₀ : ‖J u₀‖ = 1) (he₀ : q₀ u₀ = E₀)
    (u : D) (hm : ‖J u‖ = 1) (hmin : q₁ u = physicalRayleighBottom J q₁) :
    ‖J u - K.starProjection (J u)‖ ^ 2 ≤ (2 * δ) / g := by
  have hb (v : D) : E₀ * ‖J v‖ ^ 2 ≤ q₀ v := by
    have hz := (mul_nonneg hg.le (sq_nonneg _)).trans (hgap v)
    exact sub_nonneg.mp hz
  have hUp := (physicalRayleighBottom_bounds_of_reference_trial J q₀ q₁ hb hperturb u₀ hm₀ he₀).2
  have hlow : q₁ u ≤ (E₀ + δ + 0) * ‖J u‖ ^ 2 := by
    rw [hmin, hm, one_pow, mul_one, add_zero]
    exact hUp
  simpa only [hm, one_pow, mul_one, add_zero] using
    lowRayleigh_distance_sq_le J K q₀ q₁ hg hgap hperturb u hlow

end Isomerization
