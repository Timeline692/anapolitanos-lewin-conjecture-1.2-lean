import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Order.Compact

/-!
# Algebra of the spectral reduction

These lemmas separate completion of the square and the Rayleigh comparison
from the analytic construction of the Coulomb forms on disjoint balls. The
complementary inverse and the form inequalities are explicit hypotheses.
-/

noncomputable section

namespace Isomerization.Spectral

open scoped BigOperators

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

/-- The shifted form in a decomposition into a low cluster and its complement.
The cross term is the real part of the complex form in applications. -/
def blockForm
    (a : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (b : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : U) (v : V) : ℝ :=
  a u u + 2 * b u v + d v v

/-- The lift represents the inverse complementary block applied to the cross term. -/
def reducedForm
    (a : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (d : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (lift : U →ₗ[ℝ] V) (u : U) : ℝ :=
  a u u - d (lift u) (lift u)

theorem blockForm_eq_reducedForm_add
    (a : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (b : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (lift : U →ₗ[ℝ] V)
    (hsymm : ∀ v w, d v w = d w v)
    (hlift : ∀ u v, d (lift u) v = b u v)
    (u : U) (v : V) :
    blockForm a b d u v =
      reducedForm a d lift u + d (v + lift u) (v + lift u) := by
  simp only [blockForm, reducedForm, map_add, LinearMap.add_apply]
  rw [hsymm v (lift u), hlift u v]
  ring

theorem block_nonneg_iff
    (a : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (b : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (lift : U →ₗ[ℝ] V)
    (hsymm : ∀ v w, d v w = d w v)
    (hlift : ∀ u v, d (lift u) v = b u v)
    (hd : ∀ v, 0 ≤ d v v) :
    (∀ u v, 0 ≤ blockForm a b d u v) ↔ ∀ u, 0 ≤ reducedForm a d lift u := by
  constructor
  · intro h u
    have ht := h u (-(lift u))
    rw [blockForm_eq_reducedForm_add a b d lift hsymm hlift] at ht
    simpa using ht
  · intro h u v
    rw [blockForm_eq_reducedForm_add a b d lift hsymm hlift]
    exact add_nonneg (h u) (hd (v + lift u))

theorem reducedForm_attains_zero
    (a : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (b : U →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (lift : U →ₗ[ℝ] V)
    (hsymm : ∀ v w, d v w = d w v) (hlift : ∀ u v, d (lift u) v = b u v)
    (hd : ∀ v, 0 ≤ d v v) (hdStrict : ∀ v, v ≠ 0 → 0 < d v v)
    (hFull : ∀ u v, 0 ≤ blockForm a b d u v)
    {u : U} {v : V} (hNonzero : (u, v) ≠ (0 : U × V))
    (hZero : blockForm a b d u v = 0) :
    u ≠ 0 ∧ reducedForm a d lift u = 0 := by
  have hReduced := (block_nonneg_iff a b d lift hsymm hlift hd).mp hFull u
  have hPos := hd (v + lift u)
  rw [blockForm_eq_reducedForm_add a b d lift hsymm hlift] at hZero
  have hComplement : d (v + lift u) (v + lift u) = 0 := by linarith
  constructor
  · intro hu
    have hv : v = 0 := by
      by_contra hn
      have hp := hdStrict v hn
      simp [hu] at hComplement
      linarith
    exact hNonzero (by simp [hu, hv])
  · linarith

/-- Comparing two attained variational minima requires only a uniform error
on the common trial set. -/
theorem abs_sub_minima_le
    {X : Type*} {p q : X → ℝ} {s t : X} {ε : ℝ}
    (hp : ∀ x, p s ≤ p x) (hq : ∀ x, q t ≤ q x)
    (herr : ∀ x, |p x - q x| ≤ ε) :
    |p s - q t| ≤ ε := by
  have hs := abs_le.mp (herr s)
  have ht := abs_le.mp (herr t)
  rw [abs_le]
  constructor
  · linarith [hq s, hs.1]
  · linarith [hp t, ht.2]

/-- A symmetric error becomes a one-sided variational bound after shifting
all the trial quotients by the radius of the error, as in (4.1). -/
theorem shifted_minimum_bounds
    {X : Type*} {p : X → ℝ} {s : X} {e ε : ℝ}
    (hp : ∀ x, p s ≤ p x) (herr : |e - p s| ≤ ε) :
    (∀ x, e ≤ p x + ε) ∧ p s + ε ≤ e + 2 * ε := by
  have hb := abs_le.mp herr
  exact ⟨fun x => by linarith [hp x, hb.2], by linarith [hb.1]⟩

/-- After the occupation-sector decomposition, a truncated state lying
strictly below the threshold has a sector of positive weight below it. -/
theorem exists_sector_lt_of_weighted_average_lt
    {I : Type*} [Fintype I] (weight energy : I → ℝ) (threshold : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hn : ∑ i, weight i = 1)
    (h : ∑ i, weight i * energy i < threshold) :
    ∃ i, 0 < weight i ∧ energy i < threshold := by
  classical
  by_contra hNo
  have hSum : (∑ i, weight i * threshold) ≤ ∑ i, weight i * energy i := by
    apply Finset.sum_le_sum
    intro i _
    rcases eq_or_lt_of_le (hw i) with hi | hi
    · simp [← hi]
    · have hLower : threshold ≤ energy i := le_of_not_gt fun hlt => hNo ⟨i, hi, hlt⟩
      exact mul_le_mul_of_nonneg_left hLower (hw i)
  rw [← Finset.sum_mul, hn, one_mul] at hSum
  exact (not_le_of_gt h) hSum

/-- Equation (2.1) at the level of the Rayleigh forms. The exact shifted
block form is nonnegative with a nonzero zero vector. The form discrepancy
on the normalized low cluster is bounded by the given scalar error. -/
theorem spectralBottom_close_of_schur
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : W →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (d : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (lift : W →ₗ[ℝ] V)
    (hsymm : ∀ v w, d v w = d w v) (hlift : ∀ u v, d (lift u) v = b u v)
    (hd : ∀ v, 0 ≤ d v v) (hdStrict : ∀ v, v ≠ 0 → 0 < d v v)
    (hFull : ∀ u v, 0 ≤ blockForm a b d u v)
    {u : W} {v : V} (hNonzero : (u, v) ≠ (0 : W × V))
    (hZero : blockForm a b d u v = 0)
    (effective : W → ℝ) (s : W) (hs : ‖s‖ = 1)
    (hMin : ∀ x, ‖x‖ = 1 → effective s ≤ effective x)
    {D e ε : ℝ}
    (hError : ∀ x, ‖x‖ = 1 →
      |reducedForm a d lift x - (D - e + effective x)| ≤ ε) :
    |e - D - effective s| ≤ ε := by
  obtain ⟨hu, hz⟩ := reducedForm_attains_zero a b d lift hsymm hlift hd hdStrict
    hFull hNonzero hZero
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let t := ‖u‖⁻¹ • u
  have ht : ‖t‖ = 1 := by
    change ‖‖u‖⁻¹ • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hom (c : ℝ) :
      reducedForm a d lift (c • u) = c ^ 2 * reducedForm a d lift u := by
    simp only [reducedForm, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have htZero : reducedForm a d lift t = 0 := by
    change reducedForm a d lift (‖u‖⁻¹ • u) = 0
    rw [hom, hz, mul_zero]
  have h1 := abs_le.mp (hError t ht)
  have h2 := abs_le.mp (hError s hs)
  have h3 := (block_nonneg_iff a b d lift hsymm hlift hd).mp hFull s
  have h4 := hMin t ht
  rw [htZero] at h1
  rw [abs_le]
  constructor <;> linarith [h1.1, h2.2]

/-- The scale of the Schur pairing error from two dipole factors and one
complementary-resolvent error. The three analytic bounds enter separately. -/
theorem dipole_resolvent_error
    {r a b c A B C : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : |a| ≤ A * (r⁻¹)^3) (hb : |b| ≤ B * r⁻¹)
    (hc : |c| ≤ C * (r⁻¹)^3) :
    |a * b * c| ≤ A * B * C * (r⁻¹)^7 := by
  have hAB := mul_le_mul ha hb (abs_nonneg b) (mul_nonneg hA (pow_nonneg (inv_nonneg.mpr hr.le) _))
  have hABC := mul_le_mul hAB hc (abs_nonneg c)
    (mul_nonneg (mul_nonneg hA (pow_nonneg (inv_nonneg.mpr hr.le) _))
      (mul_nonneg hB (inv_nonneg.mpr hr.le)))
  rw [abs_mul, abs_mul]
  calc
    |a| * |b| * |c| ≤ (A * (r⁻¹)^3) * (B * r⁻¹) * (C * (r⁻¹)^3) := hABC
    _ = A * B * C * (r⁻¹)^7 := by ring

/-- The inverse of the dipole tensor I - 3P, where P projects onto the line
of centres, acts by I - (3/2)P. -/
theorem dipole_inverse_left (ℓ : V →ₗ[ℝ] ℝ) (e : V) (he : ℓ e = 1) (v : V) :
    (v - (3 * ℓ v) • e) - ((3 / 2 : ℝ) * ℓ (v - (3 * ℓ v) • e)) • e = v := by
  rw [map_sub, map_smul, smul_eq_mul, he, mul_one, sub_sub]
  rw [← add_smul]
  have h : 3 * ℓ v + (3 / 2 : ℝ) * (ℓ v - 3 * ℓ v) = 0 := by ring
  rw [h, zero_smul, sub_zero]

/-- The compactness step in the uniform dispersion bound. The application
uses the product of the low-cluster unit sphere and the rotation variables. -/
theorem positive_lower_bound_on_compact
    {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (hkn : K.Nonempty) {b : X → ℝ} (hc : ContinuousOn b K)
    (hPos : ∀ x ∈ K, 0 < b x) : ∃ c > 0, ∀ x ∈ K, c ≤ b x := by
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn hkn hc
  exact ⟨b x, hPos x hx, isMinOn_iff.mp hmin⟩

/-- An L² gap and a kinetic lower bound imply coercivity in the form norm.
This is the inequality needed before using Lax–Milgram for the complementary
block. Both spectral and kinetic bounds are hypotheses on the same domain. -/
theorem coercive_of_gap_kinetic {X : Type*}
    (mass kinetic form : X → ℝ) {g κ C : ℝ}
    (hg : 0 < g) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hmass : ∀ x, 0 ≤ mass x) (hkinetic : ∀ x, 0 ≤ kinetic x)
    (hgap : ∀ x, g * mass x ≤ form x)
    (hform : ∀ x, κ * kinetic x - C * mass x ≤ form x) :
    ∃ ε > 0, ∀ x, ε * (mass x + kinetic x) ≤ form x := by
  have hSum : 0 < C + g := add_pos_of_nonneg_of_pos hC hg
  let c := min g (κ * g / (C + g))
  have hcp : 0 < c := lt_min hg (div_pos (mul_pos hκ hg) hSum)
  refine ⟨c / 2, div_pos hcp (by norm_num), ?_⟩
  intro x
  have hcg : c ≤ g := min_le_left _ _
  have hcκ : c ≤ κ * g / (C + g) := min_le_right _ _
  have hq : κ * kinetic x ≤ form x + C * mass x := by linarith [hform x]
  have hgq := mul_le_mul_of_nonneg_left hq hg.le
  have hCg := mul_le_mul_of_nonneg_left (hgap x) hC
  have hkq : (κ * g / (C + g)) * kinetic x ≤ form x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hSum]
    nlinarith [hgq, hCg]
  have hm := (mul_le_mul_of_nonneg_right hcg (hmass x)).trans (hgap x)
  have hk := (mul_le_mul_of_nonneg_right hcκ (hkinetic x)).trans hkq
  nlinarith [hm, hk]

end Isomerization.Spectral
