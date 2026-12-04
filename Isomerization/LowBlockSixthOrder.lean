/-
Milestone 1-C, polynomial part: the low block at sixth/seventh order.

This module collects the pieces of the normalization step of the low block that
do not depend on the still missing normalized Schur bookkeeping:

* `scaledCutoff_expTail_div_le_inv_sixth` (T1): the seventh-order upgrade of the
  fourth-order template `scaledCutoff_kineticResidual_le_inv_fourth`, for tails
  that already carry one factor `R⁻¹`.
* `exp_neg_le_inv_seventh` and
  `exists_fullProductAmbientGroundSpan_scaledCutoff_error_inv_seventh` (T2): the
  exponential ambient cutoff error of
  `exists_fullProductAmbientGroundSpan_scaledCutoff_error` measured as `O(r⁻⁷)`.
* `abs_norm_sq_sub_norm_sq_le` (T3): the norm-squared gap produced by a relative
  norm error.
* `exists_fullProductAmbientGroundSpan_scaledCutoff_gram_error_inv_seventh`: the
  Gram/`g` gap `|‖Tz‖² - ‖z‖²|` for the physical cutoff on the product ground
  span, i.e. exactly the `|1 - g| ≤ 2η` input of the normalization step.
-/
import Isomerization.SixthOrderAux
import Isomerization.FullProductGroundCutoffTail

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-! ### T1: exponential tails with a `R⁻¹` prefactor are `O(r⁻⁷)` -/

/-- **T1.** The seventh-order lift of `scaledCutoff_kineticResidual_le_inv_fourth`:
a tail of the shape `M / R * exp (-a * R)`, whose exponential part is measured by
`exp_neg_le_inv_sixth`, is `O(r⁻⁷)` once the cutoff radius grows at least
proportionally to the physical distance.

The constant is `720 * M / (a ^ 6 * τ ^ 7)`: the sixth-order exponential bound
contributes `a ^ 6`, the extra `R⁻¹` contributes one further `R` and hence one
further `τ` after `R ≥ τ * r`. -/
theorem scaledCutoff_expTail_div_le_inv_sixth
    {a M r R τ : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hr : 0 < r) (hτ : 0 < τ) (hscale : τ * r ≤ R) :
    M / R * Real.exp (-a * R) ≤ (720 * M / (a ^ 6 * τ ^ 7)) * r⁻¹ ^ 7 := by
  have hR : 0 < R := (mul_pos hτ hr).trans_le hscale
  have hτr : 0 < τ * r := mul_pos hτ hr
  have hPow : (τ * r) ^ 7 ≤ R ^ 7 := pow_le_pow_left₀ hτr.le hscale 7
  have ha6 : (0 : ℝ) < a ^ 6 := pow_pos ha 6
  have hExp : Real.exp (-a * R) ≤ 720 / (a * R) ^ 6 := by
    rw [neg_mul]; exact exp_neg_le_inv_sixth ha hR
  calc M / R * Real.exp (-a * R)
      ≤ M / R * (720 / (a * R) ^ 6) :=
        mul_le_mul_of_nonneg_left hExp (div_nonneg hM hR.le)
    _ = 720 * M / (a ^ 6 * R ^ 7) := by field_simp
    _ ≤ 720 * M / (a ^ 6 * (τ * r) ^ 7) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hPow ha6.le)
    _ = (720 * M / (a ^ 6 * τ ^ 7)) * r⁻¹ ^ 7 := by
      rw [mul_pow, inv_pow]
      field_simp

/-! ### T2: the ambient product ground span cutoff error is `O(r⁻⁷)` -/

/-- Exponential decay beats the seventh inverse power; the `k = 7` instance of
`Real.pow_div_factorial_le_exp`, in the same shape as
`exp_neg_le_inv_sixth`. -/
theorem exp_neg_le_inv_seventh {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    Real.exp (-(a * R)) ≤ 5040 / (a * R) ^ 7 := by
  have haR : 0 < a * R := mul_pos ha hR
  have h := Real.pow_div_factorial_le_exp (a * R) haR.le 7
  rw [show (Nat.factorial 7 : ℝ) = 5040 by norm_num [Nat.factorial]] at h
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
  calc (5040 / (a * R) ^ 7)⁻¹ = (a * R) ^ 7 / 5040 := by field_simp
    _ ≤ Real.exp (a * R) := h

set_option maxHeartbeats 400000 in
/-- **T2.** The exponential norm error of
`exists_fullProductAmbientGroundSpan_scaledCutoff_error` for the ambient product
ground span, measured on the physical scale: `O(r⁻⁷)` with the explicit constant
`K = 5040 * M / (a ^ 7 * τ ^ 7)`, where `a` and `M` are the constants produced by
`exists_fullProductAmbientGroundSpan_scaledCutoff_error`.

The relative cutoff scale `τ` (`R ≥ τ * r`) is a fixed geometric constant, as in
`OccupationSchurScales` (`R = 4r/5`); the bound is uniform in both fragment
translations and in the cutoff radius. It cannot be uniform in `τ` as well: with
`R = τ * r` and `τ → 0` the exponential factor tends to `1`, so for a nonzero
ground vector the left side stays of size `M * ‖p‖` while `K * r⁻¹ ^ 7` tends to
`0` as `r → ∞`; no constant `K` independent of `τ` can bound it. This is why `τ`
is an explicit parameter here rather than a universally quantified variable
inside the conclusion. -/
theorem exists_fullProductAmbientGroundSpan_scaledCutoff_error_inv_seventh
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c₁ c₂ : Spatial) {r R : ℝ}, 0 < r → τ * r ≤ R →
      ∀ (hb₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
        (hb₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card))
        (p : fullProductAmbientGroundSpan m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S hb₁ hb₂),
        ‖ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R p.val - p.val‖ ≤
          K * r⁻¹ ^ 7 * ‖p‖ := by
  obtain ⟨a, M, ha, hM, hTail⟩ :=
    exists_fullProductAmbientGroundSpan_scaledCutoff_error m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  let K := 5040 * M / (a ^ 7 * τ ^ 7)
  refine ⟨K, by positivity, ?_⟩
  intro c₁ c₂ r R hr hscale hb₁ hb₂ p
  have hR : 0 < R := (mul_pos hτ hr).trans_le hscale
  have hτr : 0 < τ * r := mul_pos hτ hr
  have hPow : (τ * r) ^ 7 ≤ R ^ 7 := pow_le_pow_left₀ hτr.le hscale 7
  have ha7 : (0 : ℝ) < a ^ 7 := pow_pos ha 7
  have hExp : Real.exp (-a * R) ≤ 5040 / (a * R) ^ 7 := by
    rw [neg_mul]; exact exp_neg_le_inv_seventh ha hR
  calc ‖ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R p.val - p.val‖
      ≤ (M * Real.exp (-a * R)) * ‖p‖ := hTail c₁ c₂ hR hb₁ hb₂ p
    _ ≤ (M * (5040 / (a * R) ^ 7)) * ‖p‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hM) (norm_nonneg _)
    _ = (5040 * M / (a ^ 7 * R ^ 7)) * ‖p‖ := by field_simp
    _ ≤ (5040 * M / (a ^ 7 * (τ * r) ^ 7)) * ‖p‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hPow ha7.le)
    _ = K * r⁻¹ ^ 7 * ‖p‖ := by
      rw [mul_pow, inv_pow]
      simp only [K]
      field_simp

/-- The `τ`-uniform form of T2 in the regime where it can hold: if the cutoff
radius is at least the physical distance (`1 ≤ τ`), the constant can be taken
independent of `τ`, namely `K = 5040 * M / a ^ 7` for the `M`, `a` produced by
`exists_fullProductAmbientGroundSpan_scaledCutoff_error`.  Obtained from T2 at
`τ = 1`, since `R ≥ τ * r ≥ r`. -/
theorem exists_fullProductAmbientGroundSpan_scaledCutoff_error_inv_seventh_of_one_le
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c₁ c₂ : Spatial) {r R τ : ℝ}, 0 < r → 1 ≤ τ → τ * r ≤ R →
      ∀ (hb₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
        (hb₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card))
        (p : fullProductAmbientGroundSpan m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S hb₁ hb₂),
        ‖ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R p.val - p.val‖ ≤
          K * r⁻¹ ^ 7 * ‖p‖ := by
  obtain ⟨K, hK, hTail⟩ :=
    exists_fullProductAmbientGroundSpan_scaledCutoff_error_inv_seventh
      m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂ 1 one_pos
  refine ⟨K, hK, ?_⟩
  intro c₁ c₂ r R τ hr hτ hscale hb₁ hb₂ p
  have hrR : 1 * r ≤ R := by
    have h1 : r ≤ τ * r := le_mul_of_one_le_left hr.le hτ
    linarith
  exact hTail c₁ c₂ hr hrR hb₁ hb₂ p

/-! ### T3: a relative norm error controls the norm-squared gap -/

/-- **T3.** If `x` is within relative distance `δ` of `y`, the squared norms
differ by at most `(2 * δ + δ ^ 2) * ‖y‖ ^ 2`. No sign assumption on `δ` is
needed: `y = 0` is trivial and `y ≠ 0` forces `δ ≥ 0`. -/
theorem abs_norm_sq_sub_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    (x y : H) {δ : ℝ} (h : ‖x - y‖ ≤ δ * ‖y‖) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (2 * δ + δ ^ 2) * ‖y‖ ^ 2 := by
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := by
      have h0 : ‖x‖ ≤ 0 := by simpa using h
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg x))
    subst hx
    simp
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hδ : 0 ≤ δ :=
      (div_nonneg (norm_nonneg _) hypos.le).trans ((div_le_iff₀ hypos).mpr h)
    have hd : |‖x‖ - ‖y‖| ≤ δ * ‖y‖ := (abs_norm_sub_norm_le x y).trans h
    have h1 : ‖x‖ ≤ ‖y‖ + δ * ‖y‖ := by
      have hle : ‖x‖ - ‖y‖ ≤ δ * ‖y‖ := (abs_le.mp hd).2
      linarith
    have hsum : ‖x‖ + ‖y‖ ≤ (2 + δ) * ‖y‖ := by linarith
    have hfac : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ + ‖y‖)]
    calc |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖)
        ≤ (δ * ‖y‖) * ((2 + δ) * ‖y‖) :=
          mul_le_mul hd hsum (by positivity) (mul_nonneg hδ hypos.le)
      _ = (2 * δ + δ ^ 2) * ‖y‖ ^ 2 := by ring

/-! ### The Gram gap `|‖T p‖² - ‖p‖²|` on the product ground span -/

set_option maxHeartbeats 400000 in
/-- T2 composed with T3: on the ambient product ground span the physical cutoff
changes the squared norm by at most `(2 * η + η ^ 2) * ‖p‖ ^ 2` with
`η = K * r⁻¹ ^ 7`. This is the `|1 - g| ≤ 2 * η` hypothesis of the normalization
step, with `g = ‖T p‖ ^ 2`, at seventh order (hence, for `1 ≤ r`, also at the
sixth order `η = O(r⁻⁶)` used in `LEAN_HANDOFF.md` §C). -/
theorem exists_fullProductAmbientGroundSpan_scaledCutoff_gram_error_inv_seventh
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c₁ c₂ : Spatial) {r R : ℝ}, 0 < r → τ * r ≤ R →
      ∀ (hb₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
        (hb₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card))
        (p : fullProductAmbientGroundSpan m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S hb₁ hb₂),
        |‖ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R p.val‖ ^ 2 -
            ‖p.val‖ ^ 2| ≤
          (2 * (K * r⁻¹ ^ 7) + (K * r⁻¹ ^ 7) ^ 2) * ‖p.val‖ ^ 2 := by
  obtain ⟨K, hK, hTail⟩ :=
    exists_fullProductAmbientGroundSpan_scaledCutoff_error_inv_seventh
      m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂ τ hτ
  exact ⟨K, hK, fun c₁ c₂ r R hr hscale hb₁ hb₂ p =>
    abs_norm_sq_sub_norm_sq_le _ _ (hTail c₁ c₂ hr hscale hb₁ hb₂ p)⟩

/-! ### T4: the normalization gap (statement only, deliberately not proved here)

The last bookkeeping step of the low block is to turn the Gram gap above and the
already proved true-energy perturbation `|E - E₀| = O(r⁻¹)` into an `O(r⁻⁷)`
low-block error.  The minimal missing statement is the following scalar
inequality.  It is recorded here as a comment, not as a theorem: this module does
not prove it.

For a unit coefficient vector `z`, let `T` be the linear cutoff truncation, let
`g = ‖T z‖ ^ 2` be the truncated mass (Gram) of `z`, let `N` be the true Schur
diagonal pulled back to coefficient space, `M` the model diagonal at the
reference threshold `E₀`, and `E` the true ground energy.  Assume

  (i)   `N = M + (E₀ - E) * g`
        (the exact decomposition: the only place where the energy shift enters
        the low block is as `(E₀ - E)` times the truncated mass form),
  (ii)  `|g - 1| ≤ 2 * η + η ^ 2`  (the conclusion of T3 above),
  (iii) `|E - E₀| ≤ A * r⁻¹`     (already proved elsewhere, `O(r⁻¹)`),
  (iv)  `η ≤ K * r⁻¹ ^ 6`        (sixth order suffices; T2 gives `r⁻¹ ^ 7`),
  (v)   `1 ≤ r`.

Then `|N - (M + (E₀ - E))| ≤ A * (2 * K + K ^ 2) * r⁻¹ ^ 7`.

Indeed `N - (M + (E₀ - E)) = (E₀ - E) * (g - 1)`, so
`|N - (M + (E₀ - E))| ≤ |E - E₀| * |g - 1|
 ≤ (A * r⁻¹) * (2 * K * r⁻¹ ^ 6 + K ^ 2 * r⁻¹ ^ 12)
 ≤ A * (2 * K + K ^ 2) * r⁻¹ ^ 7` using `1 ≤ r`.

What is, and is not, needed.  (i) does not follow from "the true Schur diagonal
is quadratic in the scale at fixed energy": it is the definition of the Schur
complement shifted from `E` to `E₀`, together with the identification of the
shift with the truncated mass form `g = ‖T z‖ ^ 2`.  The homogeneity statement is
needed only by the alternative route that divides by `g` (there one also needs
`g ∈ [1/4, 1]` and `M = O(r⁻³)`); the product route above does not use it.  What
the product route additionally needs, and what is not proved here either, is
that every physical unit vector of the truncated low space is the normalized
image of some unit coefficient vector, i.e. that `T` maps the unit sphere of the
coefficient space onto the unit sphere of the truncated low space. -/

end Isomerization

