import Isomerization.ResolventRayleigh

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

variable {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The first two energy moments bound the inverse quadratic form from below.
Here `w` is the physical image under the operator represented by `B`, while `z`
solves the weak equation with source `J u`. -/
theorem dispersionMomentBound (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ) (J : Q →L[ℂ] H)
    (hHerm : ∀ v₁ v₂, conj (B v₁ v₂) = B v₂ v₁)
    (hNonneg : ∀ v, 0 ≤ (B v v).re) (u z : Q) (w : H)
    (hu : ∀ v, B v u = inner ℂ (J v) w)
    (hz : ∀ v, B v z = inner ℂ (J v) (J u)) (hm : 0 < (B u u).re) :
    (B u u).re ^ 3 / ‖w‖ ^ 4 ≤ (inner ℂ (J z) (J u)).re := by
  let m := (B u u).re
  let p := ‖J u‖
  let s := ‖w‖
  let b := (B z z).re
  have hmp : m ≤ p * s := calc
    m = (inner ℂ (J u) w).re := congrArg Complex.re (hu u)
    _ ≤ ‖inner ℂ (J u) w‖ := Complex.re_le_norm _
    _ ≤ p * s := norm_inner_le_norm _ _
  have hs : 0 < s := by
    by_contra! hs
    exact (not_lt_of_ge (hmp.trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hs))) hm
  have hpp : p ^ 4 ≤ m * b := by
    have hSelf : (inner ℂ (J u) (J u)).re = p ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (J u)
    have h := sq_re_sesquilinear_le B hHerm hNonneg u z hm
    rw [hz u, hSelf] at h
    change (p ^ 2) ^ 2 ≤ m * b at h
    rwa [← pow_mul] at h
  have hFourth : m ^ 4 ≤ m * b * s ^ 4 := calc
    m ^ 4 ≤ (p * s) ^ 4 := pow_le_pow_left₀ hm.le hmp 4
    _ = p ^ 4 * s ^ 4 := mul_pow _ _ _
    _ ≤ m * b * s ^ 4 := mul_le_mul_of_nonneg_right hpp (by positivity)
  have hCube : m ^ 3 ≤ b * s ^ 4 := by
    refine le_of_mul_le_mul_left ?_ hm
    calc
      m * m ^ 3 = m ^ 4 := by ring
      _ ≤ m * b * s ^ 4 := hFourth
      _ = m * (b * s ^ 4) := mul_assoc _ _ _
  have hbound := (div_le_iff₀ (pow_pos hs 4)).mpr hCube
  rw [← hz z]
  exact hbound

end Isomerization
