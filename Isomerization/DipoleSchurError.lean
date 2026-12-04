import Isomerization.PhysicalMassResolvent

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem norm_inner_clm_le (G : H →L[ℂ] H) (x y : H) :
    ‖inner ℂ x (G y)‖ ≤ ‖x‖ * ‖G‖ * ‖y‖ := by
  rw [mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (G.le_opNorm y) (norm_nonneg x))

/-- Combine the complementary inverse error, the two dipole source errors,
and the change from the supported inverse to the full-space matrix element. -/
theorem norm_schurPairing_sub_dipole_le_inv_seventh
    (G G0 : H →L[ℂ] H) (x y s t : H) (z : ℂ)
    {r I M X Y S A B C : ℝ} (hr : 0 < r)
    (hI : ‖G - G0‖ ≤ I * r⁻¹) (hM : ‖G0‖ ≤ M)
    (hX : ‖x‖ ≤ X * r⁻¹ ^ 3) (hY : ‖y‖ ≤ Y * r⁻¹ ^ 3) (hS : ‖s‖ ≤ S)
    (hA : ‖x - ((r⁻¹ ^ 3 : ℝ) : ℂ) • s‖ ≤ A * r⁻¹ ^ 4)
    (hB : ‖y - ((r⁻¹ ^ 3 : ℝ) : ℂ) • t‖ ≤ B * r⁻¹ ^ 4)
    (hC : ‖inner ℂ s (G0 t) - z‖ ≤ C * r⁻¹) :
    ‖inner ℂ x (G y) - (r⁻¹ ^ 6 : ℝ) • z‖ ≤ (X * I * Y + A * M * Y + S * M * B + C) * r⁻¹ ^ 7 := by
  let q := r⁻¹
  let k : ℂ := (q ^ 3 : ℝ)
  let x0 := k • s
  let y0 := k • t
  have hq : 0 ≤ q := inv_nonneg.mpr hr.le
  have hx0 : ‖x0‖ ≤ q ^ 3 * S := by
    change ‖k • s‖ ≤ _
    rw [norm_smul, show ‖k‖ = q ^ 3 by
      simp only [k, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq 3)]]
    exact mul_le_mul_of_nonneg_left hS (pow_nonneg hq 3)
  have hScale : inner ℂ x0 (G0 y0) = (q ^ 6 : ℝ) • inner ℂ s (G0 t) := by
    change inner ℂ ((↑(q ^ 3) : ℂ) • s) (G0 ((↑(q ^ 3) : ℂ) • t)) = _
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.real_smul]
    push_cast
    ring
  have h1 : ‖inner ℂ x ((G - G0) y)‖ ≤ (X * q ^ 3) * (I * q) * (Y * q ^ 3) :=
    (norm_inner_clm_le _ _ _).trans
      (mul_le_mul (mul_le_mul hX hI (norm_nonneg _) ((norm_nonneg _).trans hX)) hY
        (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hX) ((norm_nonneg _).trans hI)))
  have h2 : ‖inner ℂ (x - x0) (G0 y)‖ ≤ (A * q ^ 4) * M * (Y * q ^ 3) :=
    (norm_inner_clm_le _ _ _).trans
      (mul_le_mul (mul_le_mul hA hM (norm_nonneg _) ((norm_nonneg _).trans hA)) hY
        (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hA) ((norm_nonneg _).trans hM)))
  have h3 : ‖inner ℂ x0 (G0 (y - y0))‖ ≤ (q ^ 3 * S) * M * (B * q ^ 4) :=
    (norm_inner_clm_le _ _ _).trans
      (mul_le_mul (mul_le_mul hx0 hM (norm_nonneg _) ((norm_nonneg _).trans hx0)) hB
        (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hx0) ((norm_nonneg _).trans hM)))
  have h4 : ‖(q ^ 6 : ℝ) • (inner ℂ s (G0 t) - z)‖ ≤ q ^ 6 * (C * q) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq 6)]
    exact mul_le_mul_of_nonneg_left hC (pow_nonneg hq 6)
  have hSplit : inner ℂ x (G y) - (q ^ 6 : ℝ) • z =
      (inner ℂ x ((G - G0) y) + inner ℂ (x - x0) (G0 y)) +
        (inner ℂ x0 (G0 (y - y0)) + (q ^ 6 : ℝ) • (inner ℂ s (G0 t) - z)) := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, inner_sub_left, map_sub,
      inner_sub_right, smul_sub, ← hScale]
    abel
  change ‖inner ℂ x (G y) - (q ^ 6 : ℝ) • z‖ ≤ _
  rw [hSplit]
  calc
    _ ≤ ((X * q ^ 3) * (I * q) * (Y * q ^ 3) + (A * q ^ 4) * M * (Y * q ^ 3)) +
        ((q ^ 3 * S) * M * (B * q ^ 4) + q ^ 6 * (C * q)) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
        ((norm_add_le _ _).trans (add_le_add h3 h4)))
    _ = _ := by change _ = (X * I * Y + A * M * Y + S * M * B + C) * q ^ 7; ring

/-- Convert absolute localized-source bounds to a uniform inverse-radius
bound on the unscaled dipole pairing, including combinations with zero source. -/
theorem norm_localizedDipolePairing_le_inv_radius {r g γ gR ε η σ τ d C P A S T u v : ℝ}
    {z : ℂ} (_hr : 0 < r) (hg : 0 < g) (hγ : 0 < γ) (hgR : γ ≤ gR)
    (hε₀ : 0 ≤ ε) (hη₀ : 0 ≤ η) (hσ₀ : 0 ≤ σ) (hτ₀ : 0 ≤ τ)
    (hd₀ : 0 ≤ d)
    (hε : ε ≤ C / r) (hη : η ≤ P / r) (hσ : σ ≤ S * u) (hτ : τ ≤ T * v)
    (hd : d ≤ (A / r) * u)
    (hPair : ‖z‖ ≤ ((ε / gR) * σ + (3 * d + η * σ) * g⁻¹) * τ) :
    ‖z‖ ≤ (((C / γ) * S + (3 * A + P * S) * g⁻¹) * T / r) * u * v := by
  have hCg : ε / gR ≤ (C / r) / γ := calc
    _ ≤ ε / γ := div_le_div_of_nonneg_left hε₀ hγ hgR
    _ ≤ _ := div_le_div_of_nonneg_right hε hγ.le
  have hPg := mul_le_mul hη hσ hσ₀ (hη₀.trans hη)
  have hD := add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 3)) hPg
  have hV : (ε / gR) * σ + (3 * d + η * σ) * g⁻¹ ≤
      ((C / r) / γ) * (S * u) + (3 * ((A / r) * u) + (P / r) * (S * u)) * g⁻¹ :=
    add_le_add (mul_le_mul hCg hσ hσ₀ ((div_nonneg hε₀ (hγ.le.trans hgR)).trans hCg))
      (mul_le_mul_of_nonneg_right hD (inv_nonneg.mpr hg.le))
  have hNonneg : 0 ≤ (ε / gR) * σ + (3 * d + η * σ) * g⁻¹ := by
    have hgr : 0 ≤ gR := hγ.le.trans hgR
    positivity
  refine hPair.trans ((mul_le_mul hV hτ hτ₀ (hNonneg.trans hV)).trans ?_)
  simp only [div_eq_mul_inv]
  ring_nf
  exact le_rfl

end Isomerization
