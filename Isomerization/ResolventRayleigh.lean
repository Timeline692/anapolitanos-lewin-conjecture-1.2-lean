import Isomerization.ClosedVariational
import Isomerization.Hamiltonian

open ContinuousLinearMap Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

section Sesquilinear

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (B : V →L⋆[ℂ] V →L[ℂ] ℂ)

private theorem sesquilinear_real_smul_left (t : ℝ) (u v : V) :
    B ((t : ℂ) • u) v = (t : ℂ) * B u v := by
  rw [ContinuousLinearMap.map_smulₛₗ, ContinuousLinearMap.smul_apply]
  change (starRingEnd ℂ) (t : ℂ) * B u v = _
  rw [show (starRingEnd ℂ) (t : ℂ) = (t : ℂ) from Complex.conj_ofReal t]

private theorem sesquilinear_real_smul_right (t : ℝ) (u v : V) :
    B u ((t : ℂ) • v) = (t : ℂ) * B u v := by
  rw [map_smul]
  rfl

private theorem sesquilinear_real_diagonal_smul (t : ℝ) (u : V) :
    (B ((t : ℂ) • u) ((t : ℂ) • u)).re = t ^ 2 * (B u u).re := by
  rw [sesquilinear_real_smul_left, sesquilinear_real_smul_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The real part of a nonnegative Hermitian form satisfies the real
Cauchy--Schwarz inequality whenever the first diagonal is positive. -/
theorem sq_re_sesquilinear_le (hHerm : ∀ x y, conj (B x y) = B y x)
    (hpos : ∀ x, 0 ≤ (B x x).re) (x y : V) (hx : 0 < (B x x).re) :
    (B x y).re ^ 2 ≤ (B x x).re * (B y y).re := by
  let a := (B x x).re
  let b := (B x y).re
  have hsym : (B y x).re = b := (congrArg Complex.re (hHerm x y)).symm
  have h := hpos ((b : ℂ) • x - (a : ℂ) • y)
  simp only [map_sub, ContinuousLinearMap.sub_apply, sesquilinear_real_smul_left,
    sesquilinear_real_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hsym] at h
  have hh : 0 ≤ a * (a * (B y y).re - b ^ 2) := by
    convert h using 1
    dsimp only [a, b]
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hx)

end Sesquilinear

section Rayleigh

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The optimal coercivity constant in the physical norm is the reciprocal
operator norm of the weak solution followed by the physical embedding. -/
theorem rayleigh_sInf_eq_inv_norm_weakResolvent
    (j : V →L[ℂ] H) (U : H →L[ℂ] V) (B : V →L⋆[ℂ] V →L[ℂ] ℂ)
    (hHerm : ∀ u v, conj (B u v) = B v u)
    (hpositive : ∀ u ≠ 0, 0 < (B u u).re)
    (hweak : ∀ f v, B v (U f) = ⟪j v, f⟫_ℂ)
    (hunit : ∃ u, ‖j u‖ = 1) :
    sInf ((fun u => (B u u).re) '' {u | ‖j u‖ = 1}) = ‖j.comp U‖⁻¹ := by
  let q (u : V) := (B u u).re
  let R := j.comp U
  let S := q '' {u | ‖j u‖ = 1}
  change sInf S = ‖R‖⁻¹
  obtain ⟨u₀, hu₀⟩ := hunit
  have hn (u : V) : 0 ≤ q u := by
    by_cases hu : u = 0
    · simp [q, hu]
    · exact (hpositive u hu).le
  have hqU (f : H) : q (U f) ≤ ‖R f‖ * ‖f‖ := by
    change (B (U f) (U f)).re ≤ ‖R f‖ * ‖f‖
    rw [hweak f (U f)]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hprod (u : V) (hu : ‖j u‖ = 1) : 1 ≤ q u * ‖R‖ := by
    have hne : u ≠ 0 := by
      intro he
      simp [he] at hu
    have he : (B u (U (j u))).re = 1 := by
      rw [hweak (j u) u]
      change RCLike.re ⟪j u, j u⟫_ℂ = _
      rw [inner_self_eq_norm_sq, hu, one_pow]
    have hCS := sq_re_sesquilinear_le B hHerm hn u (U (j u)) (hpositive u hne)
    rw [he, one_pow] at hCS
    have hU : q (U (j u)) ≤ ‖R‖ := by
      calc
        _ ≤ ‖R (j u)‖ * ‖j u‖ := hqU (j u)
        _ ≤ (‖R‖ * ‖j u‖) * ‖j u‖ :=
          mul_le_mul_of_nonneg_right (R.le_opNorm (j u)) (norm_nonneg _)
        _ = ‖R‖ := by rw [hu, mul_one, mul_one]
    exact hCS.trans (mul_le_mul_of_nonneg_left hU (hn u))
  have hR : 0 < ‖R‖ := by
    refine lt_of_le_of_ne (norm_nonneg R) ?_
    intro hz
    have h := hprod u₀ hu₀
    rw [← hz, mul_zero] at h
    norm_num at h
  have hS : S.Nonempty := ⟨q u₀, ⟨u₀, hu₀, rfl⟩⟩
  have ho : ∀ z ∈ S, ‖R‖⁻¹ ≤ z := by
    rintro _ ⟨u, hu, rfl⟩
    rw [← one_div, div_le_iff₀ hR]
    exact hprod u hu
  have hlo : ‖R‖⁻¹ ≤ sInf S := le_csInf hS ho
  have hbdd : BddBelow S := ⟨‖R‖⁻¹, ho⟩
  have hd : 0 < sInf S := (inv_pos.mpr hR).trans_le hlo
  have hRayleigh (u : V) : sInf S * ‖j u‖ ^ 2 ≤ q u := by
    by_cases hzero : ‖j u‖ = 0
    · simpa only [hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using hn u
    let a := ‖j u‖
    have ha : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    let v := ((a⁻¹ : ℝ) : ℂ) • u
    have hv : ‖j v‖ = 1 := by
      change ‖j (((a⁻¹ : ℝ) : ℂ) • u)‖ = 1
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr ha.le)]
      exact inv_mul_cancel₀ ha.ne'
    have hvq : q v = q u / a ^ 2 := by
      change (B (((a⁻¹ : ℝ) : ℂ) • u) (((a⁻¹ : ℝ) : ℂ) • u)).re = _
      rw [sesquilinear_real_diagonal_smul, div_eq_mul_inv, inv_pow, mul_comm]
    exact (le_div_iff₀ (pow_pos ha 2)).mp ((csInf_le hbdd ⟨v, hv, rfl⟩).trans_eq hvq)
  have hcontrol : ‖R‖ ≤ (sInf S)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hd.le) (fun f => ?_)
    by_cases hf : ‖R f‖ = 0
    · rw [hf]
      positivity
    have hfpos : 0 < ‖R f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf)
    have h : sInf S * ‖R f‖ ^ 2 ≤ ‖R f‖ * ‖f‖ :=
      (hRayleigh (U f)).trans (hqU f)
    have hcancel : sInf S * ‖R f‖ ≤ ‖f‖ := by
      apply (mul_le_mul_iff_right₀ hfpos).mp
      nlinarith only [h]
    rw [inv_mul_eq_div, le_div_iff₀ hd, mul_comm]
    exact hcancel
  have hhi : sInf S ≤ ‖R‖⁻¹ := by
    rw [← one_div, le_div_iff₀ hR]
    rw [← one_div, le_div_iff₀ hd, mul_comm] at hcontrol
    exact hcontrol
  exact le_antisymm hhi hlo

end Rayleigh

private theorem exists_unit_formEmbedding (n : ℕ) :
    ∃ u : sobolevGraphClosure n, ‖formEmbedding n u‖ = 1 := by
  obtain ⟨ψ, hψ⟩ := testState_nonempty n
  let v : FermionFormCore n := ⟨ψ, hψ.1, hψ.2.1⟩
  refine ⟨formCoreToClosure n v, ?_⟩
  have h : ‖formEmbedding n (formCoreToClosure n v)‖ ^ 2 = 1 :=
    (closedMass_eq_norm_sq_formEmbedding _).symm.trans ((closedMass_core v).trans hψ.2.2)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using congrArg Real.sqrt h

/-- The exact lower edge of the shifted clamped-nuclei form in the physical
norm, expressed by the norm of its bounded inverse. -/
theorem coulombShiftedRayleigh_sInf_eq_inv_norm (m : Molecule) (Y : Configuration m) (n : ℕ) :
    sInf ((fun u => (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re) ''
      {u | ‖formEmbedding n u‖ = 1}) = ‖coulombFormResolvent m Y n‖⁻¹ := by
  apply rayleigh_sInf_eq_inv_norm_weakResolvent (formEmbedding n) (coulombWeakSolution m Y n)
  · exact closedShiftedElectronicPair_hermitian m Y _
  · intro u hu
    have h := ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1
    exact (div_pos (pow_pos (norm_pos_iff.mpr hu) _) (by norm_num)).trans_le h
  · exact coulombWeakSolution_spec m Y n
  · exact exists_unit_formEmbedding n

theorem fragmentGroundEnergy_eq_inv_norm_add_shift (m : Molecule) (Y : Configuration m) (n : ℕ) :
    fragmentGroundEnergy m Y n = ‖coulombFormResolvent m Y n‖⁻¹ + nuclearEnergyShift m Y n := by
  let q (u : sobolevGraphClosure n) :=
    (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re
  let D : Set (sobolevGraphClosure n) := {u | ‖formEmbedding n u‖ = 1}
  let S := q '' D
  let a := nuclearEnergyShift m Y n
  have hD : D.Nonempty := exists_unit_formEmbedding n
  have hS : S.Nonempty := hD.image q
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact (by positivity : 0 ≤ ‖u‖ ^ 2 / 2).trans
      ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1
  have hImage :
      (OrderIso.addRight a) '' S = closedFragmentTrialEnergy m Y n (coulombFormShift m n) '' D := by
    rw [Set.image_image]
    congr 1
    funext u
    change q u + a = closedFragmentTrialEnergy m Y n (coulombFormShift m n) u
    unfold q a nuclearEnergyShift closedFragmentTrialEnergy
    ring
  have hTranslate := (OrderIso.addRight a).map_csInf' hS hb
  rw [hImage] at hTranslate
  change sInf S + a = _ at hTranslate
  rw [closedFragmentTrialEnergy_sInf_physical] at hTranslate
  rw [← hTranslate]
  exact congrArg (· + a) (coulombShiftedRayleigh_sInf_eq_inv_norm m Y n)

theorem groundEnergy_eq_inv_norm_add_shift (m : Molecule) (Y : Configuration m) :
    groundEnergy m Y =
      ‖coulombFormResolvent m Y m.electrons‖⁻¹ + nuclearEnergyShift m Y m.electrons :=
  (fragmentGroundEnergy_neutral m Y).symm.trans
    (fragmentGroundEnergy_eq_inv_norm_add_shift m Y m.electrons)

end Isomerization
