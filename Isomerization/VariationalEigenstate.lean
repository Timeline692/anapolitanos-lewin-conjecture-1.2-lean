import Isomerization.ClosedVariational
import Isomerization.Hamiltonian

open InnerProductSpace Set
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

section HermitianForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (B : V →L⋆[ℂ] V →L[ℂ] ℂ)

private theorem form_real_smul_left (t : ℝ) (u v : V) :
    B ((t : ℂ) • u) v = (t : ℂ) * B u v := by
  rw [ContinuousLinearMap.map_smulₛₗ, ContinuousLinearMap.smul_apply]
  change conj (t : ℂ) * B u v = _
  rw [Complex.conj_ofReal]

private theorem form_real_smul_right (t : ℝ) (u v : V) :
    B u ((t : ℂ) • v) = (t : ℂ) * B u v := by
  rw [map_smul]
  rfl

private theorem form_real_diagonal_smul (t : ℝ) (u : V) :
    (B ((t : ℂ) • u) ((t : ℂ) • u)).re = t ^ 2 * (B u u).re := by
  rw [form_real_smul_left, form_real_smul_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem re_form_pair_eq_zero_of_diag_zero (hHerm : ∀ x y, conj (B x y) = B y x)
    (S : Submodule ℂ V) (hpos : ∀ x ∈ S, 0 ≤ (B x x).re) (u v : V)
    (huS : u ∈ S) (hvS : v ∈ S) (hu : (B u u).re = 0) :
    (B v u).re = 0 := by
  let a := (B v v).re
  let b := (B v u).re
  let t := -b / (a + 1)
  have ha : 0 ≤ a := hpos v hvS
  have ht : t * (a + 1) = -b := div_mul_cancel₀ _ (by linarith only [ha])
  have hsym : (B u v).re = b := (congrArg Complex.re (hHerm v u)).symm
  have hnonneg := hpos (u + (t : ℂ) • v) (S.add_mem huS (S.smul_mem _ hvS))
  have hpoly : 0 ≤ 2 * t * b + t ^ 2 * a := by
    simp only [map_add, ContinuousLinearMap.add_apply, form_real_smul_left, form_real_smul_right,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hu, hsym] at hnonneg
    change 0 ≤ 0 + t * b + (t * b + t * (t * a)) at hnonneg
    nlinarith only [hnonneg]
  have hrel : t * b = -(t ^ 2 * (a + 1)) := by
    have hh := congrArg (fun r : ℝ => t * r) ht
    dsimp only at hh
    nlinarith only [hh]
  have ht2 : t ^ 2 = 0 := le_antisymm
    (by nlinarith only [hpoly, hrel, mul_nonneg ha (sq_nonneg t)]) (sq_nonneg t)
  have ht0 : t = 0 := pow_eq_zero ht2
  rw [ht0, zero_mul] at ht
  exact (neg_eq_zero.mp ht.symm)

/-- A null vector of a Hermitian form nonnegative on a subspace pairs to
zero with every vector in that subspace. -/
theorem hermitianForm_pair_eq_zero_of_diag_zero_on_submodule (hHerm : ∀ x y, conj (B x y) = B y x)
    (S : Submodule ℂ V) (hpos : ∀ x ∈ S, 0 ≤ (B x x).re) (u v : V)
    (huS : u ∈ S) (hvS : v ∈ S) (hu : (B u u).re = 0) :
    B v u = 0 := by
  apply Complex.ext
  · exact re_form_pair_eq_zero_of_diag_zero B hHerm S hpos u v huS hvS hu
  · have h := re_form_pair_eq_zero_of_diag_zero B hHerm S hpos u (Complex.I • v) huS (S.smul_mem _ hvS) hu
    rw [ContinuousLinearMap.map_smulₛₗ, ContinuousLinearMap.smul_apply] at h
    change (conj Complex.I * B v u).re = 0 at h
    simpa [Complex.mul_re] using h

/-- A null vector of a nonnegative Hermitian form pairs to zero with every vector. -/
theorem hermitianForm_pair_eq_zero_of_diag_zero (hHerm : ∀ x y, conj (B x y) = B y x)
    (hpos : ∀ x, 0 ≤ (B x x).re) (u v : V) (hu : (B u u).re = 0) : B v u = 0 :=
  hermitianForm_pair_eq_zero_of_diag_zero_on_submodule B hHerm ⊤ (fun x _ => hpos x) u v
    Submodule.mem_top Submodule.mem_top hu

end HermitianForm

theorem closedMassPair_eq_physical {n : ℕ} (u v : sobolevGraphClosure n) :
    closedMassPair n u v = inner ℂ (formEmbedding n u) (formEmbedding n v) := by
  rw [closedMassPair_apply]
  change (∑ s : Spins n, inner ℂ (u.val (s, none)) (v.val (s, none))) =
    inner ℂ (formEmbedding n u).val (formEmbedding n v).val
  rw [PiLp.inner_apply]
  rfl

theorem closedFragmentTrialEnergy_ge_ground_of_norm_one (m : Molecule) (Y : Configuration m)
    (n : ℕ) (C : ℝ) (u : sobolevGraphClosure n) (hu : ‖formEmbedding n u‖ = 1) :
    fragmentGroundEnergy m Y n ≤ closedFragmentTrialEnergy m Y n C u := by
  have hmass : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu, one_pow]
  have hclosed : IsClosed {v | fragmentGroundEnergy m Y n ≤ closedFragmentTrialEnergy m Y n C v} :=
    isClosed_le continuous_const (continuous_closedFragmentTrialEnergy m Y n C)
  refine closure_minimal ?_ hclosed (mem_closure_normalizedGraphCore hmass)
  rintro _ ⟨ψ, hψ, rfl⟩
  change fragmentGroundEnergy m Y n ≤ closedFragmentTrialEnergy m Y n C (formCoreToClosure n ψ)
  rw [closedFragmentTrialEnergy_core m Y C ψ hψ]
  exact fragmentGroundEnergy_le_trial m Y ⟨ψ.property.1, ψ.property.2, hψ⟩

set_option maxHeartbeats 1200000 in
/-- A normalized minimizer of the closed form satisfies the shifted weak
eigenvalue equation against every vector of the form domain. -/
theorem closedFragmentMinimizer_weakEigen (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) (hu : ‖formEmbedding n u‖ = 1)
    (hE : closedFragmentTrialEnergy m Y n (coulombFormShift m n) u = fragmentGroundEnergy m Y n)
    (v : sobolevGraphClosure n) :
    closedShiftedElectronicPair m Y n (coulombFormShift m n) v u =
      ((fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n : ℝ) : ℂ) *
        inner ℂ (formEmbedding n v) (formEmbedding n u) := by
  let B := closedShiftedElectronicPair m Y n (coulombFormShift m n)
  let d := fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n
  let D := B - (d : ℂ) • closedMassPair n
  have hDapp (x y : sobolevGraphClosure n) :
      D x y = B x y - (d : ℂ) * inner ℂ (formEmbedding n x) (formEmbedding n y) := by
    simp only [D, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      closedMassPair_eq_physical]
  have hHerm (x y : sobolevGraphClosure n) : conj (D x y) = D y x := by
    have hB : conj (B x y) = B y x :=
      closedShiftedElectronicPair_hermitian m Y (coulombFormShift m n) x y
    rw [hDapp, hDapp, map_sub, map_mul, Complex.conj_ofReal, hB, inner_conj_symm]
  have hdiag (x : sobolevGraphClosure n) :
      (D x x).re = (B x x).re - d * ‖formEmbedding n x‖ ^ 2 := by
    have hj : (inner ℂ (formEmbedding n x) (formEmbedding n x)).re =
        ‖formEmbedding n x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (formEmbedding n x)
    rw [hDapp]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hj]
  have hnormLower (x : sobolevGraphClosure n) (hx : ‖formEmbedding n x‖ = 1) :
      d ≤ (B x x).re := by
    have h := closedFragmentTrialEnergy_ge_ground_of_norm_one m Y n (coulombFormShift m n) x hx
    unfold closedFragmentTrialEnergy at h
    dsimp [d, B, nuclearEnergyShift]
    linarith only [h]
  have hpos (x : sobolevGraphClosure n) : 0 ≤ (D x x).re := by
    rw [hdiag]
    by_cases hx : x = 0
    · simp [hx]
    have hj : 0 < ‖formEmbedding n x‖ := norm_pos_iff.mpr fun hz =>
      hx (formEmbedding_injective n (hz.trans (map_zero (formEmbedding n)).symm))
    let r := ‖formEmbedding n x‖
    let w := ((r⁻¹ : ℝ) : ℂ) • x
    have hw : ‖formEmbedding n w‖ = 1 := by
      change ‖formEmbedding n (((r⁻¹ : ℝ) : ℂ) • x)‖ = 1
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hj.le)]
      exact inv_mul_cancel₀ hj.ne'
    have h := hnormLower w hw
    change d ≤ (B (((r⁻¹ : ℝ) : ℂ) • x) (((r⁻¹ : ℝ) : ℂ) • x)).re at h
    rw [form_real_diagonal_smul, inv_pow, mul_comm, ← div_eq_mul_inv] at h
    exact sub_nonneg.mpr ((le_div_iff₀ (pow_pos hj 2)).mp h)
  have hnull : (D u u).re = 0 := by
    rw [hdiag, hu, one_pow, mul_one]
    unfold closedFragmentTrialEnergy at hE
    dsimp [B, d, nuclearEnergyShift]
    linarith only [hE]
  have hzero := hermitianForm_pair_eq_zero_of_diag_zero D hHerm hpos u v hnull
  rw [hDapp] at hzero
  exact sub_eq_zero.mp hzero

/-- The physical image of a normalized closed-form minimizer is a
ground-energy eigenvector of the self-adjoint Coulomb Hamiltonian. -/
theorem coulombHamiltonian_graph_of_groundMinimizer (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) (hu : ‖formEmbedding n u‖ = 1)
    (hE : closedFragmentTrialEnergy m Y n (coulombFormShift m n) u = fragmentGroundEnergy m Y n) :
    (formEmbedding n u, (fragmentGroundEnergy m Y n : ℂ) • formEmbedding n u) ∈
      (coulombHamiltonian m Y n).graph := by
  apply (coulombHamiltonian_graph_iff_form m Y n u _).mpr
  intro v
  rw [closedFragmentMinimizer_weakEigen m Y n u hu hE v, inner_smul_right]
  push_cast
  ring

end Isomerization
