import Isomerization.ClosedScalarMultiplier
import Isomerization.ClosedVariational

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

section Multiplier

variable (f : Positions n → ℝ) (hf : AEStronglyMeasurable f) {B : ℝ}
  (hB : ∀ x, ‖f x‖ ≤ B)
  (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)

def ambientBoundedMultiplier : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Spins n => SpinorL2 n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun s => (measurableScalarMultiplierL2 f hf hB).comp
      (PiLp.proj 2 (fun _ : Spins n => SpinorL2 n) s))

theorem ambientBoundedMultiplier_ae (u : FermionAmbientL2 n) (s : Spins n) :
    (ambientBoundedMultiplier f hf hB u s : Positions n → ℂ) =ᵐ[volume] fun x => f x • u s x :=
  measurableScalarMultiplierL2_ae f hf hB (u s)

include hperm in
/-- A bounded real permutation-invariant potential acts by multiplication
on the physical fermionic Hilbert space. -/
def fermionBoundedMultiplier : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n :=
  ((ambientBoundedMultiplier f hf hB).comp (fermionL2Submodule n).subtypeL).codRestrict
    (fermionL2Submodule n) fun u => by
      change aeAntisymmetric (fun s => (ambientBoundedMultiplier f hf hB u.val s : Positions n → ℂ))
      have hu : aeAntisymmetric (fun s => (u.val s : Positions n → ℂ)) := u.property
      intro p s
      have h₁ := (ambientBoundedMultiplier_ae f hf hB u.val (s ∘ p)).comp_tendsto
        (measurePreserving_spatialPermutation p).quasiMeasurePreserving.tendsto_ae
      filter_upwards [h₁, ambientBoundedMultiplier_ae f hf hB u.val s, hu p s] with x hx hx' hux
      change ambientBoundedMultiplier f hf hB u.val (s ∘ p) (x ∘ p) =
        ((p.sign : ℤ) : ℂ) * ambientBoundedMultiplier f hf hB u.val s x
      change ambientBoundedMultiplier f hf hB u.val (s ∘ p) (x ∘ p) =
        f (x ∘ p) • u.val (s ∘ p) (x ∘ p) at hx
      change u.val (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * u.val s x at hux
      rw [hx, hx', hperm, hux]
      exact smul_comm (f x) ((p.sign : ℤ) : ℂ) (u.val s x)

theorem fermionBoundedMultiplier_ae (u : FermionHilbertL2 n) (s : Spins n) :
    ((fermionBoundedMultiplier f hf hB hperm u).val s : Positions n → ℂ) =ᵐ[volume]
      fun x => f x • u.val s x :=
  ambientBoundedMultiplier_ae f hf hB u.val s

theorem fermionBoundedMultiplier_apply_norm_le (u : FermionHilbertL2 n) :
    ‖fermionBoundedMultiplier f hf hB hperm u‖ ≤ B * ‖u‖ := by
  have hB₀ : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  change ‖ambientBoundedMultiplier f hf hB u.val‖ ≤ B * ‖u.val‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB₀ (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (measurableScalarMultiplierL2_norm_le f hf hB (u.val s)) 2

theorem fermionBoundedMultiplier_norm_le : ‖fermionBoundedMultiplier f hf hB hperm‖ ≤ B :=
  (fermionBoundedMultiplier f hf hB hperm).opNorm_le_bound ((norm_nonneg (f 0)).trans (hB 0))
    (fermionBoundedMultiplier_apply_norm_le f hf hB hperm)

theorem fermionBoundedMultiplier_symmetric (u v : FermionHilbertL2 n) :
    inner ℂ (fermionBoundedMultiplier f hf hB hperm u) v =
      inner ℂ u (fermionBoundedMultiplier f hf hB hperm v) := by
  change inner ℂ (fermionBoundedMultiplier f hf hB hperm u).val v.val =
    inner ℂ u.val (fermionBoundedMultiplier f hf hB hperm v).val
  simp only [PiLp.inner_apply, MeasureTheory.L2.inner_def]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [fermionBoundedMultiplier_ae f hf hB hperm u s,
    fermionBoundedMultiplier_ae f hf hB hperm v s] with x hx hy
  rw [hx, hy, Complex.real_smul, Complex.real_smul, RCLike.inner_apply', RCLike.inner_apply',
    map_mul, Complex.conj_ofReal]
  ring

theorem fermionBoundedMultiplier_inner (u v : FermionHilbertL2 n) :
    inner ℂ u (fermionBoundedMultiplier f hf hB hperm v) =
      ∑ s, ∫ x, (f x : ℂ) * conj (u.val s x) * v.val s x := by
  change inner ℂ u.val (fermionBoundedMultiplier f hf hB hperm v).val = _
  simp only [PiLp.inner_apply, MeasureTheory.L2.inner_def]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [fermionBoundedMultiplier_ae f hf hB hperm v s] with x hx
  rw [hx, Complex.real_smul, RCLike.inner_apply']
  ring

/-- The real diagonal of the physical multiplier pairing on smooth core states. -/
theorem fermionBoundedMultiplier_inner_core_diag (ψ : FermionFormCore n) :
    (inner ℂ (fermionCoreToL2 n ψ) (fermionBoundedMultiplier f hf hB hperm (fermionCoreToL2 n ψ))).re =
      ∑ s, ∫ x, f x * ‖ψ.val s x‖ ^ 2 := by
  let u := fermionCoreToL2 n ψ
  let w := fermionBoundedMultiplier f hf hB hperm u
  change (inner ℂ u.val w.val).re = _
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hre : (∫ x, (inner ℂ (u.val s x) (w.val s x)).re) =
      (∫ x, inner ℂ (u.val s x) (w.val s x)).re :=
    integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (u.val s) (w.val s))
  rw [MeasureTheory.L2.inner_def, ← hre]
  apply integral_congr_ae
  filter_upwards [fermionBoundedMultiplier_ae f hf hB hperm u s, fermionCoreToL2_coe ψ s]
    with x hw hx
  change (inner ℂ (u.val s x) (w.val s x)).re = _
  change w.val s x = f x • u.val s x at hw
  change u.val s x = ψ.val s x at hx
  rw [hw, hx, Complex.real_smul, ← smul_eq_mul (f x : ℂ), inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (fun r : ℝ => f x * r) (inner_self_eq_norm_sq (𝕜 := ℂ) (ψ.val s x))

end Multiplier

/-- Forgetting the derivative coordinates contracts the Sobolev graph norm. -/
theorem norm_formEmbedding_le (u : sobolevGraphClosure n) : ‖formEmbedding n u‖ ≤ ‖u‖ := by
  change ‖(formEmbedding n u).val‖ ≤ ‖u.val‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun s _ => ?_
  change ‖u.val (s, none)‖ ^ 2 ≤ ∑ j, ‖u.val (s, j)‖ ^ 2
  exact Finset.single_le_sum (f := fun j : Option (Fin n × Fin 3) => ‖u.val (s, j)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ none)

end Isomerization
