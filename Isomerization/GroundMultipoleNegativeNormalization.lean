import Isomerization.AssignmentBodyMultipole

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The real diagonal coefficient scales quadratically under real
rescaling of the underlying product-state coefficients. -/
theorem bodyFrameMultipoleMatrixCoefficient_real_diagonal_scale
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (w : ι → ℂ) (e : Spatial) (k : Fin 6) (t : ℝ) :
    (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v
      (fun j => (t : ℂ) * w j) (fun j => (t : ℂ) * w j) e k).re =
      t ^ 2 * (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v w w e k).re := by
  have hValue (s : Spins n) (p : Positions S.card × Positions (n - S.card)) :
      bodyFrameProductSumValue S u v (fun j => (t : ℂ) * w j) s p =
        (t : ℂ) * bodyFrameProductSumValue S u v w s p := by
    simp only [bodyFrameProductSumValue, Finset.mul_sum, mul_assoc]
  have hComplex : bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v
      (fun j => (t : ℂ) * w j) (fun j => (t : ℂ) * w j) e k =
        (↑(t ^ 2) : ℂ) * bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v w w e k := by
    unfold bodyFrameMultipoleMatrixCoefficient
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hValue, map_mul, Complex.conj_ofReal, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
      rw [Complex.ofReal_pow]
      ring)
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using
    congrArg Complex.re hComplex

/-- A strictly negative physical diagonal coefficient has a unit
coefficient vector with the same strict sign. -/
theorem exists_unit_negative_bodyFrameMultipoleMatrixCoefficient
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (w : ι → ℂ) (e : Spatial) (k : Fin 6)
    (hNeg : (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v w w e k).re < 0) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v
        (fun i => ψ i) (fun i => ψ i) e k).re < 0 := by
  have hw : w ≠ 0 := by
    intro heq
    have hzero : (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v 0 0 e k).re = 0 := by
      simpa only [Complex.ofReal_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        bodyFrameMultipoleMatrixCoefficient_real_diagonal_scale m ν Z₁ Z₂ S u v w e k 0
    rw [heq, hzero] at hNeg
    exact (lt_irrefl (0 : ℝ)) hNeg
  let f : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  have hf : 0 < ‖f‖ := norm_pos_iff.mpr (fun h => hw (congrArg WithLp.ofLp h))
  let t : ℝ := ‖f‖⁻¹
  let ψ : EuclideanSpace ℂ ι := (t : ℂ) • f
  have ht : 0 < t := inv_pos.mpr hf
  refine ⟨ψ, ?_, ?_⟩
  · change ‖(t : ℂ) • f‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ hf.ne'
  · change (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v
      (fun j => (t : ℂ) * w j) (fun j => (t : ℂ) * w j) e k).re < 0
    rw [bodyFrameMultipoleMatrixCoefficient_real_diagonal_scale]
    exact mul_neg_of_pos_of_neg (pow_pos ht _) hNeg

end Isomerization
