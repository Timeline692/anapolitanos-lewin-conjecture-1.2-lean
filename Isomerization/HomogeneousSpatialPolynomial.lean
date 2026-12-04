import Isomerization.HarmonicTensorSigns
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext

open scoped BigOperators InnerProductSpace Matrix

noncomputable section
namespace Isomerization

private theorem monomial_is_diagonal_tensor {n : ℕ} (m : Fin 3 →₀ ℕ) (hm : m.degree = n) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ,
      ∀ x : Spatial, A (fun _ => x) = ∏ i : Fin 3, x i ^ m i := by
  classical
  have hCard : Fintype.card (Σ i : Fin 3, Fin (m i)) = n := by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finsupp.degree_eq_sum, hm]
  let e := (Fintype.equivFinOfCardEq hCard).symm
  let f (i : Fin n) := EuclideanSpace.proj (𝕜 := ℝ) (e i).1
  refine ⟨(ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap f, ?_⟩
  intro x
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, f, PiLp.proj_apply]
  rw [Fintype.prod_equiv e _ (fun i => x i.1) (by intro i; rfl), Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Every homogeneous spatial polynomial is the diagonal of a continuous
multilinear tensor. Monomials are represented by repeating coordinate maps. -/
theorem homogeneous_spatial_polynomial_is_diagonal_tensor {n : ℕ}
    (p : MvPolynomial (Fin 3) ℝ) (hp : p.IsHomogeneous n) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ,
      ∀ x : Spatial, A (fun _ => x) = MvPolynomial.eval (fun i => x i) p := by
  classical
  have hSupport (m : p.support) : m.val.degree = n := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp m.property) (hp.coeff_eq_zero h)
  choose A hA using fun m : p.support => monomial_is_diagonal_tensor m.val (hSupport m)
  refine ⟨∑ m ∈ p.support.attach, p.coeff m.val • A m, ?_⟩
  intro x
  have h := congrArg (MvPolynomial.eval fun i => x i) p.as_sum
  rw [map_sum] at h
  have hProduct (m : Fin 3 →₀ ℕ) :
      m.prod (fun i e => x i ^ e) = ∏ i : Fin 3, x i ^ m i :=
    Finsupp.prod_fintype m _ (fun _ => pow_zero _)
  simp only [MvPolynomial.eval_monomial, hProduct] at h
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply, smul_eq_mul, hA]
  exact (Finset.sum_attach p.support (fun m => p.coeff m * ∏ i : Fin 3, x i ^ m i)).trans h.symm

private theorem eval_spatial_polynomial_ne_zero {p : MvPolynomial (Fin 3) ℝ} (hp : p ≠ 0) :
    (fun x : Spatial => MvPolynomial.eval (fun i => x i) p) ≠ 0 := by
  intro h
  apply hp
  apply MvPolynomial.funext
  intro v
  simpa only [Pi.zero_apply, map_zero, PiLp.toLp_apply] using congrFun h (WithLp.toLp 2 v)

/-- A nonzero harmonic homogeneous polynomial of positive degree is
strictly negative in some unit direction. -/
theorem harmonic_spatial_polynomial_exists_negative_direction {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin 3) ℝ) (hHom : p.IsHomogeneous n) (hp : p ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => p.eval (fun i => y i)) x).trace = 0) :
    ∃ e : UnitSpatialSphere, p.eval (fun i => e.val i) < 0 := by
  obtain ⟨A, hA⟩ := homogeneous_spatial_polynomial_is_diagonal_tensor p hHom
  have hDef := funext hA
  obtain ⟨e, he⟩ := harmonic_tensor_exists_negative_direction hn A
    (hDef.symm ▸ eval_spatial_polynomial_ne_zero hp) (hDef.symm ▸ hHarm)
  exact ⟨e, (hA e.val) ▸ he⟩

namespace SpatialSO3

/-- In any degree, nonzero harmonic homogeneous spatial polynomials have
path-connected strict attraction against a dipole over labelled rotations. -/
theorem isPathConnected_dipoleFrames_exteriorHarmonicPolynomial {n : ℕ}
    (p : MvPolynomial (Fin 3) ℝ) (hHom : p.IsHomogeneous n) (hp : p ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => MvPolynomial.eval (fun i => y i) p) x).trace = 0)
    (axis₀ ν : UnitSpatialSphere) :
    let F := exteriorHomogeneousPotential n (fun x : Spatial => MvPolynomial.eval (fun i => x i) p)
    IsPathConnected {q : SpatialSO3 × SpatialSO3 |
      ⟪toIsometry q.1 (gradient F (axis axis₀ q.1⁻¹).val), (axis ν q.2).val⟫_ℝ < 0} := by
  obtain ⟨A, hA⟩ := homogeneous_spatial_polynomial_is_diagonal_tensor p hHom
  have hDef := funext hA
  rw [← hDef] at hHarm ⊢
  exact isPathConnected_dipoleFrames_exteriorHarmonicTensor A
    (hDef.symm ▸ eval_spatial_polynomial_ne_zero hp) hHarm axis₀ ν

/-- In any positive degree, nonzero harmonic homogeneous spatial polynomials
have path-connected strict attraction against a nonzero traceless symmetric
quadrupole over labelled rotations. -/
theorem isPathConnected_quadrupoleFrames_exteriorHarmonicPolynomial {n : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin 3) ℝ) (hHom : p.IsHomogeneous n) (hp : p ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => MvPolynomial.eval (fun i => y i) p) x).trace = 0)
    (axis₀ : UnitSpatialSphere) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0) :
    let F := exteriorHomogeneousPotential n (fun x : Spatial => MvPolynomial.eval (fun i => x i) p)
    IsPathConnected {q : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) q.1) Q q.2 < 0} := by
  obtain ⟨A, hA⟩ := homogeneous_spatial_polynomial_is_diagonal_tensor p hHom
  have hDef := funext hA
  rw [← hDef] at hHarm ⊢
  exact isPathConnected_quadrupoleFrames_exteriorHarmonicTensor hn A
    (hDef.symm ▸ eval_spatial_polynomial_ne_zero hp) hHarm axis₀ Q hQ hQt hQn

end SpatialSO3
end Isomerization
