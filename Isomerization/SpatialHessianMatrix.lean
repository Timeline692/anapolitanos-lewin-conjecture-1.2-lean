import Isomerization.PuncturedSpatialSphere
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Set
open scoped Matrix

noncomputable section
namespace Isomerization

/-- The matrix of the second Fréchet derivative in the standard spatial
orthonormal basis. -/
def spatialHessianMatrix (f : Spatial → ℝ) (x : Spatial) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ (fderiv ℝ f) x
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)

theorem spatialHessianMatrix_eq_zero_iff (f : Spatial → ℝ) (x : Spatial) :
    spatialHessianMatrix f x = 0 ↔ fderiv ℝ (fderiv ℝ f) x = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let H := fderiv ℝ (fderiv ℝ f) x
  constructor
  · intro h
    have hEntry (i j : Fin 3) : H (b i) (b j) = 0 :=
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) h
    have hBasis (i : Fin 3) : H (b i) = 0 := by
      ext v
      rw [← b.sum_repr v]
      simp [hEntry]
    change H = 0
    ext v w
    rw [← b.sum_repr v]
    simp [hBasis]
  · intro h
    ext i j
    simp [spatialHessianMatrix, h]

theorem spatialHessianMatrix_transpose {f : Spatial → ℝ} {x : Spatial} (hf : ContDiffAt ℝ 2 f x) :
    (spatialHessianMatrix f x)ᵀ = spatialHessianMatrix f x := by
  ext i j
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

theorem continuousOn_spatialHessianMatrix {f : Spatial → ℝ} {s : Set Spatial}
    (h : ContDiffOn ℝ 2 f s) (hs : IsOpen s) : ContinuousOn (spatialHessianMatrix f) s := by
  have h₁ : ContDiffOn ℝ 1 (fderiv ℝ f) s := h.fderiv_of_isOpen hs (by norm_num)
  have h₂ := h₁.continuousOn_fderiv_of_isOpen hs (by norm_num)
  apply continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  exact (h₂.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- A twice continuously differentiable potential off the origin gives a
continuous Hessian field on the unit direction sphere. -/
theorem continuous_spatialHessianMatrix_unitSphere {f : Spatial → ℝ}
    (h : ContDiffOn ℝ 2 f {x | x ≠ 0}) :
    Continuous (fun x : UnitSpatialSphere => spatialHessianMatrix f x.val) := by
  have hOn := continuousOn_spatialHessianMatrix h isOpen_ne
  apply continuousOn_univ.mp
  apply hOn.comp continuous_subtype_val.continuousOn
  intro x _
  change x.val ≠ 0
  intro hx
  have hSphere := x.property
  simp [hx] at hSphere

end Isomerization
