import Isomerization.ClosedForm
import Isomerization.ComplexLaxMilgram
import Isomerization.FormEmbedding
import Mathlib.Analysis.InnerProductSpace.Adjoint

open ContinuousLinearMap Set
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

def coulombFormShift (m : Molecule) (n : ℕ) : ℝ :=
  (closedShiftedElectronicPair_bounds m n).choose

private theorem coulombFormShift_coercive (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re := by
  rw [one_div, inv_mul_eq_div]
  exact ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1

private def coulombFormEquiv (m : Molecule) (Y : Configuration m) (n : ℕ) :
    sobolevGraphClosure n ≃L[ℂ] sobolevGraphClosure n :=
  complexLaxMilgramEquiv (closedShiftedElectronicPair m Y n (coulombFormShift m n))
    (by norm_num) (coulombFormShift_coercive m Y n)

/-- Solution of the shifted Coulomb form equation with a physical L² source. -/
def coulombWeakSolution (m : Molecule) (Y : Configuration m) (n : ℕ) :
    FermionHilbertL2 n →L[ℂ] sobolevGraphClosure n :=
  (coulombFormEquiv m Y n).symm.toContinuousLinearMap.comp (adjoint (formEmbedding n))

theorem coulombWeakSolution_spec (m : Molecule) (Y : Configuration m) (n : ℕ)
    (f : FermionHilbertL2 n) (v : sobolevGraphClosure n) :
    closedShiftedElectronicPair m Y n (coulombFormShift m n) v (coulombWeakSolution m Y n f) =
      inner ℂ (formEmbedding n v) f := by
  rw [← adjoint_inner_right]
  exact complexLaxMilgramEquiv_symm_apply
    (closedShiftedElectronicPair m Y n (coulombFormShift m n)) (by norm_num)
    (coulombFormShift_coercive m Y n)
    (closedShiftedElectronicPair_hermitian m Y (coulombFormShift m n))
    (adjoint (formEmbedding n) f) v

theorem coulombWeakSolution_unique (m : Molecule) (Y : Configuration m) (n : ℕ)
    (f : FermionHilbertL2 n) (u : sobolevGraphClosure n)
    (hu : ∀ v : sobolevGraphClosure n,
      closedShiftedElectronicPair m Y n (coulombFormShift m n) v u =
        inner ℂ (formEmbedding n v) f) :
    u = coulombWeakSolution m Y n f := by
  let d := u - coulombWeakSolution m Y n f
  have hd : closedShiftedElectronicPair m Y n (coulombFormShift m n) d d = 0 := by
    change (closedShiftedElectronicPair m Y n (coulombFormShift m n) d)
      (u - coulombWeakSolution m Y n f) = 0
    rw [map_sub, hu, coulombWeakSolution_spec, sub_self]
  have hb := coulombFormShift_coercive m Y n d
  rw [hd, Complex.zero_re] at hb
  have hn : ‖d‖ = 0 := by nlinarith [norm_nonneg d]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- The physical L² value of the shifted weak solution. -/
def coulombFormResolvent (m : Molecule) (Y : Configuration m) (n : ℕ) :
    FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n :=
  (formEmbedding n).comp (coulombWeakSolution m Y n)

theorem coulombFormResolvent_injective (m : Molecule) (Y : Configuration m) (n : ℕ) :
    Function.Injective (coulombFormResolvent m Y n) := by
  intro f g hfg
  have hsol : coulombWeakSolution m Y n f = coulombWeakSolution m Y n g :=
    formEmbedding_injective n hfg
  apply ext_inner_left ℂ
  intro v
  refine (formEmbedding_denseRange n).induction_on
    (p := fun v => inner ℂ v f = inner ℂ v g) v ?_ ?_
  · exact isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
      (continuous_inner.comp (continuous_id.prodMk continuous_const))
  · intro u
    rw [← coulombWeakSolution_spec m Y n f u, ← coulombWeakSolution_spec m Y n g u, hsol]

theorem coulombFormResolvent_inner (m : Molecule) (Y : Configuration m) (n : ℕ)
    (f g : FermionHilbertL2 n) :
    inner ℂ (coulombFormResolvent m Y n f) g = inner ℂ f (coulombFormResolvent m Y n g) := by
  change inner ℂ (formEmbedding n (coulombWeakSolution m Y n f)) g =
    inner ℂ f (formEmbedding n (coulombWeakSolution m Y n g))
  rw [← coulombWeakSolution_spec m Y n g]
  calc
    _ = conj (closedShiftedElectronicPair m Y n (coulombFormShift m n)
      (coulombWeakSolution m Y n g) (coulombWeakSolution m Y n f)) :=
        (closedShiftedElectronicPair_hermitian m Y (coulombFormShift m n) _ _).symm
    _ = _ := by rw [coulombWeakSolution_spec, inner_conj_symm]

end Isomerization
