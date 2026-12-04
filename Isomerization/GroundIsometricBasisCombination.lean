import Isomerization.FragmentBallCutoffBasis
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

open scoped BigOperators ComplexConjugate Matrix

noncomputable section
namespace Isomerization

/-- An orthonormal coordinate compression stays in the fragment ground
space and is orthonormal in the physical fermionic Hilbert space. -/
theorem orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination
    {n : ℕ} {a b : Type*} [Fintype a] [DecidableEq b]
    (m : Molecule) (Y : Configuration m) (u : a → sobolevGraphClosure n)
    (W : Matrix a b ℂ) (hW : Wᴴ * W = 1)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m Y n (u i))
    (hOrth : Orthonormal ℂ (fun i => formEmbedding n (u i))) :
    let v (j : b) := ∑ i, W i j • u i
    Orthonormal ℂ (fun j => formEmbedding n (v j)) ∧
      ∀ j, IsClosedFragmentGroundMinimizer m Y n (v j) := by
  classical
  intro v
  have hV : Orthonormal ℂ (fun j => formEmbedding n (v j)) := by
    refine orthonormal_iff_ite.mpr fun j l => ?_
    simp only [v, map_sum, map_smul]
    rw [hOrth.inner_sum (fun i => W i j) (fun i => W i l) Finset.univ]
    have hAt := congrArg (fun M : Matrix b b ℂ => M j l) hW
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply] using hAt
  refine ⟨hV, fun j => isClosedFragmentGroundMinimizer_of_mem_groundSpace ?_ (hV.norm_eq_one j)⟩
  apply (closedFragmentGroundSpace m Y n).sum_mem
  intro i _
  exact (closedFragmentGroundSpace m Y n).smul_mem _ ((mem_closedFragmentGroundSpace m Y n (u i)).mpr
    (coulombHamiltonian_graph_of_groundMinimizer m Y n (u i) (hu i).1 (hu i).2))

/-- Coordinate isometries on the complete canonical ground basis give
normalized minimizers that can be compressed again. -/
theorem orthonormal_and_isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding_isometric_combination
    {n : ℕ} {b : Type*} [DecidableEq b]
    (m : Molecule) (Y : Configuration m) (hb : FragmentBindingCondition m Y n)
    (W : Matrix (Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n))) b ℂ)
    (hW : Wᴴ * W = 1) :
    let v (j : b) := ∑ i, W i j • coulombGroundBasisFormOfBinding m Y hb i
    Orthonormal ℂ (fun j => formEmbedding n (v j)) ∧
      ∀ j, IsClosedFragmentGroundMinimizer m Y n (v j) :=
  orthonormal_and_isClosedFragmentGroundMinimizer_of_isometric_basisCombination m Y
    (coulombGroundBasisFormOfBinding m Y hb) W hW
    (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m Y hb)
    (by simpa only [formEmbedding_coulombGroundBasisFormOfBinding] using
      coulombGroundBasisVectorOfBinding_orthonormal m Y hb)

end Isomerization
