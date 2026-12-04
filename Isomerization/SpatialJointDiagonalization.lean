import Isomerization.SpatialSO3Axis
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.RingTheory.Noetherian.Basic

open scoped Matrix BigOperators
open Module.End

noncomputable section
namespace Isomerization.SpatialSO3

private theorem diagonalize_of_orthonormalEigenbasis (A : Matrix (Fin 3) (Fin 3) ℝ)
    (w : OrthonormalBasis (Fin 3) ℝ Spatial) (d : Fin 3 → ℝ)
    (hEig : ∀ i, A.toEuclideanLin (w i) = d i • w i) :
    let U := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix w.toBasis
    A = U * Matrix.diagonal d * Uᵀ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let U := e.toBasis.toMatrix w.toBasis
  have hu : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    e.toMatrix_orthonormalBasis_mem_unitary w
  have hUT : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hu
  have hCol (j i : Fin 3) : U j i = WithLp.ofLp (w i) j := rfl
  have hProd : A * U = U * Matrix.diagonal d := by
    ext j i
    have h := congrArg (fun x : Spatial => WithLp.ofLp x j) (hEig i)
    change (WithLp.ofLp (A.toEuclideanLin (w i))) j = _ at h
    rw [Matrix.ofLp_toEuclideanLin_apply] at h
    change (A *ᵥ WithLp.ofLp (w i)) j = d i * WithLp.ofLp (w i) j at h
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hCol, mul_comm] using h
  calc
    A = A * U * Uᵀ := by rw [mul_assoc, hUT, mul_one]
    _ = U * Matrix.diagonal d * Uᵀ := by rw [hProd]

set_option maxHeartbeats 1200000 in
/-- Two commuting real symmetric three-dimensional tensors have a common
oriented orthonormal eigenbasis, with no simplicity requirement on the spectra. -/
theorem exists_proper_jointDiagonalization (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : Aᵀ = A) (hB : Bᵀ = B) (hComm : Commute A B) :
    ∃ (W : SpatialSO3) (a b : Fin 3 → ℝ),
      A = W.val * Matrix.diagonal a * W.valᵀ ∧ B = W.val * Matrix.diagonal b * W.valᵀ := by
  classical
  let F : Spatial →ₗ[ℝ] Spatial := A.toEuclideanLin
  let G : Spatial →ₗ[ℝ] Spatial := B.toEuclideanLin
  have hF : F.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp (by simpa using hA)
  have hG : G.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp (by simpa using hB)
  have hFG : Commute F G := by
    let asLin := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have h := congrArg asLin hComm.eq
    rw [map_mul, map_mul] at h
    exact h
  let E := fun p : ℝ × ℝ => eigenspace F p.2 ⊓ eigenspace G p.1
  have hDir : DirectSum.IsInternal E := hF.directSum_isInternal_of_commute hG hFG
  let I := {i // E i ≠ ⊥}
  have hFinite : {i | E i ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep hDir.submodule_iSupIndep
  letI : Fintype I := hFinite.fintype
  have hDir' : DirectSum.IsInternal (fun i : I => E i.val) :=
    DirectSum.isInternal_ne_bot_iff.mpr hDir
  have hOrth : OrthogonalFamily ℝ (fun i : I => E i.val) (fun i => (E i.val).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij v hv w hw
    have h := hF.orthogonalFamily_eigenspace_inf_eigenspace hG
    exact h.pairwise (fun he => hij (Subtype.ext he)) hv w hw
  let hr : Module.finrank ℝ Spatial = 3 := finrank_euclideanSpace_fin
  let w := hDir'.subordinateOrthonormalBasis hr hOrth
  let p (i : Fin 3) := (hDir'.subordinateOrthonormalBasisIndex hr i hOrth).val
  let a (i : Fin 3) := (p i).2
  let b (i : Fin 3) := (p i).1
  have hEig (i : Fin 3) : w i ∈ E (p i) := hDir'.subordinateOrthonormalBasis_subordinate hr i hOrth
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let U := e.toBasis.toMatrix w.toBasis
  have hA' : A = U * Matrix.diagonal a * Uᵀ :=
    diagonalize_of_orthonormalEigenbasis A w a (fun i => mem_eigenspace_iff.mp ((hEig i).1))
  have hB' : B = U * Matrix.diagonal b * Uᵀ :=
    diagonalize_of_orthonormalEigenbasis B w b (fun i => mem_eigenspace_iff.mp ((hEig i).2))
  have hu : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    e.toMatrix_orthonormalBasis_mem_unitary w
  have hUT : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hu
  have hDetSq : U.det * U.det = 1 := calc
    _ = U.det * (Uᵀ).det := congrArg (fun t : ℝ => U.det * t) (Matrix.det_transpose U).symm
    _ = 1 := by rw [← Matrix.det_mul, hUT, Matrix.det_one]
  have hDet : U.det = 1 ∨ U.det = -1 := by
    rcases mul_eq_zero.mp (show (U.det - 1) * (U.det + 1) = 0 by nlinarith only [hDetSq]) with h | h
    · exact Or.inl (by linarith only [h])
    · exact Or.inr (by linarith only [h])
  rcases hDet with hDet | hDet
  · exact ⟨⟨U, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hu, hDet⟩⟩, a, b, hA', hB'⟩
  · have hneg : -U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      apply Matrix.mem_specialOrthogonalGroup_iff.mpr
      refine ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_, ?_⟩
      · simpa only [Matrix.transpose_neg, neg_mul_neg] using hUT
      · rw [Matrix.det_neg, Fintype.card_fin, hDet]
        norm_num
    refine ⟨⟨-U, hneg⟩, a, b, ?_, ?_⟩
    · simpa only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg] using hA'
    · simpa only [Matrix.transpose_neg, neg_mul, mul_neg, neg_neg] using hB'

end Isomerization.SpatialSO3
