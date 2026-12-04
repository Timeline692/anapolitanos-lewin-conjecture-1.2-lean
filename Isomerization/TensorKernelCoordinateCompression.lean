import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators Kronecker Matrix

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- If every right slice of a tensor belongs to a common left kernel, an
orthonormal basis of that kernel gives coordinates for the whole tensor. -/
theorem exists_leftKronecker_mulVec_eq_of_common_kernel
    {ι a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (A : ι → Matrix a a ℂ) (z : a × b → ℂ)
    (h : ∀ i j, A i *ᵥ (fun p => z (p, j)) = 0) :
    ∃ (r : ℕ) (W : Matrix a (Fin r) ℂ) (w : Fin r × b → ℂ),
      Wᴴ * W = 1 ∧ (∀ i, A i * W = 0) ∧ (W ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ w = z := by
  classical
  let E := EuclideanSpace ℂ a
  let K : Submodule ℂ E := ⨅ i, LinearMap.ker (A i).toEuclideanLin
  let r := Module.finrank ℂ K
  let B : OrthonormalBasis (Fin r) ℂ K := stdOrthonormalBasis ℂ K
  let x (j : b) : K := ⟨WithLp.toLp 2 (fun p => z (p, j)), by
    refine (Submodule.mem_iInf _).2 fun i => LinearMap.mem_ker.2 ?_
    rw [Matrix.toEuclideanLin_apply_piLp_toLp, h i j]
    rfl⟩
  let W : Matrix a (Fin r) ℂ := fun p q => (B q).val p
  let w (q : Fin r × b) : ℂ := B.repr (x q.2) q.1
  refine ⟨r, W, w, ?_, ?_, ?_⟩
  · ext i j
    have hij := orthonormal_iff_ite.mp B.orthonormal i j
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hij
    rw [Matrix.one_apply]
    exact hij
  · intro i
    ext p q
    have hq := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).1 (B q).property i)
    exact congrArg (fun y : E => y p) hq
  · funext pj
    obtain ⟨p, j⟩ := pj
    let f : K →ₗ[ℂ] ℂ := (PiLp.projₗ 2 (fun _ : a => ℂ) p).comp K.subtype
    have hCol := congrArg f (B.sum_repr (x j))
    simp only [map_sum, map_smul, smul_eq_mul] at hCol
    change (∑ q : Fin r, w (q, j) * W p q) = z (p, j) at hCol
    calc
      _ = ∑ q : Fin r, W p q * w (q, j) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne
          simp [Ne.symm hne]
        · simp
      _ = ∑ q : Fin r, w (q, j) * W p q := Finset.sum_congr rfl fun q _ => mul_comm _ _
      _ = _ := hCol

/-- A nonzero tensor reconstructed through a left embedding requires at
least one left coordinate. -/
theorem leftKronecker_rank_pos_of_mulVec_eq_ne_zero
    {r : ℕ} {a b : Type*} [Fintype b] [DecidableEq b]
    (W : Matrix a (Fin r) ℂ) (w : Fin r × b → ℂ) (z : a × b → ℂ)
    (h : (W ⊗ₖ (1 : Matrix b b ℂ)) *ᵥ w = z) (hz : z ≠ 0) :
    0 < r := by
  by_contra! hr
  obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
  apply hz
  rw [← h]
  funext p
  simp [Matrix.mulVec, dotProduct]

end Isomerization
