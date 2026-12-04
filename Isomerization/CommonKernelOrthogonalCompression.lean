import Isomerization.GroundCapDipoleSeparation

open Matrix InnerProductSpace
open scoped BigOperators Matrix ComplexOrder InnerProductSpace

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- The common kernel of a family of matrices on its Euclidean coefficient space. -/
def matrixFamilyCommonKernel {a ι : Type*} [Fintype a] [DecidableEq a]
    (A : ι → Matrix a a ℂ) : Submodule ℂ (EuclideanSpace ℂ a) :=
  ⨅ i, LinearMap.ker (A i).toEuclideanLin

theorem mem_matrixFamilyCommonKernel_toLp {a ι : Type*} [Fintype a] [DecidableEq a]
    (A : ι → Matrix a a ℂ) (x : a → ℂ) :
    WithLp.toLp 2 x ∈ matrixFamilyCommonKernel A ↔ ∀ i, A i *ᵥ x = 0 := by
  rw [matrixFamilyCommonKernel, Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, Matrix.toEuclideanLin_apply_piLp_toLp, WithLp.toLp_eq_zero]

/-- The ambient columns of the standard orthonormal basis of a subspace. -/
def submoduleOrthonormalBasisMatrix {a : Type*} [Fintype a]
    (S : Submodule ℂ (EuclideanSpace ℂ a)) : Matrix a (Fin (Module.finrank ℂ S)) ℂ :=
  fun p j => (stdOrthonormalBasis ℂ S j).val p

theorem submoduleOrthonormalBasisMatrix_conjTranspose_mul_self
    {a : Type*} [Fintype a] (S : Submodule ℂ (EuclideanSpace ℂ a)) :
    (submoduleOrthonormalBasisMatrix S)ᴴ * submoduleOrthonormalBasisMatrix S = 1 := by
  ext i j
  have hij := orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ S).orthonormal i j
  rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hij
  rw [Matrix.one_apply]
  exact hij

theorem submoduleOrthonormalBasisMatrix_toEuclideanLin_apply
    {a : Type*} [Fintype a] (S : Submodule ℂ (EuclideanSpace ℂ a))
    (x : EuclideanSpace ℂ (Fin (Module.finrank ℂ S))) :
    (submoduleOrthonormalBasisMatrix S).toEuclideanLin x =
      ((stdOrthonormalBasis ℂ S).repr.symm x : EuclideanSpace ℂ a) := by
  let B := stdOrthonormalBasis ℂ S
  refine PiLp.ext fun p => ?_
  let f : S →ₗ[ℂ] ℂ := (PiLp.projₗ 2 (fun _ : a => ℂ) p).comp S.subtype
  have h := congrArg f (B.sum_repr_symm x)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  change (∑ q, x q * submoduleOrthonormalBasisMatrix S p q) = (B.repr.symm x).val p at h
  exact (Finset.sum_congr rfl fun q _ => mul_comm (submoduleOrthonormalBasisMatrix S p q) (x q)).trans h

theorem submoduleOrthonormalBasisMatrix_mulVec_mem
    {a : Type*} [Fintype a] (S : Submodule ℂ (EuclideanSpace ℂ a))
    (x : Fin (Module.finrank ℂ S) → ℂ) :
    WithLp.toLp 2 (submoduleOrthonormalBasisMatrix S *ᵥ x) ∈ S := by
  rw [← Matrix.toEuclideanLin_apply_piLp_toLp, submoduleOrthonormalBasisMatrix_toEuclideanLin_apply]
  exact Subtype.property _

theorem exists_submoduleOrthonormalBasisMatrix_mulVec_eq
    {a : Type*} [Fintype a] (S : Submodule ℂ (EuclideanSpace ℂ a)) {x : a → ℂ}
    (hx : WithLp.toLp 2 x ∈ S) :
    ∃ z : Fin (Module.finrank ℂ S) → ℂ, submoduleOrthonormalBasisMatrix S *ᵥ z = x := by
  let y : S := ⟨WithLp.toLp 2 x, hx⟩
  let B := stdOrthonormalBasis ℂ S
  refine ⟨WithLp.ofLp (B.repr y), ?_⟩
  have h := submoduleOrthonormalBasisMatrix_toEuclideanLin_apply S (B.repr y)
  change _ = (B.repr.symm (B.repr y)).val at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact congrArg WithLp.ofLp h

theorem submoduleOrthonormalBasisMatrix_projection_mulVec_eq_of_mem
    {a : Type*} [Fintype a] (S : Submodule ℂ (EuclideanSpace ℂ a)) {x : a → ℂ}
    (hx : WithLp.toLp 2 x ∈ S) :
    (submoduleOrthonormalBasisMatrix S * (submoduleOrthonormalBasisMatrix S)ᴴ) *ᵥ x = x := by
  obtain ⟨z, hz⟩ := exists_submoduleOrthonormalBasisMatrix_mulVec_eq S hx
  rw [← hz, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    submoduleOrthonormalBasisMatrix_conjTranspose_mul_self, Matrix.mul_one]

/-- The two coordinate embeddings of a subspace and its orthogonal
complement have orthogonal ranges, and their projections sum to the identity. -/
theorem submoduleOrthonormalBasisMatrix_orthogonal_decomposition
    {a : Type*} [Fintype a] [DecidableEq a] (S : Submodule ℂ (EuclideanSpace ℂ a)) :
    let W := submoduleOrthonormalBasisMatrix S
    let V := submoduleOrthonormalBasisMatrix Sᗮ
    Wᴴ * V = 0 ∧ Vᴴ * W = 0 ∧ W * Wᴴ + V * Vᴴ = 1 := by
  intro W V
  have hW : Wᴴ * W = 1 := submoduleOrthonormalBasisMatrix_conjTranspose_mul_self S
  have hV : Vᴴ * V = 1 := submoduleOrthonormalBasisMatrix_conjTranspose_mul_self Sᗮ
  have hWV : Wᴴ * V = 0 := by
    ext i j
    have hij := Submodule.inner_right_of_mem_orthogonal
      (stdOrthonormalBasis ℂ S i).property (stdOrthonormalBasis ℂ Sᗮ j).property
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hij
    exact hij
  have hVW : Vᴴ * W = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose hWV
  refine ⟨hWV, hVW, ?_⟩
  have hProjW : (W * Wᴴ + V * Vᴴ) * W = W := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hW, hVW, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hProjV : (W * Wᴴ + V * Vᴴ) * V = V := by
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hWV, hV, Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hAction (x : a → ℂ) : (W * Wᴴ + V * Vᴴ) *ᵥ x = x := by
    obtain ⟨y, hy, z, hz, h⟩ := S.exists_add_mem_mem_orthogonal (WithLp.toLp 2 x)
    obtain ⟨p, hp⟩ := exists_submoduleOrthonormalBasisMatrix_mulVec_eq S
      (x := WithLp.ofLp y) hy
    obtain ⟨q, hq⟩ := exists_submoduleOrthonormalBasisMatrix_mulVec_eq Sᗮ
      (x := WithLp.ofLp z) hz
    have hVec : x = W *ᵥ p + V *ᵥ q := by
      change W *ᵥ p = WithLp.ofLp y at hp
      change V *ᵥ q = WithLp.ofLp z at hq
      rw [hp, hq]
      exact congrArg WithLp.ofLp h
    rw [hVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hProjW, hProjV]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.one_mulVec]
  exact hAction _

theorem matrixFamilyCommonKernel_basisMatrix_mul_eq_zero
    {a ι : Type*} [Fintype a] [DecidableEq a] (A : ι → Matrix a a ℂ) (i : ι) :
    A i * submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A) = 0 := by
  let K := matrixFamilyCommonKernel A
  ext p q
  have hq := ((mem_matrixFamilyCommonKernel_toLp A _).1 (stdOrthonormalBasis ℂ K q).property) i
  exact congrFun hq p

/-- Hermitian families preserve the orthogonal complement of their
common kernel, with the compression as their coordinate action. -/
theorem matrixFamilyCommonKernel_complement_intertwines
    {a ι : Type*} [Fintype a] [DecidableEq a]
    (A : ι → Matrix a a ℂ) (hA : ∀ i, (A i).IsHermitian) (i : ι) :
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    A i * V = V * (Vᴴ * A i * V) := by
  intro V
  let K := matrixFamilyCommonKernel A
  apply Matrix.ext_of_mulVec_single
  intro q
  let x := V *ᵥ Pi.single q 1
  have hx : WithLp.toLp 2 x ∈ Kᗮ := submoduleOrthonormalBasisMatrix_mulVec_mem Kᗮ _
  have hy : WithLp.toLp 2 (A i *ᵥ x) ∈ Kᗮ := by
    refine (K.mem_orthogonal _).2 fun y hy => ?_
    have hKill : (A i).toEuclideanLin y = 0 :=
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).1 hy i)
    have hSym := Matrix.isHermitian_iff_isSymmetric.mp (hA i) y (WithLp.toLp 2 x)
    rw [hKill, inner_zero_left, Matrix.toEuclideanLin_apply_piLp_toLp] at hSym
    exact hSym.symm
  have hProj := submoduleOrthonormalBasisMatrix_projection_mulVec_eq_of_mem Kᗮ hy
  simpa only [← Matrix.mulVec_mulVec] using hProj.symm

/-- If every zero-mean density is supported in the common kernel, the
Hermitian family on the orthogonal complement has a definite real
combination. The statement also applies to a zero-dimensional complement. -/
theorem exists_posDef_commonKernel_orthogonal_compression
    {a ι : Type*} [Fintype a] [DecidableEq a] [Fintype ι]
    (A : ι → Matrix a a ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hSupport : ∀ ρ : Matrix a a ℂ, ρ.PosSemidef → ρ.trace = 1 →
      mixedMomentExpectation A ρ = 0 → ∀ i, A i * ρ = 0) :
    let V := submoduleOrthonormalBasisMatrix (matrixFamilyCommonKernel A)ᗮ
    ∃ d : ι → ℝ, (∑ i, d i • (Vᴴ * A i * V)).PosDef := by
  intro V
  let K := matrixFamilyCommonKernel A
  let D (i : ι) := Vᴴ * A i * V
  have hV := submoduleOrthonormalBasisMatrix_conjTranspose_mul_self Kᗮ
  have hNone := no_zero_mixedMomentExpectation_of_zero_support_and_disjoint_range A D V hV
    (fun _ => rfl) hSupport (fun x hx => by
      let y := WithLp.toLp 2 (V *ᵥ x)
      have hy : y ∈ K := (mem_matrixFamilyCommonKernel_toLp A _).2 hx
      have hyOrth : y ∈ Kᗮ := submoduleOrthonormalBasisMatrix_mulVec_mem Kᗮ x
      have hInt : y ∈ K ⊓ Kᗮ := ⟨hy, hyOrth⟩
      have hyZero : y = 0 := by
        simpa only [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] using hInt
      have hVec : V *ᵥ x = 0 := congrArg WithLp.ofLp hyZero
      calc
        x = (Vᴴ * V) *ᵥ x := by rw [hV, Matrix.one_mulVec]
        _ = Vᴴ *ᵥ (V *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hVec, Matrix.mulVec_zero])
  exact exists_posDef_sum_of_no_zero_mixedMomentExpectation D
    (fun i => Matrix.isHermitian_conjTranspose_mul_mul V (hA i)) hNone

end Isomerization
