import Isomerization.CapCompressionFiltration
import Isomerization.CapCubicMomentFaithfulness
import Isomerization.CapHomogeneousContinuation

open Set
open scoped Kronecker Matrix ComplexOrder

noncomputable section
namespace Isomerization

/-- The cubic step of the compressed common-kernel filtration. Once the
degree-four coefficient factors on the cone, cap positivity and a
nonpositive expectation force each slice into the next compression. -/
theorem capCubicMoment_slices_mem_compressionNext
    {E a b : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype a] [DecidableEq a] [Fintype b]
    (S : Submodule ℂ E) (basis : Module.Basis a ℂ S)
    (M : Fin 3 → Fin 3 → Fin 3 → E →ₗ[ℂ] E) (slice : b → S)
    (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ)
    (hB : ∀ x : Fin 3 → ℝ, (B (fun i => (x i : ℂ))).IsHermitian)
    (d : Fin 3 → ℝ) (hd : (B (fun i => (d i : ℂ))).PosDef)
    (K : Matrix (a × b) (a × b) (MvPolynomial (Fin 3) ℂ))
    (hK : ∀ i j, (K i j).IsHomogeneous 4)
    (c : ℂ) (hc : c ≠ 0)
    {C : Set UnitSpatialSphere} (hC : IsOpen C) (hNonempty : C.Nonempty) :
    let v (p : a × b) := basis.repr (slice p.2) p.1
    let A (i j k : Fin 3) := (capCompressedLinearMap S (M i j k)).toMatrix basis basis
    (∀ i j k, A i j k = A j i k) →
    (∀ i j k, A i j k = A i k j) →
    (∀ i, ∑ j, A i j j = 0) →
    (∀ z ∈ complexNullCone,
      K.map (MvPolynomial.eval z) = c • ((∑ i, ∑ j, ∑ k, (z i * z j * z k) • A i j k) ⊗ₖ B z)) →
    (∀ u ∈ C, (K.map (MvPolynomial.eval fun i => (u.val i : ℂ))).PosSemidef) →
    (∀ u ∈ C, (star v ⬝ᵥ (K.map (MvPolynomial.eval fun i => (u.val i : ℂ))) *ᵥ v).re ≤ 0) →
    ∀ l, (slice l : E) ∈ capCompressionNext S
      (fun ijk : Fin 3 × Fin 3 × Fin 3 => M ijk.1 ijk.2.1 ijk.2.2) := by
  intro v A hSwap₁ hSwap₂ hTrace hFactor hPos hExp
  have hAction := cap_homogeneous_mulVec_eq_zero K 4 hK hC hNonempty v hPos hExp
  have hSlices := cubicMoment_kronecker_pencil_annihilates_slices A hSwap₁ hSwap₂ hTrace
    B hB d hd v (fun z hz => by
      have h := hAction z
      rw [hFactor z hz, Matrix.smul_mulVec] at h
      exact (smul_eq_zero.mp h).resolve_left hc)
  intro l
  exact mem_capCompressionNext_of_basis_mulVec_eq_zero S _ basis (slice l)
    (fun ijk => hSlices ijk.1 ijk.2.1 ijk.2.2 l)

end Isomerization
