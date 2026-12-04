import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

open scoped InnerProductSpace Matrix

noncomputable section
namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The common kernel of a family compressed to the current subspace.
The kernel condition uses the orthogonal projection onto that subspace. -/
def capCompressionNext {ι : Type*} (S : Submodule ℂ E) (A : ι → E →ₗ[ℂ] E) :
    Submodule ℂ E :=
  S ⊓ ⨅ i, LinearMap.ker (S.starProjection.toLinearMap.comp (A i))

theorem mem_capCompressionNext {ι : Type*} {S : Submodule ℂ E} {A : ι → E →ₗ[ℂ] E} {v : E} :
    v ∈ capCompressionNext S A ↔ v ∈ S ∧ ∀ i, S.starProjection (A i v) = 0 := by
  simp only [capCompressionNext, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe]

/-- Regard a compressed moment as an endomorphism of its current subspace. -/
def capCompressedLinearMap (S : Submodule ℂ E) (A : E →ₗ[ℂ] E) : S →ₗ[ℂ] S :=
  S.orthogonalProjection.toLinearMap.comp (A.comp S.subtype)

/-- A coefficient slice killed by all compressed matrices in any basis
belongs to the next subspace of the filtration. -/
theorem mem_capCompressionNext_of_basis_mulVec_eq_zero {ι a : Type*}
    [Fintype a] [DecidableEq a]
    (S : Submodule ℂ E) (A : ι → E →ₗ[ℂ] E) (b : Module.Basis a ℂ S) (v : S)
    (h : ∀ i, (capCompressedLinearMap S (A i)).toMatrix b b *ᵥ b.repr v = 0) :
    (v : E) ∈ capCompressionNext S A := by
  refine mem_capCompressionNext.mpr ⟨v.property, fun i => ?_⟩
  have hm := h i
  rw [LinearMap.toMatrix_mulVec_repr] at hm
  have hrepr : b.repr (capCompressedLinearMap S (A i) v) = 0 := by
    ext j
    exact congrFun hm j
  have hz : capCompressedLinearMap S (A i) v = 0 :=
    b.repr.injective (hrepr.trans (map_zero b.repr).symm)
  exact congrArg Subtype.val hz

/-- Successive ranks are compressed to the subspace surviving the preceding
ranks. Index `n` is the subspace before processing rank index `n`. -/
def capCompressionFiltration {ι : ℕ → Type*} (A : ∀ n, ι n → E →ₗ[ℂ] E) :
    ℕ → Submodule ℂ E
  | 0 => ⊤
  | n + 1 => capCompressionNext (capCompressionFiltration A n) (A n)

theorem capCompressionFiltration_antitone {ι : ℕ → Type*} (A : ∀ n, ι n → E →ₗ[ℂ] E) :
    Antitone (capCompressionFiltration A) :=
  antitone_nat_of_succ_le fun _ => inf_le_left

/-- An earlier moment has zero compression to every later surviving subspace. -/
theorem capCompressionFiltration_starProjection_eq_zero {ι : ℕ → Type*}
    (A : ∀ n, ι n → E →ₗ[ℂ] E) {n k : ℕ} (hk : k < n)
    {v : E} (hv : v ∈ capCompressionFiltration A n) (j : ι k) :
    (capCompressionFiltration A n).starProjection (A k j v) = 0 := by
  have hNext : v ∈ capCompressionNext (capCompressionFiltration A k) (A k) :=
    capCompressionFiltration_antitone A (Nat.succ_le_of_lt hk) hv
  have hKill := (mem_capCompressionNext.mp hNext).2 j
  have hOrth := (capCompressionFiltration A k).sub_starProjection_mem_orthogonal (A k j v)
  rw [hKill, sub_zero] at hOrth
  have hNew := Submodule.orthogonal_le (capCompressionFiltration_antitone A hk.le) hOrth
  exact congrArg Subtype.val (Submodule.orthogonalProjection_eq_zero_iff.mpr hNew)

/-- Every earlier moment has zero expectation on the surviving subspace.
The proof uses only the annihilation of the compressed operator. -/
theorem capCompressionFiltration_inner_eq_zero {ι : ℕ → Type*}
    (A : ∀ n, ι n → E →ₗ[ℂ] E) {n k : ℕ} (hk : k < n)
    {v : E} (hv : v ∈ capCompressionFiltration A n) (j : ι k) :
    ⟪v, A k j v⟫_ℂ = 0 := by
  let S := capCompressionFiltration A n
  calc
    ⟪v, A k j v⟫_ℂ = ⟪S.starProjection v, A k j v⟫_ℂ := by
      rw [S.starProjection_eq_self_iff.mpr hv]
    _ = ⟪v, S.starProjection (A k j v)⟫_ℂ := S.inner_starProjection_left_eq_right _ _
    _ = 0 := by
      have hKill : S.starProjection (A k j v) = 0 :=
        capCompressionFiltration_starProjection_eq_zero A hk hv j
      rw [hKill, inner_zero_right]

/-- If no unit state has all the first `n` real moments zero, the surviving
subspace after those compressions is trivial. -/
theorem capCompressionFiltration_eq_bot_of_no_unit_zero_moments
    {ι : ℕ → Type*} (A : ∀ n, ι n → E →ₗ[ℂ] E) (n : ℕ)
    (hDetect : ∀ v : E, ‖v‖ = 1 → ∃ k < n, ∃ j : ι k, (⟪v, A k j v⟫_ℂ).re ≠ 0) :
    capCompressionFiltration A n = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  by_contra hne
  let t : ℝ := ‖v‖⁻¹
  let w : E := (t : ℂ) • v
  have hw : w ∈ capCompressionFiltration A n := (capCompressionFiltration A n).smul_mem _ hv
  have ht : 0 ≤ t := inv_nonneg.mpr (norm_nonneg _)
  have hNorm : ‖w‖ = 1 := by
    change ‖(t : ℂ) • v‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  obtain ⟨k, hk, j, h⟩ := hDetect w hNorm
  exact h (by rw [capCompressionFiltration_inner_eq_zero A hk hw j, Complex.zero_re])

end Isomerization
