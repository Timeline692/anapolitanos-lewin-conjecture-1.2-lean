import Isomerization.PositiveCompressedMomentPair
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Separation of compressed moment expectations

The absence of a zero mixed expectation, expressed by exclusion from the convex hull of
the pure-state expectations, implies a positive definite real combination of the moments.
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Matrix

namespace Isomerization

private theorem sum_eq_sum_comp_embedding_of_eq_zero
    {I J G : Type*} [Fintype I] [Fintype J] [AddCommMonoid G]
    (e : I ↪ J) (g : J → G) (hg : ∀ j, j ∉ Finset.univ.map e → g j = 0) :
    ∑ j, g j = ∑ i, g (e i) := by
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  exact fun j _ hj => hg j hj

/-- The convex hull of a compact set in a finite-dimensional real normed space is compact. -/
theorem isCompact_convexHull_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  let J := Fin (Module.finrank ℝ E + 1)
  let P := stdSimplex ℝ J ×ˢ Set.pi Set.univ (fun _ : J => s)
  let F : (J → ℝ) × (J → E) → E := fun p => ∑ j, p.1 j • p.2 j
  have hPi : IsCompact (Set.pi Set.univ (fun _ : J => s)) := by
    convert (isCompact_pi_infinite (fun _ : J => hs)) using 1
    ext z
    simp [Set.mem_pi]
  have hP : IsCompact P := (isCompact_stdSimplex J).prod hPi
  have hF : Continuous F := continuous_finset_sum _ fun j _ =>
    ((continuous_apply j).comp continuous_fst).smul ((continuous_apply j).comp continuous_snd)
  have heq : convexHull ℝ s = F '' P := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hind, hw, hsum, hcomb⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card J := by
        change Fintype.card ι ≤ Fintype.card (Fin (Module.finrank ℝ E + 1))
        rw [Fintype.card_fin]
        exact hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      let W := Function.extend e w (fun _ => 0)
      let Z := Function.extend e z (fun _ => a)
      have hW (i : ι) : W (e i) = w i := e.injective.extend_apply _ _ _
      have hZ (i : ι) : Z (e i) = z i := e.injective.extend_apply _ _ _
      have hW₀ (j : J) (hj : j ∉ Finset.univ.map e) : W j = 0 := by
        apply Function.extend_apply'
        simpa using hj
      refine ⟨(W, Z), ⟨⟨?_, ?_⟩, Set.mem_pi.mpr ?_⟩, ?_⟩
      · intro j
        change 0 ≤ W j
        by_cases hj : j ∈ Finset.univ.map e
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
          exact (hW i).symm ▸ (hw i).le
        · rw [hW₀ j hj]
      · change (∑ j, W j) = 1
        rw [sum_eq_sum_comp_embedding_of_eq_zero e W hW₀]
        simpa only [hW] using hsum
      · intro j _
        change Z j ∈ s
        by_cases hj : j ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hj
          rw [hZ]
          exact hz (Set.mem_range_self i)
        · rw [show Z j = a from Function.extend_apply' _ _ _ hj]
          exact ha
      · change (∑ j, W j • Z j) = x
        have hWZ (j : J) (hj : j ∉ Finset.univ.map e) : W j • Z j = 0 := by
          rw [hW₀ j hj, zero_smul]
        rw [sum_eq_sum_comp_embedding_of_eq_zero e (fun j => W j • Z j) hWZ]
        simpa only [hW, hZ] using hcomb
    · rintro ⟨⟨w, z⟩, ⟨⟨hw, hsum⟩, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw hsum
        (fun j => Set.mem_pi.mp hz j (Set.mem_univ j)) rfl
  rw [heq]
  exact hP.image hF

variable {n ι : Type*} [Fintype n]

/-- Coordinates of the real expectation vector of a family of compressed moments. -/
noncomputable def compressedMomentExpectation (A : ι → Matrix n n ℂ)
    (z : EuclideanSpace ℂ n) : ι → ℝ :=
  fun i => (star (WithLp.ofLp z) ⬝ᵥ (A i *ᵥ WithLp.ofLp z)).re

/-- The expectation vectors obtained from Euclidean unit vectors. -/
def pureMomentExpectations (A : ι → Matrix n n ℂ) : Set (ι → ℝ) :=
  compressedMomentExpectation A '' Metric.sphere 0 1

theorem continuous_compressedMomentExpectation (A : ι → Matrix n n ℂ) :
    Continuous (compressedMomentExpectation A) := by
  apply continuous_pi
  intro i
  unfold compressedMomentExpectation dotProduct Matrix.mulVec
  apply Complex.continuous_re.comp
  apply continuous_finset_sum
  intro j _
  apply Continuous.mul
  · exact (PiLp.continuous_apply 2 (fun _ : n => ℂ) j).star
  · exact continuous_finset_sum _ fun k _ =>
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : n => ℂ) k)

/-- Strict separation of zero from the mixed means gives a positive definite real combination
of the Hermitian moments. -/
theorem exists_posDef_sum_of_zero_not_mem_convexHull_pureMomentExpectations
    [Fintype ι] (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hzero : 0 ∉ convexHull ℝ (pureMomentExpectations A)) :
    ∃ c : ι → ℝ, (∑ i, c i • A i).PosDef := by
  classical
  have hclosed : IsClosed (convexHull ℝ (pureMomentExpectations A)) :=
    (isCompact_convexHull_of_finiteDimensional
      ((isCompact_sphere 0 1).image (continuous_compressedMomentExpectation A))).isClosed
  obtain ⟨f, b, hb, hsep⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    hclosed hzero
  have hb₀ : 0 < b := by simpa using hb
  let c : ι → ℝ := fun i => f (Pi.single i 1)
  have hf (v : ι → ℝ) : f v = ∑ i, c i * v i := by
    have hdecomp : ∑ i, v i • (Pi.single i 1 : ι → ℝ) = v := by
      conv_rhs => rw [← Finset.univ_sum_single v]
      apply Finset.sum_congr rfl
      intro i _
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    conv_lhs => rw [← hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  let S : Matrix n n ℂ := ∑ i, c i • A i
  have hS : S.IsHermitian := by
    change Sᴴ = S
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial,
      fun i => (hA i).eq]
  have hpos (z : EuclideanSpace ℂ n) (hz : ‖z‖ = 1) :
      0 < (star (WithLp.ofLp z) ⬝ᵥ (S *ᵥ WithLp.ofLp z)).re := by
    have hmem : compressedMomentExpectation A z ∈ pureMomentExpectations A :=
      ⟨z, by simpa only [Metric.mem_sphere, dist_zero_right], rfl⟩
    have h := hb₀.trans (hsep _ (subset_convexHull ℝ _ hmem))
    rw [hf] at h
    simpa only [S, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      Complex.re_sum, Complex.smul_re, smul_eq_mul, compressedMomentExpectation] using h
  refine ⟨c, ⟨hS, ?_⟩⟩
  intro z hz
  let z₂ : EuclideanSpace ℂ n := WithLp.toLp 2 z
  let r : ℝ := ‖z₂‖
  have hr : 0 < r := norm_pos_iff.mpr (fun h => hz (congrArg WithLp.ofLp h))
  let v : EuclideanSpace ℂ n := r⁻¹ • z₂
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖r⁻¹‖ * r from norm_smul _ _, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have hp := hpos v hv
  change 0 < (star (r⁻¹ • z) ⬝ᵥ (S *ᵥ (r⁻¹ • z))).re at hp
  simp only [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.smul_re, smul_eq_mul] at hp
  exact RCLike.pos_iff.mpr ⟨pos_of_mul_pos_right
    (pos_of_mul_pos_right hp (inv_nonneg.mpr hr.le)) (inv_nonneg.mpr hr.le),
    hS.im_star_dotProduct_mulVec_self z⟩

/-- The mixed expectation vector specified by a density matrix. -/
noncomputable def mixedMomentExpectation (A : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) : ι → ℝ :=
  fun i => ((A i * ρ).trace).re

/-- The convex hull of the pure expectations is the set of trace-one positive semidefinite
density-matrix expectations. -/
theorem mem_convexHull_pureMomentExpectations_iff
    (A : ι → Matrix n n ℂ) (v : ι → ℝ) :
    v ∈ convexHull ℝ (pureMomentExpectations A) ↔
      ∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ mixedMomentExpectation A ρ = v := by
  classical
  constructor
  · intro hv
    obtain ⟨κ, _, w, y, hw₀, hw₁, hy, hmean⟩ := mem_convexHull_iff_exists_fintype.mp hv
    choose z hz hzy using hy
    let P (j : κ) : Matrix n n ℂ := vecMulVec (WithLp.ofLp (z j)) (star (WithLp.ofLp (z j)))
    let ρ := ∑ j, w j • P j
    have hP (j : κ) : (P j).PosSemidef := posSemidef_vecMulVec_self_star _
    have hPTrace (j : κ) : (P j).trace = 1 := by
      have hnorm : ‖z j‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hz j
      rw [show (P j).trace = inner ℂ (z j) (z j) from rfl]
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      simp
    refine ⟨ρ, nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun j _ => ((hP j).smul (hw₀ j)).nonneg),
      ?_, ?_⟩
    · simp only [ρ, trace_sum, trace_smul, hPTrace, Complex.real_smul, mul_one]
      exact_mod_cast hw₁
    · funext i
      have hCoord := congrFun hmean i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hCoord
      rw [← hCoord]
      simp only [mixedMomentExpectation, ρ, Matrix.mul_sum, Matrix.mul_smul, trace_sum,
        trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hzy j]
      simp only [P, Matrix.mul_vecMulVec, trace_vecMulVec, compressedMomentExpectation]
      rw [dotProduct_comm]
  · rintro ⟨ρ, hρ, hTrace, rfl⟩
    let hH := hρ.isHermitian
    let z : n → EuclideanSpace ℂ n := hH.eigenvectorBasis
    let w : n → ℝ := hH.eigenvalues
    let U : Matrix n n ℂ := hH.eigenvectorUnitary
    let D : Matrix n n ℂ := diagonal (Complex.ofReal ∘ w)
    have hρUD : ρ = U * D * Uᴴ := hH.spectral_theorem
    have hw : ∑ j, w j = 1 := by
      simpa only [w, Complex.one_re, Complex.re_sum, Complex.ofReal_re] using
        congrArg Complex.re (hH.trace_eq_sum_eigenvalues.symm.trans hTrace)
    refine mem_convexHull_of_exists_fintype w (fun j => compressedMomentExpectation A (z j))
      hρ.eigenvalues_nonneg hw (fun j => ⟨z j, ?_, rfl⟩) ?_
    · simpa only [Metric.mem_sphere, dist_zero_right] using hH.eigenvectorBasis.orthonormal.norm_eq_one j
    · funext i
      have htr : (A i * ρ).trace = ((Uᴴ * A i * U) * D).trace := by
        calc
          (A i * ρ).trace = (A i * U * D * Uᴴ).trace := by
            rw [hρUD]
            simp only [Matrix.mul_assoc]
          _ = (Uᴴ * (A i * U * D)).trace := Matrix.trace_mul_comm _ _
          _ = ((Uᴴ * A i * U) * D).trace := by simp only [Matrix.mul_assoc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mixedMomentExpectation]
      rw [htr]
      change _ = (∑ j, ((Uᴴ * A i * U) * D) j j).re
      simp only [mul_diagonal, D, Function.comp_apply, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hentry : (Uᴴ * A i * U) j j =
          star (WithLp.ofLp (z j)) ⬝ᵥ (A i *ᵥ WithLp.ofLp (z j)) := by
        rw [Matrix.mul_assoc]
        change Matrix.row Uᴴ j ⬝ᵥ (A i *ᵥ Matrix.col U j) = _
        have hcol : Matrix.col U j = WithLp.ofLp (z j) := hH.eigenvectorUnitary_col_eq j
        have hrow : Matrix.row Uᴴ j = star (Matrix.col U j) := rfl
        rw [hrow, hcol]
      rw [hentry, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_comm _ _

/-- With no trace-one positive semidefinite matrix having zero mixed expectation, a real
combination of the Hermitian moments is positive definite. -/
theorem exists_posDef_sum_of_no_zero_mixedMomentExpectation
    [Fintype ι] (A : ι → Matrix n n ℂ) (hA : ∀ i, (A i).IsHermitian)
    (hzero : ¬ ∃ ρ : Matrix n n ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ mixedMomentExpectation A ρ = 0) :
    ∃ c : ι → ℝ, (∑ i, c i • A i).PosDef :=
  exists_posDef_sum_of_zero_not_mem_convexHull_pureMomentExpectations A hA
    (fun h => hzero ((mem_convexHull_pureMomentExpectations_iff A 0).mp h))

end Isomerization
