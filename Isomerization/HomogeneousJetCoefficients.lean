import Isomerization.ExteriorHarmonicJet
import Isomerization.SpatialHessianMatrix
import Isomerization.TranslatedHomogeneousTerms
import Mathlib.Algebra.Polynomial.Roots

open Set Polynomial
open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

private theorem rayPolynomial_eq {p q : ℝ[X]}
    (h : ∀ t : ℝ, 0 < t → p.eval t = q.eval t) : p = q := by
  apply eq_of_infinite_eval_eq
  exact (Set.Ioi_infinite (0 : ℝ)).mono fun _ ht => h _ ht

private theorem raySum_coeff (N k : ℕ) (a : ℕ → ℝ) (hk : k < N) :
    (∑ j ∈ Finset.range N, monomial j (a j)).coeff k = a k := by
  simp [finset_sum_coeff, coeff_monomial, hk]

private theorem coefficient_zero_of_raySum_zero {N k : ℕ} (a : ℕ → ℝ)
    (hk : k < N) (h : ∀ t : ℝ, 0 < t → (∑ i ∈ Finset.range N, t ^ i * a i) = 0) :
    a k = 0 := by
  have hPoly : (∑ i ∈ Finset.range N, monomial i (a i)) = 0 := by
    apply rayPolynomial_eq
    intro t ht
    simpa only [eval_finset_sum, eval_monomial, eval_zero, mul_comm] using h t ht
  rw [← raySum_coeff N k a hk, hPoly, coeff_zero]

private theorem coefficient_zero_of_raySum_eq_mul {N k : ℕ} (a b : ℕ → ℝ)
    (hk : k < N) (hk₀ : 0 < k) (hb : b (k-1) = 0)
    (h : ∀ t : ℝ, 0 < t → (∑ i ∈ Finset.range N, t ^ i * a i) =
      t * ∑ i ∈ Finset.range N, t ^ i * b i) : a k = 0 := by
  let q : ℝ[X] := ∑ i ∈ Finset.range N, monomial i (b i)
  have hPoly : (∑ i ∈ Finset.range N, monomial i (a i)) = X * q := by
    apply rayPolynomial_eq
    intro t ht
    simpa only [q, eval_finset_sum, eval_monomial, eval_mul, eval_X, mul_comm] using h t ht
  rw [← raySum_coeff N k a hk, hPoly, show k = (k-1)+1 by omega, coeff_X_mul]
  rw [show q.coeff (k-1) = b (k-1) from raySum_coeff N _ b (by omega), hb]

private theorem fderiv_smul_comp_of_scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spatial → F} (hf : Differentiable ℝ f)
    {a b t : ℝ} (ha : ∀ u : Spatial, a • f (t • u) = b • f u) (u : Spatial) :
    (a * t) • fderiv ℝ f (t • u) = b • fderiv ℝ f u := by
  have hLeft := ((hf (t • u)).hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul t)).const_smul a
  have hRight := (hf u).hasFDerivAt.const_smul b
  have hEq := (hLeft.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v => (ha v).symm)).unique hRight
  ext v
  have h := congrArg (fun L : Spatial →L[ℝ] F => L v) hEq
  simpa only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, mul_smul] using h

private theorem fderiv_homogeneous_scaled {f : Spatial → ℝ} (hf : Differentiable ℝ f)
    (j : ℕ) (hh : ∀ (u : Spatial) (t : ℝ), f (t • u) = t^j * f u)
    (u v : Spatial) (t : ℝ) : t * fderiv ℝ f (t • u) v = t^j * fderiv ℝ f u v := by
  have h := fderiv_smul_comp_of_scaled hf (a := 1) (b := t^j) (t := t)
    (fun u => by simpa only [one_smul, smul_eq_mul, one_mul] using hh u t) u
  simpa only [one_mul, ContinuousLinearMap.smul_apply, smul_eq_mul] using
    congrArg (fun L : Spatial →L[ℝ] ℝ => L v) h

private theorem hessian_homogeneous_scaled {f : Spatial → ℝ} (hf : ContDiff ℝ 2 f)
    (j : ℕ) (hh : ∀ (u : Spatial) (t : ℝ), f (t • u) = t^j * f u)
    (u v w : Spatial) (t : ℝ) :
    (t*t) * fderiv ℝ (fderiv ℝ f) (t • u) v w = t^j * fderiv ℝ (fderiv ℝ f) u v w := by
  have hDiff := hf.differentiable (by norm_num)
  have hDiff' := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
  have h1 (y : Spatial) : t • fderiv ℝ f (t • y) = t^j • fderiv ℝ f y := by
    ext v
    exact fderiv_homogeneous_scaled hDiff j hh y v t
  have h2 := fderiv_smul_comp_of_scaled hDiff' h1 u
  simpa only [ContinuousLinearMap.smul_apply, smul_eq_mul] using
    congrArg (fun L : Spatial →L[ℝ] Spatial →L[ℝ] ℝ => L v w) h2

private theorem fderiv_of_translated_sum {P : Spatial → ℝ} {z : Spatial} {N : ℕ}
    {H : ℕ → Spatial → ℝ} (hC : ∀ i, ContDiff ℝ 2 (H i))
    (hSum : ∀ u, P (z+u) = ∑ i ∈ Finset.range N, H i u) (u : Spatial) :
    fderiv ℝ P (z+u) = ∑ i ∈ Finset.range N, fderiv ℝ (H i) u := by
  have h := congrArg (fun f : Spatial → ℝ => fderiv ℝ f u) (funext hSum)
  dsimp only at h
  rw [fderiv_comp_add_left, fderiv_fun_sum (fun i _ => (hC i).differentiable (by norm_num) u)] at h
  exact h

private theorem hessian_of_translated_sum {P : Spatial → ℝ} {z : Spatial} {N : ℕ}
    {H : ℕ → Spatial → ℝ} (hC : ∀ i, ContDiff ℝ 2 (H i))
    (hSum : ∀ u, P (z+u) = ∑ i ∈ Finset.range N, H i u) (u : Spatial) :
    fderiv ℝ (fderiv ℝ P) (z+u) = ∑ i ∈ Finset.range N, fderiv ℝ (fderiv ℝ (H i)) u := by
  have h := congrArg (fun f : Spatial → (Spatial →L[ℝ] ℝ) => fderiv ℝ f u)
    (funext (fderiv_of_translated_sum hC hSum))
  dsimp only at h
  rw [fderiv_comp_add_left, fderiv_fun_sum (fun i _ =>
    ((hC i).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl u)] at h
  exact h

/-- Each homogeneous coefficient of a translated harmonic polynomial is harmonic. -/
theorem translated_homogeneous_hessian_trace_zero {P : Spatial → ℝ} {z : Spatial} {N : ℕ}
    {H : ℕ → Spatial → ℝ} (hC : ∀ i, ContDiff ℝ 2 (H i))
    (hHom : ∀ i (u : Spatial) (t : ℝ), H i (t • u) = t^i * H i u)
    (hSum : ∀ u, P (z+u) = ∑ i ∈ Finset.range N, H i u)
    (hHarm : ∀ x, (spatialHessianMatrix P x).trace = 0)
    {k : ℕ} (hk : k < N) (u : Spatial) : (spatialHessianMatrix (H k) u).trace = 0 := by
  apply coefficient_zero_of_raySum_zero (fun i => (spatialHessianMatrix (H i) u).trace) hk
  intro t _
  have hScale (i : ℕ) : (t*t) * (spatialHessianMatrix (H i) (t • u)).trace =
      t^i * (spatialHessianMatrix (H i) u).trace := by
    simp only [Matrix.trace, Matrix.diag, spatialHessianMatrix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ =>
      hessian_homogeneous_scaled (hC i) i (hHom i) u _ _ t
  have hTraceSum : (spatialHessianMatrix P (z+t • u)).trace =
      ∑ i ∈ Finset.range N, (spatialHessianMatrix (H i) (t • u)).trace := by
    have hMat : spatialHessianMatrix P (z+t • u) =
        ∑ i ∈ Finset.range N, spatialHessianMatrix (H i) (t • u) := by
      ext a b
      simp only [spatialHessianMatrix, hessian_of_translated_sum hC hSum, Matrix.sum_apply,
        ContinuousLinearMap.sum_apply]
    rw [hMat, Matrix.trace_sum]
  simp_rw [← hScale]
  rw [← Finset.mul_sum, ← hTraceSum, hHarm, mul_zero]

private theorem fderiv_euler_nat {P : Spatial → ℝ} (hP : Differentiable ℝ P)
    (n : ℕ) (hHom : ∀ (x : Spatial) (t : ℝ), P (t • x) = t^n * P x) (x : Spatial) :
    fderiv ℝ P x x = (n : ℝ) * P x := by
  simpa only [Int.cast_natCast] using euler_fderiv_of_zpow_homogeneous (hP x)
    (k := (n : ℤ)) (fun t _ => by rw [zpow_natCast]; exact hHom x t)

/-- Euler's equation at the old origin forces the first surviving translated term
to have zero differential in the direction of the translation axis. -/
theorem translated_first_homogeneous_deriv_axis_zero {P : Spatial → ℝ} {z : Spatial}
    {n N : ℕ} {H : ℕ → Spatial → ℝ} (hP : Differentiable ℝ P)
    (hPHom : ∀ (x : Spatial) (t : ℝ), P (t • x) = t^n * P x)
    (hC : ∀ i, ContDiff ℝ 2 (H i))
    (hHom : ∀ i (u : Spatial) (t : ℝ), H i (t • u) = t^i * H i u)
    (hSum : ∀ u, P (z+u) = ∑ i ∈ Finset.range N, H i u)
    {k : ℕ} (hk : k < N) (hk₀ : 0 < k) (hLow : ∀ i < k, H i = 0) (u : Spatial) :
    fderiv ℝ (H k) u z = 0 := by
  apply coefficient_zero_of_raySum_eq_mul
    (fun i => fderiv ℝ (H i) u z) (fun i => ((n : ℝ) - i) * H i u) hk hk₀
    (by simp [hLow (k-1) (by omega)])
  intro t _
  have hDiffTerm (v : Spatial) : t * fderiv ℝ P (z+t • u) v =
      ∑ i ∈ Finset.range N, t^i * fderiv ℝ (H i) u v := by
    rw [fderiv_of_translated_sum hC hSum, ContinuousLinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => fderiv_homogeneous_scaled
      ((hC i).differentiable (by norm_num)) i (hHom i) u v t
  have hEuler := fderiv_euler_nat hP n hPHom (z+t • u)
  rw [map_add, map_smul, smul_eq_mul, hDiffTerm u, hSum] at hEuler
  simp_rw [hHom] at hEuler
  have hEulerH (i : ℕ) := fderiv_euler_nat ((hC i).differentiable (by norm_num))
    i (hHom i) u
  simp_rw [hEulerH] at hEuler
  rw [← hDiffTerm z, eq_sub_of_add_eq hEuler]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem fderiv_at_zero_of_homogeneous {f : Spatial → ℝ}
    (hf : Differentiable ℝ f) (j : ℕ) (hh : ∀ (u : Spatial) (t : ℝ), f (t • u) = t^j * f u)
    (u : Spatial) : fderiv ℝ f 0 u = if j = 1 then f u else 0 := by
  have hOne : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hLeft := (hf (0 : Spatial)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hOne (zero_smul ℝ u).symm
  have hRight := (hasDerivAt_pow j (0 : ℝ)).mul_const (f u)
  have hEq := (hLeft.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (hh u t).symm)).unique hRight
  by_cases hj : j = 1
  · simpa only [hj, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, if_true] using hEq
  · rcases eq_or_ne j 0 with hj₀ | hj₀
    · simpa only [hj₀, Nat.cast_zero, zero_mul, if_neg (by decide : (0 : ℕ) ≠ 1)] using hEq
    · have hn : j-1 ≠ 0 := by omega
      simpa only [if_neg hj, zero_pow hn, mul_zero, zero_mul] using hEq

private theorem homogeneous_higher_derivative_size {f : Spatial → ℝ}
    (hf : ContDiff ℝ 2 f) {j k : ℕ} (hk : 2 ≤ k) (hj : k < j)
    (hh : ∀ (u : Spatial) (t : ℝ), f (t • u) = t^j * f u)
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ v : Spatial, ‖v‖ = 1 → ‖fderiv ℝ f v‖ ≤ M)
    (u : Spatial) (hu : ‖u‖ ≤ 1) : ‖fderiv ℝ f u‖ ≤ M * ‖u‖^k := by
  have hDiff := hf.differentiable (by norm_num)
  by_cases h₀ : u = 0
  · rw [h₀]
    have hz : fderiv ℝ f 0 = 0 := by
      ext v
      simp only [fderiv_at_zero_of_homogeneous hDiff j hh, if_neg (show j ≠ 1 by omega),
        ContinuousLinearMap.zero_apply]
    simp only [hz, norm_zero, zero_pow (show k ≠ 0 by omega), mul_zero, le_refl]
  · have hNorm : 0 < ‖u‖ := norm_pos_iff.mpr h₀
    let v := ‖u‖⁻¹ • u
    have hv : ‖v‖ = 1 := by
      rw [show v = ‖u‖⁻¹ • u from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hNorm.le), inv_mul_cancel₀ hNorm.ne']
    have hRec : ‖u‖ • v = u := by simp only [v, smul_inv_smul₀ hNorm.ne']
    have hScale : ‖u‖ • fderiv ℝ f u = ‖u‖^j • fderiv ℝ f v := by
      ext w
      simpa only [hRec, ContinuousLinearMap.smul_apply, smul_eq_mul] using
        fderiv_homogeneous_scaled hDiff j hh v w ‖u‖
    have hNormScale := congrArg norm hScale
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNorm.le,
      abs_of_nonneg (pow_nonneg hNorm.le j)] at hNormScale
    have hLe : ‖u‖ * ‖fderiv ℝ f u‖ ≤ ‖u‖ * (M * ‖u‖^k) := by
      rw [hNormScale]
      calc
        ‖u‖^j * ‖fderiv ℝ f v‖ ≤ ‖u‖^j * M :=
          mul_le_mul_of_nonneg_left (hBound v hv) (pow_nonneg hNorm.le j)
        _ ≤ ‖u‖^(k+1) * M :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hNorm.le hu (by omega)) hM
        _ = _ := by rw [pow_succ]; ring
    exact le_of_mul_le_mul_left hLe hNorm

private theorem translated_first_homogeneous_remainder {P : Spatial → ℝ} {z : Spatial}
    {N : ℕ} {H : ℕ → Spatial → ℝ}
    (hC : ∀ i, ContDiff ℝ 2 (H i))
    (hHom : ∀ i (u : Spatial) (t : ℝ), H i (t • u) = t^i * H i u)
    (hSum : ∀ u, P (z+u) = ∑ i ∈ Finset.range N, H i u)
    {k : ℕ} (hk : k < N) (hk₂ : 2 ≤ k) (hLow : ∀ i < k, H i = 0) :
    ∃ K ≥ 0, ∀ u : Spatial, ‖u‖ ≤ 1 →
      ‖fderiv ℝ P (z+u) - fderiv ℝ (H k) u‖ ≤ K * ‖u‖^k := by
  have hMajorant (i : ℕ) : ∃ M ≥ 0, ∀ v : Spatial, ‖v‖ = 1 → ‖fderiv ℝ (H i) v‖ ≤ M := by
    let g (v : Spatial) := ‖fderiv ℝ (H i) v‖
    have hCont : Continuous g := ((hC i).fderiv_right
      (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).continuous.norm
    have hNonempty : (Metric.sphere (0 : Spatial) 1).Nonempty :=
      ⟨(EuclideanSpace.basisFun (Fin 3) ℝ) 0, by
        rw [Metric.mem_sphere, dist_zero_right, OrthonormalBasis.norm_eq_one]⟩
    obtain ⟨v, _, hv⟩ := (isCompact_sphere (0 : Spatial) 1).exists_isMaxOn hNonempty hCont.continuousOn
    exact ⟨g v, norm_nonneg _, fun w hw => hv (by simpa only [Metric.mem_sphere, dist_zero_right] using hw)⟩
  choose M hM hMBound using hMajorant
  let R := (Finset.range N).erase k
  have hk' : k ∈ Finset.range N := Finset.mem_range.mpr hk
  refine ⟨∑ i ∈ R, M i, Finset.sum_nonneg (fun i _ => hM i), ?_⟩
  intro u hu
  have hDiffSum := fderiv_of_translated_sum hC hSum u
  rw [← Finset.sum_erase_add _ _ hk'] at hDiffSum
  rw [hDiffSum, add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ R, ‖fderiv ℝ (H i) u‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ R, M i * ‖u‖^k := by
      apply Finset.sum_le_sum
      intro i hi
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      rcases lt_or_gt_of_ne hne with hl | hl
      · have hZero : fderiv ℝ (H i) u = 0 := by rw [hLow i hl]; simp
        rw [hZero, norm_zero]
        exact mul_nonneg (hM i) (pow_nonneg (norm_nonneg u) _)
      · exact homogeneous_higher_derivative_size (hC i) hk₂ hl (hHom i) (hM i) (hMBound i) u hu
    _ = _ := (Finset.sum_mul ..).symm

theorem diagonal_tensor_smul {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ) (x : Spatial) (t : ℝ) :
    A (fun _ => t • x) = t^n * A (fun _ => x) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    A.toMultilinearMap.map_smul_univ (fun _ => t) (fun _ => x)

/-- The first nonzero homogeneous term at a singular point of a harmonic
diagonal tensor has order at least two and controls its translated first jet. -/
theorem translated_harmonic_tensor_first_jet {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ) (z : Spatial)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0)
    (hz₀ : A (fun _ => z) = 0)
    (hz₁ : fderiv ℝ (fun x : Spatial => A (fun _ => x)) z = 0) :
    ∃ (k : ℕ) (H : Spatial → ℝ) (K : ℝ),
      2 ≤ k ∧ 0 ≤ K ∧ ContDiff ℝ 2 H ∧ H ≠ 0 ∧
      (∀ (u : Spatial) (t : ℝ), H (t • u) = t^k * H u) ∧
      (∀ u, fderiv ℝ H u u = (k : ℝ) * H u) ∧
      (∀ u, (spatialHessianMatrix H u).trace = 0) ∧
      (∀ u, fderiv ℝ H u z = 0) ∧
      (∀ u : Spatial, ‖u‖ ≤ 1 →
        ‖fderiv ℝ (fun x : Spatial => A (fun _ => x)) (z+u) - fderiv ℝ H u‖ ≤ K * ‖u‖^k) := by
  classical
  let P (x : Spatial) := A (fun _ => x)
  have hP : ContDiff ℝ 2 P := A.contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))
  have hPHom (x : Spatial) (t : ℝ) : P (t • x) = t^n * P x := diagonal_tensor_smul A x t
  obtain ⟨H, hC, hHom, hSum'⟩ := translated_tensor_has_homogeneous_expansion A z
  have hSum (u : Spatial) : P (z+u) = ∑ i ∈ Finset.range (n+1), H i u := hSum' u
  have hExists : ∃ k, k < n+1 ∧ H k ≠ 0 := by
    by_contra! h
    apply hNonzero
    ext x
    have hVal := hSum (x-z)
    rw [show z + (x-z) = x by abel] at hVal
    change P x = 0
    rw [hVal]
    exact Finset.sum_eq_zero (fun i hi => by
      rw [h i (Finset.mem_range.mp hi), Pi.zero_apply])
  let k := Nat.find hExists
  have hk : k < n+1 := (Nat.find_spec hExists).1
  have hkNe : H k ≠ 0 := (Nat.find_spec hExists).2
  have hLow (i : ℕ) (hi : i < k) : H i = 0 := by
    by_contra h
    exact (Nat.find_min hExists hi) ⟨hi.trans hk, h⟩
  have hDegreeZero : H 0 = 0 := by
    have hConst := hSum 0
    change A (fun _ => z+0) = _ at hConst
    rw [add_zero, hz₀, Finset.sum_eq_single 0] at hConst
    · ext u
      have h0 : H 0 (0 : Spatial) = H 0 u := by simpa only [zero_smul, pow_zero, one_mul] using hHom 0 u 0
      exact h0.symm.trans hConst.symm
    · intro i _ hi
      simpa only [zero_smul, zero_pow hi, zero_mul] using hHom i (0 : Spatial) 0
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  have hDegreeOne (h₁ : 1 < n+1) : H 1 = 0 := by
    ext u
    have hZ : fderiv ℝ P z = 0 := hz₁
    have h := congrArg (fun D : Spatial →L[ℝ] ℝ => D u) (fderiv_of_translated_sum hC hSum 0)
    simp only [add_zero, hZ, ContinuousLinearMap.zero_apply, ContinuousLinearMap.sum_apply] at h
    have hAux (i : ℕ) : fderiv ℝ (H i) 0 u = if i = 1 then H i u else 0 :=
      fderiv_at_zero_of_homogeneous ((hC i).differentiable (by norm_num)) i (hHom i) u
    simp only [hAux, Finset.sum_ite_eq', Finset.mem_range, h₁, if_true] at h
    exact h.symm
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have hCases : k = 0 ∨ k = 1 := by omega
    rcases hCases with h | h
    · rw [h] at hkNe
      exact hkNe hDegreeZero
    · rw [h] at hkNe
      exact hkNe (hDegreeOne (by omega))
  obtain ⟨K, hK, hRem⟩ := translated_first_homogeneous_remainder hC hHom hSum hk hk₂ hLow
  refine ⟨k, H k, K, hk₂, hK, hC k, hkNe, hHom k, ?_, ?_, ?_, hRem⟩
  · exact fderiv_euler_nat ((hC k).differentiable (by norm_num)) k (hHom k)
  · exact translated_homogeneous_hessian_trace_zero hC hHom hSum hHarm hk
  · exact translated_first_homogeneous_deriv_axis_zero (hP.differentiable (by norm_num))
      hPHom hC hHom hSum hk (by omega) hLow

end Isomerization
