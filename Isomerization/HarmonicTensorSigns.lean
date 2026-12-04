import Isomerization.HarmonicSingularDirections

open Filter Set
open scoped Topology Matrix BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

private theorem second_deriv_nonneg_of_global_minimum {g : ℝ → ℝ} {d : ℝ}
    (hDiff : Differentiable ℝ g) (hMin : ∀ t, g 0 ≤ g t) (hDeriv : HasDerivAt (deriv g) d 0) :
    0 ≤ d := by
  by_contra! hd
  have hZero := (show IsLocalMin g 0 from Eventually.of_forall hMin).deriv_eq_zero
  have hSlope : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * deriv g t < 0 := by
    simpa only [mem_Iio, zero_add, hZero, sub_zero, smul_eq_mul] using
      hDeriv.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd)
  obtain ⟨u, hu, hNeg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hSlope
  let t := u / 2
  have ht : 0 < t := half_pos hu
  have htu : t < u := half_lt_self hu
  obtain ⟨c, hc, hMean⟩ := exists_deriv_eq_slope g ht hDiff.continuous.continuousOn hDiff.differentiableOn
  have hSign : deriv g c < 0 := lt_of_not_ge fun h =>
    (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hc.1.le) h)) (hNeg ⟨hc.1, hc.2.trans htu⟩)
  rw [hMean] at hSign
  exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr (hMin t)) (sub_nonneg.mpr ht.le))) hSign

private theorem harmonic_homogeneous_not_strictly_positive_on_sphere {G : Spatial → ℝ}
    {n : ℕ} (hn : 0 < n) (hC : ContDiff ℝ 2 G)
    (hHom : ∀ (u : Spatial) (t : ℝ), 0 < t → G (t • u) = t^n * G u)
    (hHarm : ∀ x, (spatialHessianMatrix G x).trace = 0)
    (hPos : ∀ z : UnitSpatialSphere, 0 < G z.val) : False := by
  have hDiff : Differentiable ℝ G := hC.differentiable (by norm_num)
  have hDiff' := (hC.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
  have hEuler (x : Spatial) : fderiv ℝ G x x = (n : ℝ) * G x := by
    simpa only [Int.cast_natCast] using euler_fderiv_of_zpow_homogeneous (hDiff x)
      (k := (n : ℤ)) (fun t ht => by rw [zpow_natCast]; exact hHom x t ht)
  letI : CompactSpace UnitSpatialSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨z, _, hMin⟩ := isCompact_univ.exists_isMinOn
    ⟨SpatialSO3.thirdAxis, mem_univ _⟩ (hC.continuous.comp continuous_subtype_val).continuousOn
  have hz : ‖z.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  have hzNe : z.val ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  let H := fderiv ℝ (fderiv ℝ G) z.val
  have hRadial : 0 ≤ H z.val z.val := by
    change 0 ≤ fderiv ℝ (fderiv ℝ G) z.val z.val z.val
    rw [radial_hessian_of_euler hzNe (hDiff _) (hDiff' _) (fun x _ => hEuler x), hEuler]
    have hcast : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (sub_nonneg.mpr hcast)
      (mul_nonneg (zero_le_one.trans hcast) (hPos z).le)
  have hTangent (v : Spatial) (hv : ⟪z.val, v⟫_ℝ = 0) (hv₀ : v ≠ 0) : 0 < H v v := by
    let γ := normalizedTangentArc z.val v
    let g := fun t => G (γ t)
    have hγ₀ : γ 0 = z.val := normalizedTangentArc_zero hz
    have hg (t : ℝ) : g 0 ≤ g t := by
      have hSphere : γ t ∈ Metric.sphere (0 : Spatial) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact norm_normalizedTangentArc hz hv t
      change G (γ 0) ≤ G (γ t)
      rw [hγ₀]
      exact hMin (mem_univ (⟨γ t, hSphere⟩ : UnitSpatialSphere))
    have hgDiff : Differentiable ℝ g := fun t => (hDiff (γ t)).comp t
      (differentiable_normalizedTangentArc hz hv t)
    have hSecond : HasDerivAt (deriv g) (H v v - (n : ℝ) * G z.val * ‖v‖ ^ 2) 0 :=
      hasDerivAt_deriv_normalizedTangentArc_of_euler hz hv (fun y _ => hC.contDiffAt) (hEuler z.val)
    have hN : 0 < (n : ℝ) := by exact_mod_cast hn
    exact (mul_pos (mul_pos hN (hPos z)) (pow_pos (norm_pos_iff.mpr hv₀) _)).trans_le
      (sub_nonneg.mp (second_deriv_nonneg_of_global_minimum hgDiff hg hSecond))
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  obtain ⟨U, hu⟩ := SpatialSO3.axis_surjective SpatialSO3.thirdAxis z
  let w := e.map (SpatialSO3.toIsometry U)
  have hw₂ : w 2 = z.val := by
    change SpatialSO3.toIsometry U (e 2) = _
    rw [show e 2 = EuclideanSpace.single (2 : Fin 3) 1 from EuclideanSpace.basisFun_apply (Fin 3) ℝ 2]
    exact congrArg Subtype.val hu
  have hPerp (i : Fin 3) (hi : i ≠ 2) : ⟪z.val, w i⟫_ℝ = 0 := by
    rw [← hw₂]
    exact w.orthonormal.inner_eq_zero hi.symm
  have hTrace := hessian_trace_orthonormalBasis G z.val w
  rw [Fin.sum_univ_three, hw₂, hHarm] at hTrace
  have h₀ := hTangent (w 0) (hPerp 0 (by decide)) (w.toBasis.ne_zero 0)
  have h₁ := hTangent (w 1) (hPerp 1 (by decide)) (w.toBasis.ne_zero 1)
  change H (w 0) (w 0) + H (w 1) (w 1) + H z.val z.val = 0 at hTrace
  linarith

private theorem hessian_trace_rotated (G : Spatial → ℝ) (hC : ContDiff ℝ 2 G)
    (U : SpatialSO3) (x : Spatial) :
    (spatialHessianMatrix (fun y => G (SpatialSO3.toIsometry U y)) x).trace =
      (spatialHessianMatrix G (SpatialSO3.toIsometry U x)).trace := by
  let V := (SpatialSO3.toIsometry U).toLinearIsometry.toContinuousLinearMap
  have hDiff : Differentiable ℝ G := hC.differentiable (by norm_num)
  have hDiff' := (hC.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
  have hF (y : Spatial) : fderiv ℝ (fun p => G (V p)) y = (fderiv ℝ G (V y)).comp V :=
    ((hDiff (V y)).hasFDerivAt.comp y V.hasFDerivAt).fderiv
  have hAt := (hDiff' (V x)).hasFDerivAt.comp x V.hasFDerivAt
  let L := (ContinuousLinearMap.compL ℝ Spatial Spatial ℝ).flip V
  have hComp := L.hasFDerivAt.comp x hAt
  have hDeriv : HasFDerivAt (fderiv ℝ (fun p => G (V p)))
      (L.comp ((fderiv ℝ (fderiv ℝ G) (V x)).comp V)) x :=
    hComp.congr_of_eventuallyEq (Eventually.of_forall fun y => by
      simpa only [L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using hF y)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : (∑ i, fderiv ℝ (fderiv ℝ G) (V x) (V (e i)) (V (e i))) =
      (spatialHessianMatrix G (V x)).trace :=
    hessian_trace_orthonormalBasis G (V x) (e.map (SpatialSO3.toIsometry U))
  change (spatialHessianMatrix (fun y => G (V y)) x).trace = _
  simp only [Matrix.trace, Matrix.diag, spatialHessianMatrix, hDeriv.fderiv,
    ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  exact he

private theorem hessian_trace_finset_sum {ι : Type*} (s : Finset ι) (G : ι → Spatial → ℝ)
    (hC : ∀ i ∈ s, ContDiff ℝ 2 (G i)) (x : Spatial) :
    (spatialHessianMatrix (fun y => ∑ i ∈ s, G i y) x).trace =
      ∑ i ∈ s, (spatialHessianMatrix (G i) x).trace := by
  have hF : fderiv ℝ (fun y => ∑ i ∈ s, G i y) = fun y => ∑ i ∈ s, fderiv ℝ (G i) y := by
    funext y
    exact fderiv_fun_sum fun i hi => (hC i hi).differentiable (by norm_num) y
  have hM : spatialHessianMatrix (fun y => ∑ i ∈ s, G i y) x =
      ∑ i ∈ s, spatialHessianMatrix (G i) x := by
    ext a b
    simp only [spatialHessianMatrix, hF, Matrix.sum_apply]
    rw [fderiv_fun_sum (fun i hi =>
      ((hC i hi).fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl x)]
    simp only [ContinuousLinearMap.sum_apply]
  rw [hM, Matrix.trace_sum]

private theorem hessian_trace_add {f g : Spatial → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : Spatial) :
    (spatialHessianMatrix (fun y => f y + g y) x).trace =
      (spatialHessianMatrix f x).trace + (spatialHessianMatrix g x).trace := by
  have hF : fderiv ℝ (fun y => f y + g y) = fun y => fderiv ℝ f y + fderiv ℝ g y := by
    funext y
    exact fderiv_add ((hf.differentiable (by norm_num)) y) ((hg.differentiable (by norm_num)) y)
  have hM : spatialHessianMatrix (fun y => f y + g y) x =
      spatialHessianMatrix f x + spatialHessianMatrix g x := by
    ext a b
    simp only [spatialHessianMatrix, hF, Matrix.add_apply]
    rw [fderiv_fun_add ((hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl x)
      ((hg.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl x)]
    simp only [ContinuousLinearMap.add_apply]
  rw [hM, Matrix.trace_add]

/-- A nonzero harmonic diagonal tensor of positive degree takes a negative
value on the sphere. Finitely many rotated copies would otherwise give a
strictly positive harmonic homogeneous polynomial on the sphere. -/
theorem harmonic_tensor_exists_negative_direction {n : ℕ} (hn : 0 < n)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0) :
    ∃ z : UnitSpatialSphere, A (fun _ => z.val) < 0 := by
  classical
  by_contra! hNonneg
  let P (x : Spatial) := A (fun _ => x)
  have hP : ContDiff ℝ 2 P := A.contDiff.comp (contDiff_pi.mpr (fun _ => contDiff_id))
  have hP₀ : P 0 = 0 := by
    simpa only [zero_smul, zero_pow hn.ne', zero_mul] using diagonal_tensor_smul A 0 0
  have hPosNonzero : ∃ z : UnitSpatialSphere, 0 < P z.val := by
    obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
      by_contra! h
      exact hNonzero (funext h)
    have hx₀ : x ≠ 0 := fun h => hx (h ▸ hP₀)
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by rw [show u = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    let z : UnitSpatialSphere := ⟨u, by rwa [Metric.mem_sphere, dist_zero_right]⟩
    have hz : P z.val ≠ 0 := by
      change P (‖x‖⁻¹ • x) ≠ 0
      rw [show P (‖x‖⁻¹ • x) = (‖x‖⁻¹)^n * P x from diagonal_tensor_smul A x _]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hx₀))) hx
    exact ⟨z, lt_of_le_of_ne (hNonneg z) hz.symm⟩
  have hGlob (x : Spatial) : 0 ≤ P x := by
    by_cases h : x = 0
    · rw [h, hP₀]
    · let u := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := by rw [show u = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
      have hRec : ‖x‖ • u = x := by simp only [u, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]
      rw [← hRec, show P (‖x‖ • u) = ‖x‖^n * P u from diagonal_tensor_smul A u _]
      exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (hNonneg ⟨u, by rwa [Metric.mem_sphere, dist_zero_right]⟩)
  let Z := {z : UnitSpatialSphere | P z.val = 0}
  have hZ : Z.Finite := (finite_harmonic_tensor_spherical_singular_directions A hNonzero hHarm).subset (by
    intro z hz
    exact ⟨hz, (show IsLocalMin P z.val from Eventually.of_forall fun x => by
      rw [show P z.val = 0 from hz]; exact hGlob x).fderiv_eq_zero⟩)
  obtain ⟨v, hv⟩ := hPosNonzero
  choose rot hRot using fun z : UnitSpatialSphere => SpatialSO3.axis_surjective z v
  let f (z : UnitSpatialSphere) (x : Spatial) := P (SpatialSO3.toIsometry (rot z) x)
  let G (x : Spatial) := P x + ∑ z ∈ hZ.toFinset, f z x
  have hf (z : UnitSpatialSphere) : ContDiff ℝ 2 (f z) := hP.comp
    ((SpatialSO3.toIsometry (rot z)).toLinearIsometry.toContinuousLinearMap.contDiff)
  have hG : ContDiff ℝ 2 G := hP.add (ContDiff.sum fun z _ => hf z)
  have hGHom (x : Spatial) (t : ℝ) (_ : 0 < t) : G (t • x) = t^n * G x := by
    simp only [G, f, map_smul, show ∀ u, P (t • u) = t^n * P u from fun u => diagonal_tensor_smul A u t,
      mul_add, Finset.mul_sum]
  have hGHarm (x : Spatial) : (spatialHessianMatrix G x).trace = 0 := by
    rw [show G = fun x => P x + ∑ z ∈ hZ.toFinset, f z x from rfl,
      hessian_trace_add hP (ContDiff.sum fun z _ => hf z),
      hessian_trace_finset_sum hZ.toFinset f (fun z _ => hf z)]
    have hPHarm (u : Spatial) : (spatialHessianMatrix P u).trace = 0 := hHarm u
    simp only [f, hessian_trace_rotated _ hP, hPHarm, Finset.sum_const_zero, add_zero]
  have hGPos (z : UnitSpatialSphere) : 0 < G z.val := by
    have hSum : 0 ≤ ∑ p ∈ hZ.toFinset, f p z.val := Finset.sum_nonneg fun p _ => hGlob _
    rcases (hNonneg z).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg h hSum
    · have hSelf : f z z.val = P v.val := congrArg P (congrArg Subtype.val (hRot z))
      have hz : z ∈ hZ.toFinset := (Set.Finite.mem_toFinset hZ).mpr h.symm
      have hSummand := Finset.single_le_sum (f := fun p => f p z.val) (fun p _ => hGlob _) hz
      change f z z.val ≤ ∑ p ∈ hZ.toFinset, f p z.val at hSummand
      rw [hSelf] at hSummand
      exact add_pos_of_nonneg_of_pos (hGlob z.val) (hv.trans_le hSummand)
  exact harmonic_homogeneous_not_strictly_positive_on_sphere hn hG hGHom hGHarm hGPos

/-- A positive-degree nonzero harmonic homogeneous polynomial assumes both
signs on the sphere. -/
theorem harmonic_tensor_exists_signed_directions {n : ℕ} (hn : 0 < n)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0) :
    ∃ yn yp : UnitSpatialSphere, A (fun _ => yn.val) < 0 ∧ 0 < A (fun _ => yp.val) := by
  obtain ⟨yn, hyn⟩ := harmonic_tensor_exists_negative_direction hn A hNonzero hHarm
  let P (x : Spatial) := A (fun _ => x)
  have hn₀ : (fun x : Spatial => (-A) (fun _ => x)) ≠ 0 := by
    intro h
    apply hNonzero
    ext x
    have h' := congrFun h x
    simpa only [ContinuousMultilinearMap.neg_apply, Pi.zero_apply, neg_eq_zero] using h'
  have hnHarm (x : Spatial) :
      (spatialHessianMatrix (fun y : Spatial => (-A) (fun _ => y)) x).trace = 0 := by
    change (spatialHessianMatrix (fun y => -P y) x).trace = _
    have hM : spatialHessianMatrix (fun y => -P y) x = -spatialHessianMatrix P x := by
      have hD : fderiv ℝ (fun y => -P y) = fun y => -fderiv ℝ P y := funext fun _ => fderiv_fun_neg
      ext a b
      simp only [spatialHessianMatrix, hD, fderiv_fun_neg, Matrix.neg_apply,
        ContinuousLinearMap.neg_apply]
    rw [hM, Matrix.trace_neg, show (spatialHessianMatrix P x).trace = 0 from hHarm x, neg_zero]
  obtain ⟨yp, hyp⟩ := harmonic_tensor_exists_negative_direction hn (-A) hn₀ hnHarm
  exact ⟨yn, yp, hyn, neg_lt_zero.mp hyp⟩

namespace SpatialSO3

/-- In arbitrary positive degree, a nonzero harmonic diagonal tensor paired
with a nonzero traceless symmetric quadrupole has a path-connected strict
attraction region of labelled proper rotations. -/
theorem isPathConnected_quadrupoleFrames_exteriorHarmonicTensor {n : ℕ} (hn : 0 < n)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => Spatial) ℝ)
    (hNonzero : (fun x : Spatial => A (fun _ => x)) ≠ 0)
    (hHarm : ∀ x, (spatialHessianMatrix (fun y : Spatial => A (fun _ => y)) x).trace = 0)
    (axis₀ : UnitSpatialSphere) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Qᵀ = Q) (hQt : Q.trace = 0) (hQn : Q ≠ 0) :
    let F := exteriorHomogeneousPotential n (fun x : Spatial => A (fun _ => x))
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField axis₀ (fun z => spatialHessianMatrix F z.val) p.1) Q p.2 < 0} := by
  obtain ⟨yn, yp, hyn, hyp⟩ := harmonic_tensor_exists_signed_directions hn A hNonzero hHarm
  exact isPathConnected_quadrupoleFrames_exteriorHarmonicTensor_of_signs A hNonzero hHarm
    axis₀ Q hQ hQt hQn yn yp hyn hyp

end SpatialSO3
end Isomerization
