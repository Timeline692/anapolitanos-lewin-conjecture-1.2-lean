import Isomerization.NegativeAxisFrameLift
import Isomerization.SpatialSO3Topology
import Isomerization.TraceOrbitCritical

open Set
open scoped Matrix

noncomputable section
namespace Isomerization.SpatialSO3

/-- The diagonal quadratic form on a unit direction for an axial quadrupole. -/
def axialQuadrupoleForm (a b c : ℝ) (x : Spatial) : ℝ :=
  a * (x 0)^2 + b * (x 1)^2 + c * (x 2)^2

private theorem continuous_axialQuadrupoleForm (a b c : ℝ) :
    Continuous (axialQuadrupoleForm a b c) := by
  have hCoord (i : Fin 3) : Continuous (fun x : Spatial => x i) := PiLp.continuous_apply 2 _ i
  exact ((continuous_const.mul ((hCoord 0).pow 2)).add
    (continuous_const.mul ((hCoord 1).pow 2))).add (continuous_const.mul ((hCoord 2).pow 2))

private theorem spatial_norm_sq (x : Spatial) :
    ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private def circleInPlane (z : Circle) : Spatial := WithLp.toLp 2 ![z.val.re, z.val.im, 0]

private def circleInSphere (z : Circle) : UnitSpatialSphere := ⟨circleInPlane z, by
  rw [Metric.mem_sphere, dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  have hz : z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe z
  simpa [spatial_norm_sq, circleInPlane] using hz⟩

private theorem continuous_circleInSphere : Continuous circleInSphere := by
  have hRe : Continuous (fun z : Circle => z.val.re) := Complex.continuous_re.comp continuous_subtype_val
  have hIm : Continuous (fun z : Circle => z.val.im) := Complex.continuous_im.comp continuous_subtype_val
  have hVec : Continuous (fun z : Circle => ![z.val.re, z.val.im, 0]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [hRe, hIm]
    exact continuous_const
  exact ((PiLp.continuous_toLp 2 _).comp hVec).subtype_mk _

private theorem isPathConnected_planarDirections :
    IsPathConnected {x : UnitSpatialSphere | x.val 2 = 0} := by
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ ℂ by rw [Complex.finrank_real_complex]; decide)
  letI : PathConnectedSpace Circle := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hRank (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 1))
  have hImage : circleInSphere '' (univ : Set Circle) = {x : UnitSpatialSphere | x.val 2 = 0} := by
    ext x
    constructor
    · rintro ⟨z, _, rfl⟩
      rfl
    · intro hx
      let z : ℂ := ⟨x.val 0, x.val 1⟩
      have hxNorm : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.property
      have hSq := spatial_norm_sq x.val
      change x.val 2 = 0 at hx
      rw [hxNorm, hx, zero_pow two_ne_zero, add_zero] at hSq
      have hz : ‖z‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [← Complex.normSq_eq_norm_sq]
        simpa [z, Complex.normSq_apply, pow_two] using hSq.symm
      let u : Circle := ⟨z, by
        change z ∈ Metric.sphere (0 : ℂ) 1
        rwa [Metric.mem_sphere, dist_zero_right]⟩
      refine ⟨u, mem_univ _, Subtype.ext ?_⟩
      ext i
      change (circleInPlane u) i = x.val i
      fin_cases i <;> simp [circleInPlane, u, z, hx]
  exact hImage ▸ (isPathConnected_univ : IsPathConnected (univ : Set Circle)).image continuous_circleInSphere

private def squeezePositiveAxis (v : UnitSpatialSphere) (t : unitInterval) : Spatial :=
  WithLp.toLp 2 ![v.val 0, v.val 1, t.val * v.val 2]

private theorem continuous_squeezePositiveAxis (v : UnitSpatialSphere) : Continuous (squeezePositiveAxis v) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hLast : Continuous (fun t : unitInterval => t.val * v.val 2) :=
    continuous_subtype_val.mul continuous_const
  fin_cases i <;> simp [hLast] <;> exact continuous_const

private theorem squeezePositiveAxis_negative {a b c : ℝ} (hc : 0 ≤ c) {v : UnitSpatialSphere}
    (hv : axialQuadrupoleForm a b c v.val < 0) (t : unitInterval) :
    axialQuadrupoleForm a b c (squeezePositiveAxis v t) < 0 := by
  apply lt_of_le_of_lt ?_ hv
  have ht : t.val ^ 2 ≤ 1 := by
    have ht' : t.val ^ 2 ≤ (1 : ℝ)^2 := (sq_le_sq₀ t.property.1 zero_le_one).mpr t.property.2
    simpa only [one_pow] using ht'
  change a * (v.val 0)^2 + b * (v.val 1)^2 + c * (t.val * v.val 2)^2 ≤
    a * (v.val 0)^2 + b * (v.val 1)^2 + c * (v.val 2)^2
  rw [mul_pow]
  have hBound := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (sq_nonneg (v.val 2))) hc
  rw [one_mul] at hBound
  exact add_le_add_left hBound _

private theorem squeezePositiveAxis_ne_zero {a b c : ℝ} (hc : 0 ≤ c) {v : UnitSpatialSphere}
    (hv : axialQuadrupoleForm a b c v.val < 0) (t : unitInterval) : squeezePositiveAxis v t ≠ 0 := by
  intro heq
  have h := squeezePositiveAxis_negative hc hv t
  simp [heq, axialQuadrupoleForm] at h

private def normalizeSqueezedAxis {a b c : ℝ} (hc : 0 ≤ c) {v : UnitSpatialSphere}
    (hv : axialQuadrupoleForm a b c v.val < 0) (t : unitInterval) : UnitSpatialSphere :=
  let x := squeezePositiveAxis v t
  ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (squeezePositiveAxis_ne_zero hc hv t))⟩

private theorem continuous_normalizeSqueezedAxis {a b c : ℝ} (hc : 0 ≤ c) {v : UnitSpatialSphere}
    (hv : axialQuadrupoleForm a b c v.val < 0) : Continuous (normalizeSqueezedAxis hc hv) := by
  have hX := continuous_squeezePositiveAxis v
  exact ((hX.norm.inv₀ (fun t => norm_ne_zero_iff.mpr (squeezePositiveAxis_ne_zero hc hv t))).smul
    hX).subtype_mk _

private theorem normalizeSqueezedAxis_negative {a b c : ℝ} (hc : 0 ≤ c) {v : UnitSpatialSphere}
    (hv : axialQuadrupoleForm a b c v.val < 0) (t : unitInterval) :
    axialQuadrupoleForm a b c (normalizeSqueezedAxis hc hv t).val < 0 := by
  let x := squeezePositiveAxis v t
  have hScale (r : ℝ) : axialQuadrupoleForm a b c (r • x) = r^2 * axialQuadrupoleForm a b c x := by
    simp only [axialQuadrupoleForm, PiLp.smul_apply, smul_eq_mul]
    ring
  change axialQuadrupoleForm a b c (‖x‖⁻¹ • x) < 0
  rw [hScale]
  exact mul_neg_of_pos_of_neg
    (pow_pos (inv_pos.mpr (norm_pos_iff.mpr (squeezePositiveAxis_ne_zero hc hv t))) 2)
    (squeezePositiveAxis_negative hc hv t)

private theorem joinedIn_axialQuadrupolePlane {a b c : ℝ} (hc : 0 ≤ c) {v : UnitSpatialSphere}
    (hv : axialQuadrupoleForm a b c v.val < 0) :
    ∃ w : UnitSpatialSphere, w.val 2 = 0 ∧
      JoinedIn {x : UnitSpatialSphere | axialQuadrupoleForm a b c x.val < 0} v w := by
  have hStart : (normalizeSqueezedAxis hc hv 0).val 2 = 0 := by
    simp [normalizeSqueezedAxis, squeezePositiveAxis, PiLp.smul_apply]
  have hEnd : normalizeSqueezedAxis hc hv 1 = v := by
    have hEq : squeezePositiveAxis v 1 = v.val := by
      ext i
      change (squeezePositiveAxis v 1) i = v.val i
      fin_cases i <;> simp [squeezePositiveAxis]
    have hNorm : ‖v.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using v.property
    apply Subtype.ext
    simp [normalizeSqueezedAxis, hEq, hNorm]
  refine ⟨normalizeSqueezedAxis hc hv 0, hStart, JoinedIn.symm ?_⟩
  exact ⟨{ toFun := normalizeSqueezedAxis hc hv
           continuous_toFun := continuous_normalizeSqueezedAxis hc hv
           source' := rfl
           target' := hEnd }, normalizeSqueezedAxis_negative hc hv⟩

/-- A unit direction with negative diagonal quadratic form can be joined to
the circle in the negative plane by shrinking its third coordinate. -/
theorem isPathConnected_axialQuadrupoleDirections {a b c : ℝ}
    (ha : a < 0) (hb : b < 0) (hc : 0 ≤ c) :
    IsPathConnected {x : UnitSpatialSphere | axialQuadrupoleForm a b c x.val < 0} := by
  let P : Set UnitSpatialSphere := {x | x.val 2 = 0}
  let D : Set UnitSpatialSphere := {x | axialQuadrupoleForm a b c x.val < 0}
  have hP : IsPathConnected P := isPathConnected_planarDirections
  have hSubset : P ⊆ D := by
    intro x hx
    change x.val 2 = 0 at hx
    change axialQuadrupoleForm a b c x.val < 0
    rw [axialQuadrupoleForm, hx, zero_pow two_ne_zero, mul_zero, add_zero]
    by_cases h0 : x.val 0 = 0
    · have h1 : x.val 1 ≠ 0 := by
        intro h1
        have hNorm : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.property
        have hSq := spatial_norm_sq x.val
        simp [hNorm, h0, h1, hx] at hSq
      simpa [h0] using mul_neg_of_neg_of_pos hb (sq_pos_of_ne_zero h1)
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos ha (sq_pos_of_ne_zero h0))
        (mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _))
  refine isPathConnected_iff.mpr ⟨(isPathConnected_iff.mp hP).1.mono hSubset, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, hxu⟩ := joinedIn_axialQuadrupolePlane hc hx
  obtain ⟨v, hv, hyv⟩ := joinedIn_axialQuadrupolePlane hc hy
  exact hxu.trans (((hP.joinedIn u hu v hv).mono hSubset).trans hyv.symm)

/-- The attractive direction set lifts to a path-connected set of labelled
frames for an axial quadrupole. -/
theorem isPathConnected_axialQuadrupoleFrames (u : UnitSpatialSphere) {a b c : ℝ}
    (ha : a < 0) (hb : b < 0) (hc : 0 ≤ c) :
    IsPathConnected {A : SpatialSO3 | axialQuadrupoleForm a b c (axis u A).val < 0} := by
  exact isPathConnected_preimage_of_openProjection (continuous_axis u) (isOpenMap_axis u)
    (isOpen_lt ((continuous_axialQuadrupoleForm a b c).comp continuous_subtype_val) continuous_const)
    (isPathConnected_axialQuadrupoleDirections ha hb hc)
    (fun x _ => (isPathConnected_axis_fibre u x).isConnected)

private theorem axis_third_coordinate (A : SpatialSO3) (i : Fin 3) :
    (axis thirdAxis A).val i = A.val i 2 := by
  change WithLp.ofLp (A.val.toEuclideanLin (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) i = A.val i 2
  rw [Matrix.ofLp_toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single_one]
  rfl

/-- The axial moment with repeated first two eigenvalues couples only to the
image of its third principal axis when the saddle matrix is traceless. -/
theorem traceOrbit_axialQuadrupole (a b c d e : ℝ) (hTrace : a + b + c = 0) (A : SpatialSO3) :
    traceOrbit (Matrix.diagonal ![a, b, c]) (Matrix.diagonal ![d, d, e]) A =
      axialQuadrupoleForm ((e - d) * a) ((e - d) * b) ((e - d) * c) (axis thirdAxis A).val := by
  have hOrth := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  have hRow (i : Fin 3) : (A.val i 0)^2 + (A.val i 1)^2 + (A.val i 2)^2 = 1 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) hOrth
    simpa [Matrix.mul_apply, Fin.sum_univ_three, pow_two] using h
  simp [traceOrbit, axialQuadrupoleForm, axis_third_coordinate, Matrix.trace_fin_three,
    Matrix.mul_apply, Fin.sum_univ_three]
  linear_combination d * a * hRow 0 + d * b * hRow 1 + d * c * hRow 2 + d * hTrace

/-- The diagonal trace interaction with an axial quadrupole has a connected
strict negative fibre when the signed first two coefficients are negative. -/
theorem isPathConnected_axialQuadrupoleTraceFibre {a b c d e : ℝ} (hTrace : a + b + c = 0)
    (ha : (e - d) * a < 0) (hb : (e - d) * b < 0) (hc : 0 ≤ (e - d) * c) :
    IsPathConnected {A | traceOrbit (Matrix.diagonal ![a, b, c]) (Matrix.diagonal ![d, d, e]) A < 0} := by
  simp only [traceOrbit_axialQuadrupole a b c d e hTrace]
  exact isPathConnected_axialQuadrupoleFrames thirdAxis ha hb hc

end Isomerization.SpatialSO3
