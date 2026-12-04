import Isomerization.AngularHarmonicEigenvalue
import Isomerization.AngularRotationFlow
import Isomerization.ExteriorDispersionTrace
import Isomerization.GroundDispersionUniformOnSphere
import Isomerization.GroundExteriorCoulombHarmonic
import Isomerization.GroundHarmonicDispersionField

open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

open SpatialSO3

/-- The sphere Laplacian in the normalization with degree-`l`
eigenvalue `-l*(l+1)`, expressed using the existing rotation flows. -/
def unitDirectionAngularLaplacian (u : UnitSpatialSphere → ℝ) (e : UnitSpatialSphere) : ℝ :=
  3 * ∑ k, quadrupoleAverageWeight k *
    deriv (deriv (fun t => u (axis e (quadrupoleAverageRotation k t)))) 0

theorem unitDirectionAngularLaplacian_restrict (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f)
    (e : UnitSpatialSphere) :
    unitDirectionAngularLaplacian (fun v => f v.val) e =
      (spatialHessianMatrix f e.val).trace - fderiv ℝ (fderiv ℝ f) e.val e.val e.val -
        2 * fderiv ℝ f e.val e.val := by
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  unfold unitDirectionAngularLaplacian
  change 3 * (∑ k, quadrupoleAverageWeight k *
    deriv (deriv (fun t => f (toIsometry (quadrupoleAverageRotation k t) e.val))) 0) = _
  rw [quadrupoleAverage_angularCasimir f hf, he]
  ring

theorem unitDirectionAngularLaplacian_sub_restrict (f g : Spatial → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (e : UnitSpatialSphere) :
    unitDirectionAngularLaplacian (fun v => f v.val - g v.val) e =
      unitDirectionAngularLaplacian (fun v => f v.val) e -
        unitDirectionAngularLaplacian (fun v => g v.val) e := by
  let x := e.val
  have hF := hf.differentiable (by norm_num)
  have hG := hg.differentiable (by norm_num)
  have hDf := (hf.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
  have hDg := (hg.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
  have hFirst : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y :=
    funext fun y => fderiv_sub (hF y) (hG y)
  have hSecond : fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
    rw [hFirst]
    exact fderiv_sub (hDf x) (hDg x)
  have hTrace : (spatialHessianMatrix (fun y => f y - g y) x).trace =
      (spatialHessianMatrix f x).trace - (spatialHessianMatrix g x).trace := by
    simp only [spatialHessianMatrix, Matrix.trace, Matrix.diag, hSecond,
      ContinuousLinearMap.sub_apply, Finset.sum_sub_distrib]
  rw [unitDirectionAngularLaplacian_restrict (fun y => f y - g y) (hf.sub hg),
    unitDirectionAngularLaplacian_restrict f hf, unitDirectionAngularLaplacian_restrict g hg]
  change _ = _
  rw [hTrace, hSecond, hFirst]
  simp only [ContinuousLinearMap.sub_apply]
  ring

local notation "RotationAxes" => (Fin 3 ⊕ Fin 4) × Bool

private theorem contDiff_spatial_rotation_orbit (k : RotationAxes) :
    ContDiff ℝ 2 (fun p : ℝ × Spatial => toIsometry (quadrupoleAverageRotation k p.1) p.2) := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hCoord (j : Fin 3) : ContDiff ℝ 2 (fun p : ℝ × Spatial => p.2 j) :=
    contDiff_pi.mp (E.contDiff.comp contDiff_snd) j
  have hRot (i j : Fin 3) : ContDiff ℝ 2 (fun t : ℝ => (quadrupoleAverageRotation k t).val i j) := by
    rw [← contDiffOn_univ]
    exact AnalyticOnNhd.contDiffOn
      (fun t _ => analyticAt_quadrupoleAverageRotation_entry k i j t) uniqueDiffOn_univ
  have h : ContDiff ℝ 2 (fun p : ℝ × Spatial =>
      (quadrupoleAverageRotation k p.1).val.mulVec (WithLp.ofLp p.2)) := by
    apply contDiff_pi.mpr
    intro i
    have hMul (j : Fin 3) : ContDiff ℝ 2
        (fun p : ℝ × Spatial => (quadrupoleAverageRotation k p.1).val i j * p.2 j) :=
      ((hRot i j).comp contDiff_fst).mul (hCoord j)
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
      ((hMul 0).add (hMul 1)).add (hMul 2)
  exact E.symm.contDiff.comp h

set_option maxHeartbeats 2000000 in
/-- The ambient restriction has continuous first and second left
orbit derivatives on SO(3), with the existing Haar weights. -/
theorem exists_unitDirection_orbitJet (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f)
    (a : UnitSpatialSphere) :
    ∃ du Lu : RotationAxes → SpatialSO3 → ℝ,
      (∀ k, Continuous (du k)) ∧ (∀ k, Continuous (Lu k)) ∧
      (∀ k U, HasDerivAt (fun t => f (axis a (quadrupoleAverageRotation k t * U)).val) (du k U) 0) ∧
      (∀ k U, HasDerivAt (fun t => du k (quadrupoleAverageRotation k t * U)) (Lu k U) 0) ∧
      ∀ U, unitDirectionAngularLaplacian (fun v => f v.val) (axis a U) =
        3 * ∑ k, quadrupoleAverageWeight k * Lu k U := by
  let F (k : RotationAxes) (p : ℝ × Spatial) := f (toIsometry (quadrupoleAverageRotation k p.1) p.2)
  let T (G : ℝ × Spatial → ℝ) (p : ℝ × Spatial) := fderiv ℝ G p (1, 0)
  let x (U : SpatialSO3) : Spatial := (axis a U).val
  have hX : Continuous x := continuous_subtype_val.comp (continuous_axis a)
  have hF (k) : ContDiff ℝ 2 (F k) := hf.comp (contDiff_spatial_rotation_orbit k)
  have hT {q : WithTop ℕ∞} {G : ℝ × Spatial → ℝ} (hG : ContDiff ℝ (q + 1) G) :
      ContDiff ℝ q (T G) := (hG.fderiv_right le_rfl).clm_apply contDiff_const
  have hD (k) : ContDiff ℝ 1 (T (F k)) := hT (by simpa using hF k)
  have hDeriv {G : ℝ × Spatial → ℝ} (hG : Differentiable ℝ G) (t : ℝ) (p : Spatial) :
      HasDerivAt (fun s => G (s, p)) (T G (t, p)) t :=
    (hG (t, p)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t p))
  have hFirst (k) (t : ℝ) (p : Spatial) : HasDerivAt (fun s => F k (s, p)) (T (F k) (t, p)) t :=
    hDeriv ((hF k).differentiable (by norm_num)) t p
  have hSecond (k) (t : ℝ) (p : Spatial) :
      HasDerivAt (fun s => T (F k) (s, p)) (T (T (F k)) (t, p)) t :=
    hDeriv ((hD k).differentiable le_rfl) t p
  let du (k : RotationAxes) (U : SpatialSO3) := T (F k) (0, x U)
  let Lu (k : RotationAxes) (U : SpatialSO3) := T (T (F k)) (0, x U)
  have hValue (k : RotationAxes) (U : SpatialSO3) (t : ℝ) :
      f (axis a (quadrupoleAverageRotation k t * U)).val = F k (t, x U) := by
    rw [axis_mul]
    rfl
  have hOrigin (k : RotationAxes) (U : SpatialSO3) :
      HasDerivAt (fun t => f (axis a (quadrupoleAverageRotation k t * U)).val) (du k U) 0 := by
    simp only [hValue]
    exact hFirst k 0 (x U)
  refine ⟨du, Lu, ?_, ?_, hOrigin, ?_, ?_⟩
  · exact fun k => (hD k).continuous.comp (continuous_const.prodMk hX)
  · exact fun k => (hT (by simpa using hD k : ContDiff ℝ (0 + 1) (T (F k)))).continuous.comp
      (continuous_const.prodMk hX)
  · intro k U
    have hShift : (fun t => du k (quadrupoleAverageRotation k t * U)) =
        (fun t => T (F k) (t, x U)) := by
      funext t
      have hOrbit := hasDerivAt_leftAngularOrbit_of_origin (quadrupoleAverageRotation k)
        (quadrupoleAverageRotation_add k) (fun W => f (axis a W).val) (du k) (hOrigin k) U t
      simp only [hValue] at hOrbit
      exact hOrbit.unique (hFirst k t (x U))
    rw [hShift]
    exact hSecond k 0 (x U)
  · intro U
    unfold unitDirectionAngularLaplacian
    apply congrArg (fun r : ℝ => 3 * r)
    refine Finset.sum_congr rfl fun k _ => congrArg (quadrupoleAverageWeight k * ·) ?_
    change deriv (deriv (fun t => F k (t, x U))) 0 = _
    have hEq : deriv (fun t => F k (t, x U)) = fun t => T (F k) (t, x U) :=
      funext fun t => (hFirst k t (x U)).deriv
    rw [hEq, (hSecond k 0 (x U)).deriv]

section RealHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem quadraticField_euler (Q : Spatial → H) {x : Spatial}
    (hD : DifferentiableAt ℝ Q x) (hHom : ∀ t : ℝ, Q (t • x) = t ^ 2 • Q x) :
    fderiv ℝ Q x x = (2 : ℝ) • Q x := by
  have hRay : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa only [one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hFirst := HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hD.hasFDerivAt hRay (one_smul ℝ x).symm
  have hSecond : HasDerivAt (fun t : ℝ => t ^ 2 • Q x) ((2 : ℝ) • Q x) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).smul_const (Q x))
  exact (hFirst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hHom t).symm)).unique hSecond

private theorem norm_sq_linear_image_le_sum (L : Spatial →L[ℝ] H) (e : UnitSpatialSphere) :
    ‖L e.val‖ ^ 2 ≤ ∑ i, ‖L (dipoleDirectionAxis i)‖ ^ 2 := by
  let w := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  have hExpansion : ∑ i, e.val i • w i = e.val := by
    simpa only [w, EuclideanSpace.basisFun_repr] using w.sum_repr e.val
  have hImage : L e.val = ∑ i, e.val i • L (w i) := by
    simpa only [map_sum, map_smul] using congrArg (fun y : Spatial => L y) hExpansion.symm
  have hTriangle : ‖L e.val‖ ≤ ∑ i, |e.val i| * ‖L (w i)‖ := by
    rw [hImage]
    simpa only [norm_smul, Real.norm_eq_abs] using (norm_sum_le Finset.univ fun i => e.val i • L (w i))
  have hUnit : ∑ i, |e.val i| ^ 2 = 1 := by
    calc
      _ = ‖e.val‖ ^ 2 := by
        simpa only [Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq e.val).symm
      _ = 1 := by rw [he, one_pow]
  calc
    _ ≤ (∑ i, |e.val i| * ‖L (w i)‖) ^ 2 := by
      gcongr
    _ ≤ (∑ i, |e.val i| ^ 2) * ∑ i, ‖L (w i)‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |e.val i|) (fun i => ‖L (w i)‖)
    _ = _ := by rw [hUnit, one_mul]; rfl

/-- The Laplacian of a harmonic quadratic field's squared norm is the
Euclidean derivative sum with the homogeneous radial contribution removed. -/
theorem unitDirectionAngularLaplacian_norm_sq_harmonic_quadratic
    (Q : Spatial → H) (hQ : ContDiff ℝ 2 Q)
    (hHom : ∀ (x : Spatial) (t : ℝ), Q (t • x) = t ^ 2 • Q x)
    (hH : ∀ x, ∑ i, fderiv ℝ (fderiv ℝ Q) x (dipoleDirectionAxis i) (dipoleDirectionAxis i) = 0)
    (e : UnitSpatialSphere) :
    unitDirectionAngularLaplacian (fun v => ‖Q v.val‖ ^ 2) e =
      2 * (∑ i, ‖fderiv ℝ Q e.val (dipoleDirectionAxis i)‖ ^ 2) - 20 * ‖Q e.val‖ ^ 2 := by
  let F (x : Spatial) := ‖Q x‖ ^ 2
  have hF : ContDiff ℝ 2 F := hQ.norm_sq ℝ
  have hD := hF.differentiable (by norm_num)
  have hD' := (hF.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiable le_rfl
  have hEuler (x : Spatial) (_ : x ≠ 0) : fderiv ℝ F x x = 4 * F x := by
    have h := euler_fderiv_of_zpow_homogeneous (k := 4) (hD x) (by
      intro t ht
      dsimp only [F]
      rw [hHom, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
        show (4 : ℤ) = (4 : ℕ) by norm_num, zpow_natCast]
      ring)
    simpa using h
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  have hne : e.val ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
  have hRadial := radial_hessian_of_euler hne (hD _) (hD' _) hEuler e.val
  have hTrace := trace_spatialHessianMatrix_normSq_of_harmonic Q hQ.contDiffOn hne (hH e.val)
  change unitDirectionAngularLaplacian (fun v => F v.val) e = _
  rw [unitDirectionAngularLaplacian_restrict F hF, hRadial, hEuler e.val hne, hTrace]
  dsimp only [F, dipoleDirectionAxis]
  ring

/-- A harmonic degree-five permanent term cancels under the shifted
operator. The tangential derivative sum of dispersion is nonnegative. -/
theorem unitDirectionAngularLaplacian_sub_harmonic_quintic_ge
    (Q : Spatial → H) (hQ : ContDiff ℝ 2 Q)
    (hHom : ∀ (x : Spatial) (t : ℝ), Q (t • x) = t ^ 2 • Q x)
    (hH : ∀ x, ∑ i, fderiv ℝ (fderiv ℝ Q) x (dipoleDirectionAxis i) (dipoleDirectionAxis i) = 0)
    (h₅ : Spatial → ℝ) (h5C : ContDiff ℝ 2 h₅)
    (h5Hom : ∀ (x : Spatial) (t : ℝ), 0 < t → h₅ (t • x) = t ^ (5 : ℕ) * h₅ x)
    (h5Trace : ∀ x, (spatialHessianMatrix h₅ x).trace = 0)
    (e : UnitSpatialSphere) :
    18 * ‖Q e.val‖ ^ 2 ≤
      unitDirectionAngularLaplacian (fun v => ‖Q v.val‖ ^ 2 - h₅ v.val) e +
        30 * (‖Q e.val‖ ^ 2 - h₅ e.val) := by
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  have hne : e.val ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
  have hEigen := quadrupoleAverage_eigenvalue_of_homogeneous_harmonic h₅ h5C h5Hom h5Trace e.val hne
  have h5Lap : unitDirectionAngularLaplacian (fun v => h₅ v.val) e = -30 * h₅ e.val := by
    change 3 * (∑ k, quadrupoleAverageWeight k *
      deriv (deriv (fun t => h₅ (toIsometry (quadrupoleAverageRotation k t) e.val))) 0) = _
    rw [hEigen]
    norm_num
    ring
  have hRadial := norm_sq_linear_image_le_sum (fderiv ℝ Q e.val) e
  rw [quadraticField_euler Q ((hQ.differentiable (by norm_num)) e.val) (hHom e.val),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow] at hRadial
  rw [unitDirectionAngularLaplacian_sub_restrict (fun x => ‖Q x‖ ^ 2) h₅ (hQ.norm_sq ℝ) h5C,
    unitDirectionAngularLaplacian_norm_sq_harmonic_quadratic Q hQ hHom hH, h5Lap]
  linarith only [hRadial]

end RealHilbert

/-- Fixed-frame physical dipole dispersion gives the strict sphere
inequality wherever its real coefficient is bounded below by `b`. -/
theorem AssignmentNeutralDispersionModel.angularLaplacian_sub_quintic_ge
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (c : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ))
    (h₅ : Spatial → ℝ) (h5C : ContDiff ℝ 2 h₅)
    (h5Hom : ∀ (x : Spatial) (t : ℝ), 0 < t → h₅ (t • x) = t ^ (5 : ℕ) * h₅ x)
    (h5Trace : ∀ x, (spatialHessianMatrix h₅ x).trace = 0)
    (e : UnitSpatialSphere) {b : ℝ}
    (hb : b ≤ (D c ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩ z).re) :
    let U (w : UnitSpatialSphere) := (D c ⟨w.val,
      by simpa only [Metric.mem_sphere, dist_zero_right] using w.property⟩ z).re - h₅ w.val
    18 * b ≤ unitDirectionAngularLaplacian U e + 30 * U e := by
  letI : InnerProductSpace ℝ (FermionAmbientL2 n) := InnerProductSpace.complexToReal
  obtain ⟨A, B, hA, hValue⟩ :=
    @AssignmentNeutralDispersionModel.exists_harmonicDispersionCoefficients n ι _ m ν σ Z₁ Z₂ h₁ h₂ u v D hD
  let Q := dipoleDirectionQuadratic (A z) (B z)
  have hPhysical (w : UnitSpatialSphere) :
      (D c ⟨w.val, by simpa only [Metric.mem_sphere, dist_zero_right] using w.property⟩ z).re =
        ‖Q w.val‖ ^ 2 := by
    rw [hValue, Complex.ofReal_re]
  simp only [hPhysical] at hb ⊢
  apply (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 18)).trans
  exact unitDirectionAngularLaplacian_sub_harmonic_quintic_ge Q
    (contDiff_dipoleDirectionQuadratic _ _) (dipoleDirectionQuadratic_smul _ _)
    (laplacian_dipoleDirectionQuadratic_ambient _ _ (hA z)) h₅ h5C h5Hom h5Trace e

set_option maxHeartbeats 1600000 in
/-- For the physical order-five matrix coefficient at fixed orientations,
the sphere supersolution has a positive margin uniform on the unit
product-ground-state sphere. -/
theorem exists_strictAngularSupersolution_bodyFrame_quintic
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ
      (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) h₁ h₂
      (fun i => rotateClosedForm (electronicRegionIndices (some ∘ σ) false).card A (u i))
      (fun i => rotateClosedForm (n - (electronicRegionIndices (some ∘ σ) false).card) B (v i)) D)
    (hCoords : AssignmentZeroCentreGroundCoordinates m ν σ
      (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) h₁ h₂
      (fun i => rotateClosedForm (electronicRegionIndices (some ∘ σ) false).card A (u i))
      (fun i => rotateClosedForm (n - (electronicRegionIndices (some ∘ σ) false).card) B (v i))) :
    ∃ b > (0 : ℝ), ∀ c (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ = 1 →
    let S := electronicRegionIndices (some ∘ σ) false
    let U (w : UnitSpatialSphere) := (D c ⟨w.val,
      by simpa only [Metric.mem_sphere, dist_zero_right] using w.property⟩ z).re -
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) A Z₁)
        (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
        (fun i => rotateClosedForm S.card A (u i))
        (fun i => rotateClosedForm (n - S.card) B (v i)) (fun i => z i) (fun i => z i) w.val 5).re
    ∀ e, 18 * b ≤ unitDirectionAngularLaplacian U e + 30 * U e := by
  obtain ⟨b, hb, hDispersion⟩ := hD.exists_uniform_positive_on_spheres hCoords hn₁ hn₂
  refine ⟨b, hb, fun c z hz => ?_⟩
  let S := electronicRegionIndices (some ∘ σ) false
  let h₅ := bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v (fun i => z i) (fun i => z i) 5
  have hPhysical (w : UnitSpatialSphere) := bodyFrameGroundCoulombDirection_of_unit
    m ν Z₁ Z₂ S A B u v (fun i => z i) (fun i => z i) hn₁ hn₂ h₁ h₂ hu hv 5 w.val
    (by simpa only [Metric.mem_sphere, dist_zero_right] using w.property)
  dsimp only
  have hSame :
      (fun w : UnitSpatialSphere => (D c ⟨w.val,
        by simpa only [Metric.mem_sphere, dist_zero_right] using w.property⟩ z).re -
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) A Z₁)
          (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
          (fun i => rotateClosedForm S.card A (u i))
          (fun i => rotateClosedForm (n - S.card) B (v i)) (fun i => z i) (fun i => z i) w.val 5).re) =
      (fun w : UnitSpatialSphere => (D c ⟨w.val,
        by simpa only [Metric.mem_sphere, dist_zero_right] using w.property⟩ z).re - h₅ w.val) := by
    funext w
    exact congrArg ((D c ⟨w.val,
      by simpa only [Metric.mem_sphere, dist_zero_right] using w.property⟩ z).re - ·) (hPhysical w).symm
  intro e
  have hAt := congrFun hSame e
  dsimp only at hAt
  rw [hSame, hAt]
  exact hD.angularLaplacian_sub_quintic_ge c z h₅
    (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v _ _ 5)
    (fun x t _ => bodyFrameGroundCoulombDirection_smul m ν Z₁ Z₂ S A B u v _ _ 5 x t)
    (trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v _ _ hn₁ hn₂ h₁ h₂ hu hv 5)
    e (hDispersion c _ z hz)

end Isomerization
