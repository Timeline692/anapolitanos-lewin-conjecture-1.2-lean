import Isomerization.AngularSO3ZeroMeasure
import Isomerization.AngularFlowEigenfunctions
import Isomerization.GroundDispersionStrictAngularSupersolution

open MeasureTheory MvPolynomial
open scoped BigOperators Matrix

noncomputable section
namespace Isomerization

open SpatialSO3

section Ensemble

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
  (weight : κ → ℝ) (z z' : κ → ι → ℂ)

/-- A finite real weighted ensemble of fifth-order real matrix elements,
with the fragment body frames held fixed while the direction varies. -/
def weightedBodyFrameGroundCoulombFifth (x : Spatial) : ℝ :=
  ∑ a, weight a * bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v (z a) (z' a) (5 : Fin 6) x

local notation "Fifth" => weightedBodyFrameGroundCoulombFifth m ν Z₁ Z₂ S U₁ U₂ u v weight z z'

theorem contDiff_weightedBodyFrameGroundCoulombFifth : ContDiff ℝ 2 Fifth :=
  ContDiff.sum fun a _ =>
    contDiff_const.mul (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v (z a) (z' a) (5 : Fin 6))

theorem weightedBodyFrameGroundCoulombFifth_smul (x : Spatial) (t : ℝ) :
    Fifth (t • x) = t ^ (5 : ℕ) * Fifth x := by
  simp only [weightedBodyFrameGroundCoulombFifth, bodyFrameGroundCoulombDirection_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

variable (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

include h₁ h₂ hNe₁ hNe₂ hu hv in
theorem trace_weightedBodyFrameGroundCoulombFifth (x : Spatial) :
    (spatialHessianMatrix Fifth x).trace = 0 := by
  classical
  let f (a : κ) := bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v (z a) (z' a) (5 : Fin 6)
  have hCont (a : κ) : ContDiff ℝ 2 (f a) :=
    contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v (z a) (z' a) (5 : Fin 6)
  have hTerm (a : κ) : (spatialHessianMatrix (fun y => weight a * f a y) x).trace = 0 := by
    rw [trace_spatialHessianMatrix_const_mul (hCont a).contDiffAt,
      trace_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v (z a) (z' a)
        h₁ h₂ hNe₁ hNe₂ hu hv (5 : Fin 6) x, mul_zero]
  have hSum (T : Finset κ) : (spatialHessianMatrix (fun y => ∑ a ∈ T, weight a * f a y) x).trace = 0 := by
    induction T using Finset.induction_on with
    | empty => simp [spatialHessianMatrix, Matrix.trace]
    | insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      rw [trace_spatialHessianMatrix_add ((contDiff_const.mul (hCont a)).contDiffAt)
        (ContDiffAt.sum fun b _ => (contDiff_const.mul (hCont b)).contDiffAt), hTerm, ih, add_zero]
  exact hSum Finset.univ

include h₁ h₂ hNe₁ hNe₂ hu hv in
theorem weightedBodyFrameGroundCoulombFifth_of_unit {e : Spatial} (he : ‖e‖ = 1) :
    Fifth e = ∑ a, weight a * (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
      (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
      (fun i => rotateClosedForm S.card U₁ (u i))
      (fun i => rotateClosedForm (n - S.card) U₂ (v i)) (z a) (z' a) e (5 : Fin 6)).re := by
  unfold weightedBodyFrameGroundCoulombFifth
  exact Finset.sum_congr rfl fun a _ => congrArg (weight a * ·)
    (bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S U₁ U₂ u v (z a) (z' a)
      h₁ h₂ hNe₁ hNe₂ hu hv (5 : Fin 6) e he)

/-- One nonzero directional value gives Haar-a.e. nonvanishing of the
weighted fifth-order coefficient on every fixed-axis orbit. -/
theorem ae_weightedBodyFrameGroundCoulombFifth_ne_zero_on_axis
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (b : UnitSpatialSphere)
    (hNonzero : ∃ e : UnitSpatialSphere, Fifth e.val ≠ 0) :
    ∀ᵐ U ∂μ, Fifth (axis b U).val ≠ 0 := by
  let P : MvPolynomial (Fin 3) ℝ := ∑ a, C (weight a) *
    bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U₁ U₂ u v (z a) (z' a) (5 : Fin 6)
  have hEq (x : Spatial) : P.eval (fun i => x i) = Fifth x := by
    simp only [P, weightedBodyFrameGroundCoulombFifth, bodyFrameGroundCoulombDirection,
      map_sum, map_mul, eval_C]
  have hHom : P.IsHomogeneous 5 :=
    IsHomogeneous.sum _ _ _ fun a _ => (bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous
      m ν Z₁ Z₂ S U₁ U₂ u v (z a) (z' a) (5 : Fin 6)).C_mul _
  have hP : P ≠ 0 := by
    obtain ⟨e, he⟩ := hNonzero
    intro h
    exact he (by rw [← hEq, h, map_zero])
  exact (ae_axis_eval_mvPolynomial_ne_zero μ P hP hHom b).mono fun U hU => hEq (axis b U).val ▸ hU

end Ensemble

set_option maxHeartbeats 1200000 in
/-- A smooth homogeneous harmonic quintic restricted to a direction
orbit has eigenvalue ten for the unscaled Haar rotation weights. -/
def harmonicQuintic_axis_flowEigenfunction
    (f : Spatial → ℝ) (hf : ContDiff ℝ 2 f)
    (hHom : ∀ x : Spatial, ∀ t : ℝ, 0 < t → f (t • x) = t ^ (5 : ℕ) * f x)
    (hTrace : ∀ x, (spatialHessianMatrix f x).trace = 0) (b : UnitSpatialSphere) :
    AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight
      (10 : ℝ) (fun U => f (axis b U).val) := Classical.choice (by
  obtain ⟨du, Lu, hdu, hLu, hFirst, hSecond, hLap⟩ := exists_unitDirection_orbitJet f hf b
  refine ⟨⟨du, Lu, hf.continuous.comp (continuous_subtype_val.comp (continuous_axis b)),
    hdu, hLu, hFirst, hSecond, ?_⟩⟩
  intro U
  let e := axis b U
  have he : ‖e.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using e.property
  have he₀ : e.val ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
  have hEigen := quadrupoleAverage_eigenvalue_of_homogeneous_harmonic f hf hHom hTrace e.val he₀
  have hSum := hLap U
  change 3 * (∑ k, quadrupoleAverageWeight k *
    deriv (deriv (fun t => f (toIsometry (quadrupoleAverageRotation k t) e.val))) 0) =
    3 * ∑ k, quadrupoleAverageWeight k * Lu k U at hSum
  rw [hEigen] at hSum
  norm_num at hSum
  change (∑ k, quadrupoleAverageWeight k * Lu k U) = -(10 : ℝ) * f e.val
  linarith only [hSum])

/-- The physical weighted quintic has continuous orbit derivative jets and
the exact eigenvalue ten needed by the Haar comparison. -/
def weightedBodyFrameGroundCoulombFifth_axis_flowEigenfunction
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (weight : κ → ℝ) (z z' : κ → ι → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (b : UnitSpatialSphere) :
    AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight (10 : ℝ) (fun U =>
      weightedBodyFrameGroundCoulombFifth m ν Z₁ Z₂ S U₁ U₂ u v weight z z' (axis b U).val) :=
  harmonicQuintic_axis_flowEigenfunction _
    (contDiff_weightedBodyFrameGroundCoulombFifth m ν Z₁ Z₂ S U₁ U₂ u v weight z z')
    (fun x t _ => weightedBodyFrameGroundCoulombFifth_smul m ν Z₁ Z₂ S U₁ U₂ u v weight z z' x t)
    (trace_weightedBodyFrameGroundCoulombFifth m ν Z₁ Z₂ S U₁ U₂ u v weight z z' h₁ h₂ hNe₁ hNe₂ hu hv) b

end Isomerization
