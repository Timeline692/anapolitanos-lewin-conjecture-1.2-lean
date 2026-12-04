import Isomerization.AngularPolynomialZeroMeasure
import Isomerization.GroundExteriorCoulombHarmonic
import Isomerization.SpatialSO3AttractiveFrames
import Mathlib.MeasureTheory.Group.Prod

open Filter MeasureTheory MvPolynomial Set
open scoped BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

variable [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]

omit [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3] in
theorem secondCountableTopology_spatialSO3 : SecondCountableTopology SpatialSO3 := by
  exact TopologicalSpace.secondCountableTopology_induced SpatialSO3 (Fin 3 → Fin 3 → ℝ) (fun A => A.val)

/-- A continuous direction function with a spatially null zero set and
zeros preserved by positive dilations is nonzero on almost every
rotation of each fixed unit axis. -/
theorem ae_axis_ne_zero_of_spatial_ae
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (f : Spatial → ℝ) (hf : Continuous f)
    (hScale : ∀ t : ℝ, 0 < t → ∀ x : Spatial, f x = 0 → f (t • x) = 0)
    (hNonzero : ∀ᵐ x : Spatial ∂volume, f x ≠ 0) (b : UnitSpatialSphere) :
    ∀ᵐ U ∂μ, f (axis b U).val ≠ 0 := by
  letI : SecondCountableTopology SpatialSO3 := secondCountableTopology_spatialSO3
  letI : MeasurableMul₂ SpatialSO3 := ⟨continuous_multiplication.measurable⟩
  letI : MeasurableInv SpatialSO3 := ⟨continuous_inverse.measurable⟩
  have hMeas : MeasurableSet {p : SpatialSO3 × Spatial | f (toIsometry p.1 p.2) ≠ 0} :=
    ((measurableSet_singleton (0 : ℝ)).preimage (hf.comp continuous_action).measurable).compl
  have hSlices : ∀ᵐ U ∂μ, ∀ᵐ x : Spatial ∂volume, f (toIsometry U x) ≠ 0 :=
    ae_of_all _ fun U => (toIsometry U).measurePreserving.quasiMeasurePreserving.ae hNonzero
  have hSwap : ∀ᵐ x : Spatial ∂volume, ∀ᵐ U ∂μ, f (toIsometry U x) ≠ 0 :=
    (Measure.ae_ae_comm hMeas).mp hSlices
  have hAway : ∀ᵐ x : Spatial ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  obtain ⟨x, hx, hOrbit⟩ := (hAway.and hSwap).exists
  have hxPos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let e : UnitSpatialSphere := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxPos.le),
      inv_mul_cancel₀ hxPos.ne']⟩
  obtain ⟨V, hV⟩ := axis_surjective b e
  have hX : x = ‖x‖ • toIsometry V b.val := by
    have h := congrArg Subtype.val hV
    change toIsometry V b.val = ‖x‖⁻¹ • x at h
    rw [h, smul_smul, mul_inv_cancel₀ hxPos.ne', one_smul]
  have hRotated : ∀ᵐ U ∂μ, f (axis b (U * V)).val ≠ 0 := by
    filter_upwards [hOrbit] with U hU
    intro hZero
    apply hU
    change f (toIsometry (U * V) b.val) = 0 at hZero
    have hScaleZero := hScale ‖x‖ hxPos _ hZero
    have hAct : toIsometry (U * V) b.val = toIsometry U (toIsometry V b.val) :=
      congrArg (fun A : Spatial ≃ₗᵢ[ℝ] Spatial => A b.val) (toIsometry_mul U V)
    rw [hAct, ← map_smul, ← hX] at hScaleZero
    exact hScaleZero
  filter_upwards [(quasiMeasurePreserving_mul_right μ V⁻¹).ae hRotated] with U hU
  change f (axis b ((U * V⁻¹) * V)).val ≠ 0 at hU
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hU

omit [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3] in
private theorem homogeneous_eval_spatial_smul {p : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.IsHomogeneous d) (t : ℝ) (x : Spatial) :
    p.eval (fun i => (t • x) i) = t ^ d * p.eval (fun i => x i) := by
  simp only [PiLp.smul_apply, smul_eq_mul, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hDegree : ∑ i, a i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp ha)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegree]
  ring

/-- Every nonzero homogeneous spatial polynomial is nonzero almost
everywhere when evaluated on a rotating unit direction. -/
theorem ae_axis_eval_mvPolynomial_ne_zero
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (p : MvPolynomial (Fin 3) ℝ) (hp : p ≠ 0) {d : ℕ} (hHom : p.IsHomogeneous d)
    (b : UnitSpatialSphere) :
    ∀ᵐ U ∂μ, p.eval (fun i => (axis b U).val i) ≠ 0 := by
  have hCont : Continuous (fun x : Spatial => p.eval (fun i => x i)) :=
    p.continuous_eval.comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i)
  refine ae_axis_ne_zero_of_spatial_ae μ _ hCont (fun t _ x hx => ?_) ?_ b
  · rw [homogeneous_eval_spatial_smul hHom t x, hx, mul_zero]
  · rw [ae_iff]
    simpa only [not_ne_iff] using haar_mvPolynomial_spatial_zeroSet volume p hp

/-- At fixed body orientations, a nonzero physical fifth permanent
coefficient is nonzero almost everywhere in the rotated direction. -/
theorem ae_bodyFrameGroundCoulombDirection_fifth_ne_zero_on_axis
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (b : UnitSpatialSphere)
    (hNonzero : ∃ e : UnitSpatialSphere,
      bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' (5 : Fin 6) e.val ≠ 0) :
    ∀ᵐ U ∂μ, bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' (5 : Fin 6)
      (axis b U).val ≠ 0 := by
  let p := bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U₁ U₂ u v z z' (5 : Fin 6)
  have hp : p ≠ 0 := by
    obtain ⟨e, he⟩ := hNonzero
    intro h
    apply he
    change p.eval (fun i => e.val i) = 0
    rw [h, map_zero]
  exact ae_axis_eval_mvPolynomial_ne_zero μ p hp
    (bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous m ν Z₁ Z₂ S U₁ U₂ u v z z' (5 : Fin 6)) b

/-- The fifth real matrix element of two fixed rigid electronic ground
families has Haar-null directional zeros whenever one direction has a
nonzero value. -/
theorem ae_bodyFrameMultipoleMatrixCoefficient_fifth_re_ne_zero_on_axis
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (b : UnitSpatialSphere) :
    let p (e : UnitSpatialSphere) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U₁ Z₁)
      (rotateConfiguration (nuclearFragment m ν true) U₂ Z₂) S
      (fun i => rotateClosedForm S.card U₁ (u i))
      (fun i => rotateClosedForm (n - S.card) U₂ (v i)) z z' e.val (5 : Fin 6)).re
    (∃ e, p e ≠ 0) → ∀ᵐ U ∂μ, p (axis b U) ≠ 0 := by
  intro p hNonzero
  have hEq (e : UnitSpatialSphere) :
      bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v z z' (5 : Fin 6) e.val = p e :=
    bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S U₁ U₂ u v z z' h₁ h₂ hNe₁ hNe₂ hu hv
      (5 : Fin 6) e.val (by simpa only [Metric.mem_sphere, dist_zero_right] using e.property)
  obtain ⟨e, he⟩ := hNonzero
  have h := ae_bodyFrameGroundCoulombDirection_fifth_ne_zero_on_axis μ m ν Z₁ Z₂ S U₁ U₂ u v z z' b
    ⟨e, (hEq e).symm ▸ he⟩
  exact h.mono fun U hU => hEq (axis b U) ▸ hU

end Isomerization.SpatialSO3
