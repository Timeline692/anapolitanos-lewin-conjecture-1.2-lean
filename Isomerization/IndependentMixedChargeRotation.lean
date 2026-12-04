import Isomerization.IndependentMixedChargeGround
import Isomerization.AssignmentBodyMultipoleRotation

open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

private theorem rotatedFragmentBasis_value_ae {n : ℕ} (A : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : sobolevGraphClosure n) (s : Spins n) :
    (fun x => (rotateClosedForm n A u).val (s, none) (rotatePositions n A x)) =ᵐ[volume]
      fun x => u.val (s, none) x := by
  have h := rotateFermionL2_ae n A (formEmbedding n u) s
  rw [← formEmbedding_rotateClosedForm n A u] at h
  have h' := (measurePreserving_rotatePositions n A).quasiMeasurePreserving.ae h
  filter_upwards [h'] with x hx
  change (rotateClosedForm n A u).val (s, none) (rotatePositions n A x) =
    u.val (s, none) (rotatePositions n A.symm (rotatePositions n A x)) at hx
  have he : rotatePositions n A.symm (rotatePositions n A x) = x := by
    funext j
    simp
  simpa only [he] using hx

/-- A mixed fragment position density is transported by the same rotation
as its pure ground-state basis. -/
theorem mixedFragmentCoefficientDensity_rotate_ae
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : ι → sobolevGraphClosure n) (z : κ → ι → ℂ) (α : κ → ℝ) (A : Spatial ≃ₗᵢ[ℝ] Spatial) :
    (fun p => ∑ a, α a * fragmentCoefficientDensity (fun i => rotateClosedForm n A (u i))
      (z a) (rotatePositions n A p)) =ᵐ[volume]
      fun p => ∑ a, α a * fragmentCoefficientDensity u (z a) p := by
  filter_upwards [ae_all_iff.mpr fun (s : Spins n) =>
    ae_all_iff.mpr fun i : ι => rotatedFragmentBasis_value_ae A (u i) s] with p hp
  simp only [fragmentCoefficientDensity, hp]

/-- The mixed density integral of an equivariant observable transforms by
the same continuous linear map as the observable. -/
theorem mixedFragmentCoefficientMoment_rotate
    {n : ℕ} {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (u : ι → sobolevGraphClosure n) (z : κ → ι → ℂ) (α : κ → ℝ) (A : Spatial ≃ₗᵢ[ℝ] Spatial)
    (K : Positions n → E) (K' : Positions n → F) (T : E →L[ℝ] F)
    (hK : ∀ x, K' (rotatePositions n A x) = T (K x))
    (hInt : Integrable (fun p => (∑ a, α a * fragmentCoefficientDensity u (z a) p) • K p)) :
    (∫ p, (∑ a, α a * fragmentCoefficientDensity (fun i => rotateClosedForm n A (u i)) (z a) p) • K' p) =
      T (∫ p, (∑ a, α a * fragmentCoefficientDensity u (z a) p) • K p) := by
  let f (p : Positions n) :=
    (∑ a, α a * fragmentCoefficientDensity (fun i => rotateClosedForm n A (u i)) (z a) p) • K' p
  calc
    _ = ∫ p, f (rotatePositions n A p) :=
      ((measurePreserving_rotatePositions n A).integral_comp
        (rotatePositions n A).toHomeomorph.measurableEmbedding f).symm
    _ = ∫ p, T ((∑ a, α a * fragmentCoefficientDensity u (z a) p) • K p) := by
      apply integral_congr_ae
      filter_upwards [mixedFragmentCoefficientDensity_rotate_ae u z α A] with p hp
      change (∑ a, α a * fragmentCoefficientDensity (fun i => rotateClosedForm n A (u i))
        (z a) (rotatePositions n A p)) • K' (rotatePositions n A p) = _
      rw [hp, hK, map_smul]
    _ = _ := T.integral_comp_comm hInt

set_option maxHeartbeats 4000000 in
/-- The physical mixed dipole and quadrupole rotate as a vector and a
traceless tensor respectively. In particular a zero mixed dipole remains zero. -/
theorem bodyFrameMixedDipoleQuadrupole_rotate
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool) (Z : Configuration (nuclearFragment m ν b))
    (hn : 0 < n) (hNe : n ≤ (nuclearFragment m ν b).electrons)
    (u : ι → sobolevGraphClosure n) (hu : ∀ i, IsClosedFragmentGroundMinimizer _ Z n (u i))
    (z : κ → ι → ℂ) (α : κ → ℝ) (U : SpatialSO3) :
    let A := SpatialSO3.toIsometry U
    let ZA := rotateConfiguration (nuclearFragment m ν b) A Z
    let f (p : Positions n) := ∑ a, α a * fragmentCoefficientDensity u (z a) p
    let fA (p : Positions n) :=
      ∑ a, α a * fragmentCoefficientDensity (fun i => rotateClosedForm n A (u i)) (z a) p
    (∫ p, fA p • bodyFrameChargeDipole m ν b ZA p) =
      A (∫ p, f p • bodyFrameChargeDipole m ν b Z p) ∧
    (∫ p, fA p • bodyFrameChargeQuadrupole m ν b ZA p) =
      SpatialSO3.rotateQuadrupole U (∫ p, f p • bodyFrameChargeQuadrupole m ν b Z p) := by
  intro A ZA f fA
  obtain ⟨hContD, CD, hCD, hGrowthD⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν b Z n
  obtain ⟨hContQ, CQ, hCQ, hGrowthQ⟩ :=
    continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν b Z n
  have hD (x : Positions n) : bodyFrameChargeDipole m ν b ZA (rotatePositions n A x) =
      A (bodyFrameChargeDipole m ν b Z x) := by
    unfold bodyFrameChargeDipole
    rw [funext (bodyFrameChargePosition_rotate m ν b Z A x), SpatialSO3.chargeDipole_rotate]
  have hQ (x : Positions n) : bodyFrameChargeQuadrupole m ν b ZA (rotatePositions n A x) =
      SpatialSO3.rotateQuadrupole U (bodyFrameChargeQuadrupole m ν b Z x) := by
    unfold bodyFrameChargeQuadrupole
    rw [funext (bodyFrameChargePosition_rotate m ν b Z A x), SpatialSO3.chargeQuadrupoleTensor_rotate]
    rfl
  constructor
  · exact mixedFragmentCoefficientMoment_rotate u z α A _ _ A.toLinearIsometry.toContinuousLinearMap
      hD (integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hn hNe u hu z α _ hContD hCD 1 hGrowthD)
  · exact mixedFragmentCoefficientMoment_rotate u z α A _ _
      (SpatialSO3.rotateQuadrupole U).toContinuousLinearMap hQ
      (integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hn hNe u hu z α _ hContQ hCQ 2 hGrowthQ)

end Isomerization
