import Isomerization.QuadrupoleBodyFrames
import Isomerization.QuadrupoleSaddleFibre
import Isomerization.SpatialSaddleSpectrum

open Set
open scoped Matrix

noncomputable section
namespace Isomerization.SpatialSO3

/-- Distinct quadrupole eigenvalues and opposite determinant signs in the
active Hessian field give a path-connected negative set of labelled frames. -/
theorem isPathConnected_quadrupole_traceRegion_of_det_signs
    (B : SpatialSO3 → Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hCont : Continuous B) (hB : ∀ U, (B U)ᵀ = B U) (hBt : ∀ U, Matrix.trace (B U) = 0)
    (hBase : IsPreconnected {U | B U ≠ 0}) (hQ : Qᵀ = Q) (hQt : Matrix.trace Q = 0) (hQn : Q ≠ 0)
    (Z : SpatialSO3) (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hQDiag : Q = Z.val * Matrix.diagonal ![a,b,c] * Z.valᵀ)
    (Uneg Upos : SpatialSO3) (hNeg : (B Uneg).det < 0) (hPos : 0 < (B Upos).det) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 | traceOrbit (B p.1) Q p.2 < 0} := by
  have hUneg : B Uneg ≠ 0 := by intro h; simp [h] at hNeg
  have hUpos : B Upos ≠ 0 := by intro h; simp [h] at hPos
  obtain ⟨U₀, hU₀, W, g, hg, hDiag⟩ := exists_proper_saddleSpectrum_of_det_sign_crossing
    B hBase hCont.continuousOn (fun U _ => hB U) (fun U _ => hBt U) (fun _ hU => hU)
    hUneg hUpos hNeg hPos
  let A := Matrix.diagonal ![g, 0, -g]
  let D := Matrix.diagonal ![a, b, c]
  have hRef : IsPathConnected {V | traceOrbit A D V < 0} := by
    have hPath := isPathConnected_saddleQuadrupoleFibre_of_localMin hg hab hbc (by
      rw [saddleQuadrupoleEnergy_eq_traceOrbit]
      intro V hMin
      exact traceOrbit_le_of_isLocalMin A D V (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _) hMin)
    rwa [saddleQuadrupoleEnergy_eq_traceOrbit] at hPath
  have hFibre : IsPathConnected {V | traceOrbit (B U₀) Q V < 0} := by
    rw [hDiag, hQDiag]
    exact isPathConnected_traceOrbit_changeFrames A D W Z hRef
  exact isPathConnected_quadrupole_traceRegion_of_fibre B Q hCont hB hBt hQ hQt hQn hBase U₀ hU₀ hFibre

/-- The distinct-eigenvalue branch expressed in the body Hessian and the
laboratory separation axis. The determinant signs are tested on the sphere. -/
theorem isPathConnected_quadrupole_bodyFrames_of_det_signs (e : UnitSpatialSphere)
    (H : UnitSpatialSphere → Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hH : Continuous H) (hZeros : {z | H z = 0}.Countable)
    (hSym : ∀ z, (H z)ᵀ = H z) (hTrace : ∀ z, Matrix.trace (H z) = 0)
    (hQ : Qᵀ = Q) (hQt : Matrix.trace Q = 0) (hQn : Q ≠ 0)
    (Z : SpatialSO3) (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hQDiag : Q = Z.val * Matrix.diagonal ![a,b,c] * Z.valᵀ)
    (zneg zpos : UnitSpatialSphere) (hNeg : (H zneg).det < 0) (hPos : 0 < (H zpos).det) :
    IsPathConnected {p : SpatialSO3 × SpatialSO3 |
      traceOrbit (rotatedHessianField e H p.1) Q p.2 < 0} := by
  obtain ⟨Uneg, hUneg⟩ := axis_surjective e zneg
  obtain ⟨Upos, hUpos⟩ := axis_surjective e zpos
  refine isPathConnected_quadrupole_traceRegion_of_det_signs (rotatedHessianField e H) Q
    (continuous_rotatedHessianField e hH) (fun U => transpose_orbit _ (hSym _) U)
    (fun U => (rotatedHessianField_trace e H U).trans (hTrace _))
    (isPathConnected_nonzero_rotatedHessianField e hH hZeros).isConnected.isPreconnected
    hQ hQt hQn Z a b c hab hbc hQDiag Uneg⁻¹ Upos⁻¹ ?_ ?_
  · simpa only [rotatedHessianField_det, inv_inv, hUneg] using hNeg
  · simpa only [rotatedHessianField_det, inv_inv, hUpos] using hPos

end Isomerization.SpatialSO3
