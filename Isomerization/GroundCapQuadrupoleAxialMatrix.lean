import Isomerization.GroundCapLowerAxialMatrices
import Isomerization.GroundCubicKernelCompression
import Isomerization.GroundMixedAxialDensityMoments
import Isomerization.GroundQuadrupoleMomentSeparation

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open private complexAxialQuadrupoleMap_apply complexAxialQuadrupoleMap_one
  complexAxialQuadrupoleMap_outer from Isomerization.GroundMixedAxialDensityMoments
open private quadrupoleCoordinateTest from Isomerization.GroundQuadrupoleMomentSeparation
open private bodyFrameComplexAxialSpinMatrixEntry from Isomerization.GroundCoulombNullIntegration

set_option maxHeartbeats 5500000 in
/-- The physical second axial matrix on the null cone is the contraction
of its physical compressed Cartesian quadrupole components. -/
theorem bodyFrameComplexAxialGroundMatrix_two_eq_compressedQuadrupole_on_cone
    {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    bodyFrameComplexAxialGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) e 2 u =
      ∑ l : Fin 3 × Fin 3, (e l.1 * e l.2) •
        compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν side Z) u l := by
  let Q := bodyFrameChargeQuadrupole m ν side Z (k := k)
  let K := bodyFrameComplexAxialChargeMoment m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) e 2 (k := k)
  have hPoint (x : Positions k) : K x =
      ∑ l : Fin 3 × Fin 3, (e l.1 * e l.2) * (Q x l.1 l.2 : ℂ) := by
    rw [Fintype.sum_prod_type, ← complexAxialQuadrupoleMap_apply]
    simp only [K, Q, bodyFrameChargeQuadrupole, chargeQuadrupoleTensor, map_sub, map_sum, map_smul,
      complexAxialQuadrupoleMap_one e he, smul_zero, sub_zero, complexAxialQuadrupoleMap_outer,
      bodyFrameComplexAxialChargeMoment, complexCoulombChargeMoment, LinearIsometryEquiv.coe_refl, id_eq,
      Complex.real_smul]
  apply Matrix.ext
  intro i j
  let f (s : Spins k) (x : Positions k) := conj ((u i).val (s, none) x) * (u j).val (s, none) x
  let W (s : Spins k) (l : Fin 3 × Fin 3) (x : Positions k) := f s x * (Q x l.1 l.2 : ℂ)
  obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν side Z k
  have hW (s : Spins k) (l : Fin 3 × Fin 3) : Integrable (W s l) := by
    have h := integrable_ground_weighted_multipole _ Z hk hNe (u i) (u j) (hu i) (hu j) s 1 1 Q hCont hB 2 hGrowth
    let L := (quadrupoleCoordinateTest l).toContinuousLinearMap
    refine Integrable.re_im_iff.mp ⟨(L.integrable_comp h.1).congr (ae_of_all _ fun x => ?_),
      (L.integrable_comp h.2).congr (ae_of_all _ fun x => ?_)⟩
    · simp only [one_mul, map_smul]
      change (f s x).re * Q x l.1 l.2 = (W s l x).re
      simp only [W, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · simp only [one_mul, map_smul]
      change (f s x).im * Q x l.1 l.2 = (W s l x).im
      simp only [W, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hIntegral (s : Spins k) : (∫ x, f s x * K x) =
      ∑ l : Fin 3 × Fin 3, (e l.1 * e l.2) * ∫ x, W s l x := by
    have hPoint' (x : Positions k) : f s x * K x =
        ∑ l : Fin 3 × Fin 3, (e l.1 * e l.2) * W s l x := by
      rw [hPoint, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by dsimp only [W]; ring
    simp_rw [hPoint']
    rw [integral_finset_sum _ (fun l _ => (hW s l).const_mul _)]
    simp only [integral_const_mul]
  have hEntry (l : Fin 3 × Fin 3) :
      compressedFragmentQuadrupoleCoordinates Q u l i j = ∑ s, ∫ x, W s l x := rfl
  change (∑ s, ∫ x, f s x * K x) =
    (∑ l : Fin 3 × Fin 3, (e l.1 * e l.2) • compressedFragmentQuadrupoleCoordinates Q u l) i j
  simp only [hIntegral, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hEntry, Finset.mul_sum]
  exact Finset.sum_comm

/-- On the physical third-order entrance subspace both lower tensor
compressions vanish, so the axial matrices of degrees below three
vanish in every rotated frame on the null cone. -/
theorem bodyFrameComplexAxialGroundMatrix_below_three_eq_zero_of_lower_compressions
    {k : ℕ} {a b : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side))
    (u : a → sobolevGraphClosure k) (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hk : 0 < k) (hN : k = (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (v j))
    (hFamily : ∀ j, v j = ∑ i, V i j • u i)
    (hD : ∀ i, bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
      u i * V = 0)
    (hQ : ∀ l, Vᴴ * compressedFragmentQuadrupoleCoordinates
      (bodyFrameChargeQuadrupole m ν side Z) u l * V = 0)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) (d : ℕ) (hd : d < 3) :
    bodyFrameComplexAxialGroundMatrix m ν side Z U e d v = 0 := by
  by_cases hd₂ : d < 2
  · exact bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_dipoleKernel m ν side Z u v V hk hN
      hu hv hFamily hD U e d hd₂
  obtain rfl : d = 2 := by omega
  have hComp (l : Fin 3 × Fin 3) :
      compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν side Z) v l = 0 := by
    exact (compressedFragmentQuadrupoleTest_basisCombination m ν side Z u v V hFamily hk hN.le hu
      (quadrupoleCoordinateTest l)).trans (hQ l)
  rw [bodyFrameComplexAxialGroundMatrix_dualRotation,
    bodyFrameComplexAxialGroundMatrix_two_eq_compressedQuadrupole_on_cone m ν side Z v hk hN.le hv _
      ((complexSpatialDualRotation_mem_complexNullCone_iff U e).mpr he)]
  simp only [hComp, smul_zero, Finset.sum_const_zero]

end Isomerization
