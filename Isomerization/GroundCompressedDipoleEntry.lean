import Isomerization.GroundCapAxialMoments
import Isomerization.GroundQuarticAngular

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section
namespace Isomerization

open private bodyFrameChargeObservable bodyFrameChargeObservableGroundMatrix
  from Isomerization.GroundCapAxialMoments in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Zero Cartesian dipole matrices give the vanishing real and imaginary
spin-summed dipole entries used in the physical quartic factorization. -/
theorem bodyFrameCompressedDipolesZero_of_cartesianGroundMatrix_eq_zero
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : ι → sobolevGraphClosure n)
    (hn : 0 < n) (hN : n ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z n (u l))
    (hDip : ∀ l, bodyFrameDipoleCartesianGroundMatrix m ν side Z 1 u l = 0)
    (f : κ → ι) (z z' : κ → ℂ) :
    bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν side Z) (u ∘ f) z z' := by
  intro ij
  let D : Positions n → Spatial := bodyFrameChargeDipole m ν side Z
  let w (s : Spins n) (p : Positions n) := bodyFrameFragmentProductWeight (u ∘ f) z z' s ij p
  obtain ⟨hCont, B, hB, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν side Z n
  have hInt (s : Spins n) : Integrable (fun p => (w s p).re • D p) ∧
      Integrable (fun p => (w s p).im • D p) :=
    integrable_ground_weighted_multipole (nuclearFragment m ν side) Z hn hN (u (f ij.1)) (u (f ij.2))
      (hu (f ij.1)) (hu (f ij.2)) s (z ij.1) (z' ij.2) D hCont hB 1 hGrowth
  have hAt (l : Fin 3) :
      ((∑ s, ∫ p, (w s p).re • D p) : Spatial) l = 0 ∧
        ((∑ s, ∫ p, (w s p).im • D p) : Spatial) l = 0 := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) l
    have hObservable (p : Positions n) :
        bodyFrameChargeObservable m ν side Z 1 (fun x => (x l : ℂ)) p = (D p l : ℂ) := by
      change (∑ i, (fragmentPointCharge m ν side i : ℂ) * (bodyFrameChargePosition m ν side Z p i l : ℂ)) =
        (L (∑ i, fragmentPointCharge m ν side i • bodyFrameChargePosition m ν side Z p i) : ℂ)
      simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
      rfl
    have hMatrix := congrArg (fun M : Matrix ι ι ℂ => M (f ij.1) (f ij.2)) (hDip l)
    simp only [bodyFrameDipoleCartesianGroundMatrix, bodyFrameChargeObservableGroundMatrix,
      hObservable, Matrix.zero_apply] at hMatrix
    let J (s : Spins n) (p : Positions n) := w s p * (D p l : ℂ)
    have hPointRe (s : Spins n) (p : Positions n) : L ((w s p).re • D p) = (J s p).re := by
      rw [map_smul]
      change (w s p).re * D p l = (w s p * (D p l : ℂ)).re
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hPointIm (s : Spins n) (p : Positions n) : L ((w s p).im • D p) = (J s p).im := by
      rw [map_smul]
      change (w s p).im * D p l = (w s p * (D p l : ℂ)).im
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hJ (s : Spins n) : Integrable (J s) :=
      Integrable.re_im_iff.mp ⟨(L.integrable_comp (hInt s).1).congr (ae_of_all _ (hPointRe s)),
        (L.integrable_comp (hInt s).2).congr (ae_of_all _ (hPointIm s))⟩
    have hSum : (∑ s, ∫ p, J s p) = 0 := by
      calc
        _ = (conj (z ij.1) * z' ij.2) *
            ∑ s : Spins n, ∫ p, (conj ((u (f ij.1)).val (s, none) p) * (u (f ij.2)).val (s, none) p) *
              (D p l : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun p => by
            simp only [J, w, bodyFrameFragmentProductWeight, Function.comp_apply, map_mul]
            ring)
        _ = _ := by rw [hMatrix, mul_zero]
    have hRe := congrArg Complex.re hSum
    have hIm := congrArg Complex.im hSum
    simp only [Complex.re_sum, Complex.zero_re] at hRe
    simp only [Complex.im_sum, Complex.zero_im] at hIm
    constructor
    · change L (∑ s, ∫ p, (w s p).re • D p) = 0
      rw [map_sum]
      refine (Finset.sum_congr rfl fun s _ => ?_).trans hRe
      rw [← L.integral_comp_comm (hInt s).1]
      exact (integral_congr_ae (ae_of_all _ (hPointRe s))).trans (integral_re (hJ s))
    · change L (∑ s, ∫ p, (w s p).im • D p) = 0
      rw [map_sum]
      refine (Finset.sum_congr rfl fun s _ => ?_).trans hIm
      rw [← L.integral_comp_comm (hInt s).2]
      exact (integral_congr_ae (ae_of_all _ (hPointIm s))).trans (integral_im (hJ s))
  exact ⟨PiLp.ext fun l => (hAt l).1, PiLp.ext fun l => (hAt l).2⟩

end Isomerization
