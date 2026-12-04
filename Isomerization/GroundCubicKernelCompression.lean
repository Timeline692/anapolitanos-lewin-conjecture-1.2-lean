import Isomerization.GroundQuadrupoleSeparatedTest
import Isomerization.GroundCapDipoleSeparation

open MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

open private ground_basisCombination_spinValue_ae from Isomerization.GroundCapDipoleSeparation in
set_option maxHeartbeats 4800000 in
/-- The physical compressed quadrupole test transforms by matrix congruence
when the fragment family is replaced by exact linear combinations. -/
theorem compressedFragmentQuadrupoleTest_basisCombination
    {k : ℕ} {a b : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side))
    (u : a → sobolevGraphClosure k) (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hV : ∀ j, v j = ∑ i, V i j • u i)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (L : M →ₗ[ℝ] ℝ) :
    compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν side Z) L v =
      Vᴴ * compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν side Z) L u * V := by
  refine Matrix.ext fun l r => ?_
  let Q := bodyFrameChargeQuadrupole m ν side Z (k := k)
  let W (f g : sobolevGraphClosure k) (s : Spins k) (p : Positions k) :=
    (conj (f.val (s, none) p) * g.val (s, none) p) * (L (Q p) : ℂ)
  let A (i j : a) (s : Spins k) := ∫ p, W (u i) (u j) s p
  obtain ⟨hCont, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν side Z k
  have hEntry (s : Spins k) : (∫ p, W (v l) (v r) s p) =
      ∑ i, ∑ j, conj (V i l) * A i j s * V j r := by
    have hEq : W (v l) (v r) s =ᵐ[volume]
        (fun p => ∑ i, ∑ j, conj (V i l) * W (u i) (u j) s p * V j r) := by
      filter_upwards [ground_basisCombination_spinValue_ae u (fun i => V i l) (v l) (hV l) s,
        ground_basisCombination_spinValue_ae u (fun j => V j r) (v r) (hV r) s] with p hl hr
      simp only [W, hl, hr, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hInt (i j : a) : Integrable (fun p => conj (V i l) * W (u i) (u j) s p * V j r) := by
      have h := integrable_ground_weighted_multipole _ Z hk hkN (u i) (u j)
        (hu i) (hu j) s 1 1 Q hCont hC 2 hGrowth
      have hRe := L.toContinuousLinearMap.integrable_comp h.1
      have hIm := L.toContinuousLinearMap.integrable_comp h.2
      have hW : Integrable (W (u i) (u j) s) := Integrable.re_im_iff.mp
        ⟨hRe.congr (ae_of_all _ fun p => by
            simp [W, Complex.mul_re, mul_comm]),
          hIm.congr (ae_of_all _ fun p => by
            simp [W, Complex.mul_im, mul_comm])⟩
      exact (hW.const_mul _).mul_const _
    rw [integral_congr_ae hEq, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => hInt i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => hInt i j]
    simp only [A, integral_mul_const, integral_const_mul]
  change (∑ s, ∫ p, W (v l) (v r) s p) = _
  simp only [hEntry]
  calc
    _ = ∑ i, ∑ j, ∑ s, conj (V i l) * A i j s * V j r := Finset.sum_comm_cycle.symm
    _ = _ := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      change _ = ∑ i, conj (V i l) * ∑ j, (∑ s, A i j s) * V j r
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 3300000 in
/-- An ambient positive definite dipole plus quadrupole test gives a
positive definite restricted quadrupole on an isometric family of
linear combinations annihilated by the tested dipole. -/
theorem compressedFragmentQuadrupoleTest_posDef_of_combined_on_dipoleKernel
    {k : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side))
    (u : a → sobolevGraphClosure k) (v : b → sobolevGraphClosure k) (V : Matrix a b ℂ)
    (hV : Vᴴ * V = 1) (hFamily : ∀ j, v j = ∑ i, V i j • u i)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (d : Spatial) (L : M →ₗ[ℝ] ℝ) :
    let D := bodyFrameDipoleGroundPencil m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
      u (fun i => (d i : ℂ))
    let Q := bodyFrameChargeQuadrupole m ν side Z (k := k)
    (D + compressedFragmentQuadrupoleTest Q L u).PosDef → D * V = 0 →
      (compressedFragmentQuadrupoleTest Q L v).PosDef := by
  intro D Q hPos hKernel
  have hInjective : Function.Injective V.mulVec := by
    apply Function.LeftInverse.injective (g := Vᴴ.mulVec)
    intro x
    rw [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hRestricted := hPos.conjTranspose_mul_mul_same hInjective
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc Vᴴ D V, hKernel, Matrix.mul_zero, zero_add] at hRestricted
  rw [compressedFragmentQuadrupoleTest_basisCombination m ν side Z u v V hFamily hk hkN hu L]
  exact hRestricted

end Isomerization
