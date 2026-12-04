import Isomerization.GroundQuadrupoleMomentSeparation
import Isomerization.IndependentMixedChargeGround

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

set_option maxHeartbeats 5500000 in
/-- Physical fragment density means agree with the same linear tests of the
compressed quadrupole matrices used in the finite-dimensional separation. -/
theorem fragmentCoefficientDensity_integral_test_eq_compressed
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (hn : 0 < n) (hNe : n ≤ m.electrons)
    (u : ι → sobolevGraphClosure n) (hu : ∀ i, IsClosedFragmentGroundMinimizer m Y n (u i))
    (z : ι → ℂ) (K : Positions n → M) (hK : Continuous K) {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ 2) (L : M →ₗ[ℝ] ℝ) :
    let A := compressedFragmentQuadrupoleTest K L u
    L (∫ x, fragmentCoefficientDensity u z x • K x) = (star z ⬝ᵥ A *ᵥ z).re := by
  intro A
  let L' := L.toContinuousLinearMap
  let f (s : Spins n) (i : ι) (x : Positions n) := z i * (u i).val (s, none) x
  let G (s : Spins n) (i j : ι) (x : Positions n) := conj (f s i x) * f s j x * (L (K x) : ℂ)
  let Entry (s : Spins n) (i j : ι) (x : Positions n) :=
    conj ((u i).val (s, none) x) * (u j).val (s, none) x * (L (K x) : ℂ)
  have hEntry (i j : ι) : A i j = ∑ s, ∫ x, Entry s i j x := rfl
  have hTerm (s : Spins n) (i j : ι) : Integrable (G s i j) := by
    have hPair := integrable_ground_weighted_multipole m Y hn hNe _ _ (hu i) (hu j) s (z i) (z j)
      K hK hC 2 hGrowth
    apply Integrable.re_im_iff.mp
    constructor
    · exact (L'.integrable_comp hPair.1).congr (Filter.Eventually.of_forall fun x => by
        change L' ((conj (f s i x) * f s j x).re • K x) = (G s i j x).re
        rw [map_smul, smul_eq_mul]
        change (conj (f s i x) * f s j x).re * L (K x) =
          (conj (f s i x) * f s j x * (L (K x) : ℂ)).re
        conv_rhs => rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
    · exact (L'.integrable_comp hPair.2).congr (Filter.Eventually.of_forall fun x => by
        change L' ((conj (f s i x) * f s j x).im • K x) = (G s i j x).im
        rw [map_smul, smul_eq_mul]
        change (conj (f s i x) * f s j x).im * L (K x) =
          (conj (f s i x) * f s j x * (L (K x) : ℂ)).im
        conv_rhs => rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add])
  have hInt : Integrable (fun x => fragmentCoefficientDensity u z x • K x) := by
    simpa using integrable_mixedFragmentCoefficientDensity_smul_of_ground m Y hn hNe u hu
      (fun _ : Unit => z) (fun _ => 1) K hK hC 2 hGrowth
  have hPoint (x : Positions n) : L' (fragmentCoefficientDensity u z x • K x) =
      ∑ s, ∑ i, ∑ j, (G s i j x).re := by
    have hNorm (s : Spins n) : ‖∑ i, f s i x‖ ^ 2 =
        ∑ i, ∑ j, (conj (f s i x) * f s j x).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
        Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
      simp only [Finset.mul_sum, Complex.re_sum]
    rw [map_smul, smul_eq_mul]
    change (∑ s, ‖∑ i, f s i x‖ ^ 2) * L (K x) = _
    simp only [hNorm, Finset.sum_mul, G, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hIntegral (s : Spins n) (i j : ι) :
      (∫ x, G s i j x) = conj (z i) * (∫ x, Entry s i j x) * z j := by
    rw [← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [G, f, Entry, map_mul]
      ring)
  change L' (∫ x, fragmentCoefficientDensity u z x • K x) = _
  rw [← L'.integral_comp_comm hInt]
  simp_rw [hPoint]
  have hReal (s : Spins n) (i j : ι) : Integrable (fun x => (G s i j x).re) := (hTerm s i j).re
  rw [integral_finset_sum _ (fun s _ => integrable_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => hReal s i j)]
  have hInner (s : Spins n) : (∫ x, ∑ i, ∑ j, (G s i j x).re) =
      ∑ i, ∑ j, ∫ x, (G s i j x).re := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hReal s i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finset_sum _ fun j _ => hReal s i j
  simp_rw [hInner]
  have hRe (s : Spins n) (i j : ι) : (∫ x, (G s i j x).re) = (∫ x, G s i j x).re :=
    integral_re (hTerm s i j)
  simp_rw [hRe, hIntegral, ← Complex.re_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hEntry, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => mul_assoc _ _ _

set_option maxHeartbeats 5000000 in
/-- The coordinate vector of a physical mixed fragment mean lies in the
convex hull of the compressed unit-vector expectations. -/
theorem mixedFragmentCoefficientDensity_mem_convexHull_compressedQuadrupole
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (Y : Configuration m) (hn : 0 < n) (hNe : n ≤ m.electrons)
    (u : ι → sobolevGraphClosure n) (hu : ∀ i, IsClosedFragmentGroundMinimizer m Y n (u i))
    (z : κ → EuclideanSpace ℂ ι) (α : κ → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hα : ∀ i, 0 ≤ α i) (hα₁ : ∑ i, α i = 1)
    (K : Positions n → M) (hK : Continuous K) {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ 2) :
    let Q := ∫ x, (∑ i, α i * fragmentCoefficientDensity u (fun j => z i j) x) • K x
    (fun l : Fin 3 × Fin 3 => Q l.1 l.2) ∈ convexHull ℝ
      (pureMomentExpectations (compressedFragmentQuadrupoleCoordinates K u)) := by
  intro Q
  let F (i : κ) (x : Positions n) := fragmentCoefficientDensity u (fun j => z i j) x • K x
  let A := compressedFragmentQuadrupoleCoordinates K u
  have hF (i : κ) : Integrable (F i) := by
    simpa using integrable_mixedFragmentCoefficientDensity_smul_of_ground m Y hn hNe u hu
      (fun _ : Unit => fun j => z i j) (fun _ => 1) K hK hC 2 hGrowth
  have hQ : Q = ∑ i, α i • ∫ x, F i x := by
    change (∫ x, (∑ i, α i * fragmentCoefficientDensity u (fun j => z i j) x) • K x) = _
    have hPoint (x : Positions n) :
        (∑ i, α i * fragmentCoefficientDensity u (fun j => z i j) x) • K x =
          ∑ i, α i • F i x := by
      simp only [F, smul_smul, Finset.sum_smul]
    simp_rw [hPoint]
    rw [integral_finset_sum _ (fun i _ => (hF i).fun_smul (α i))]
    simp only [integral_smul]
  refine mem_convexHull_of_exists_fintype α (compressedMomentExpectation A ∘ z) hα hα₁
    (fun i => ⟨z i, by simpa only [Metric.mem_sphere, dist_zero_right] using hz i, rfl⟩) ?_
  funext l
  have hEntry (i : κ) : (∫ x, F i x) l.1 l.2 = compressedMomentExpectation A (z i) l :=
    fragmentCoefficientDensity_integral_test_eq_compressed m Y hn hNe u hu (fun j => z i j)
      K hK hC hGrowth (Matrix.entryLinearMap ℝ ℝ l.1 l.2)
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, hQ, Matrix.sum_apply,
    Matrix.smul_apply, hEntry]

end Isomerization
