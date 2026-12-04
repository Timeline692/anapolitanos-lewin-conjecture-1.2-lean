import Isomerization.NeutralRayleighContinuity
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity
import Isomerization.GroundExteriorCoulombHarmonic

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

noncomputable section
namespace Isomerization

private theorem bodyFrameMultipoleMatrixCoefficient_scale_right
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (t : ℂ) (e : Spatial) (k : Fin 6) :
    bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v z (fun j => t * z' j) e k =
      t * bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v z z' e k := by
  have hValue (s : Spins n) (p : Positions S.card × Positions (n - S.card)) :
      bodyFrameProductSumValue S u v (fun j => t * z' j) s p =
        t * bodyFrameProductSumValue S u v z' s p := by
    simp only [bodyFrameProductSumValue, Finset.mul_sum, mul_assoc]
  simp only [bodyFrameMultipoleMatrixCoefficient, Finset.mul_sum, hValue]
  exact Finset.sum_congr rfl fun s _ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)

open private integral_weighted_ground_sum_eq_matrix from Isomerization.NeutralRayleighContinuity in
open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 7800000 in
/-- The exact real Rayleigh multipole coefficient is jointly continuous in
the physical unit separation direction and the finite ground product
coefficients at fixed fragment shapes. -/
theorem continuous_bodyFrameMultipoleMatrixCoefficient_real_diagonal_joint
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (c : Bool → Spatial)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (_ : 0 < S.card) (_ : 0 < n - S.card)
      (_ : S.card ≤ (nuclearFragment m ν false).electrons)
      (_ : n - S.card ≤ (nuclearFragment m ν true).electrons)
      (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (_ : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
      (_ : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) (k : Fin 6),
    Continuous (fun p : {e : Spatial // ‖e‖ = 1} × EuclideanSpace ℂ ι =>
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v
        (fun i => p.2 i) (fun i => p.2 i) p.1.val k).re) := by
  classical
  intro S hn₁ hn₂ h₁ h₂ u v hu hv k
  let Dir := {e : Spatial // ‖e‖ = 1}
  let W := EuclideanSpace ℂ ι
  let X := Positions S.card × Positions (n - S.card)
  let b (i j : ι) : ℂ := EuclideanSpace.single i 1 j
  let f (s : Spins n) (i : ι) (p : X) :=
    let t := electronicClusterSpinSplit S s
    (u i).val (t.1, none) p.1 * (v i).val (t.2, none) p.2
  let K (e : Dir) (p : X) := (bodyFrameCrossKernelSum m ν Z₁ Z₂
    (fun w => coulombMultipoleCoeff e.val w k) p : ℂ)
  let M (e : Dir) (i j : ι) := bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (b i) (b j) e.val k
  have hb (s : Spins n) (p : X) (i : ι) :
      bodyFrameProductSumValue S u v (b i) s p = f s i p := by
    simp [b, f, bodyFrameProductSumValue, EuclideanSpace.single_apply]
  have hMatrix (e : Dir) (z : W) :
      bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z i) e.val k =
        ∑ i, ∑ j, (conj (z i) * z j) * M e i j := by
    have hInt (s : Spins n) (i j : ι) : Integrable (fun p : X => K e p * conj (f s i p) * f s j p) := by
      have h := integrable_bodyFrameMultipoleMatrixCoefficient_ground m Y ν Z₁ Z₂ c hY₁ hY₂ σ e.val
        e.property.le u v hn₁ hn₂ h₁ h₂ hu hv (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (by simp) (by simp) s k
      change Integrable (fun p : X => K e p * conj (bodyFrameProductSumValue S u v (b i) s p) *
        bodyFrameProductSumValue S u v (b j) s p) at h
      simpa only [hb] using h
    calc
      _ = ∑ s : Spins n, ∑ i, ∑ j, (conj (z i) * z j) *
          (∫ p : X, K e p * conj (f s i p) * f s j p) := by
        apply Finset.sum_congr rfl
        intro s _
        exact integral_weighted_ground_sum_eq_matrix (K e) (f s) (fun i => z i) (fun i => z i) (hInt s)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simp only [M, bodyFrameMultipoleMatrixCoefficient, hb, ← Finset.mul_sum, K]
        rfl
  have hContRe (a b : ι → ℂ) :
      Continuous (fun e : Dir => (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v a b e.val k).re) := by
    refine ((contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S 1 1 u v a b k).continuous.comp
      continuous_subtype_val).congr ?_
    intro e
    simpa only [rotateConfiguration_one, rotateClosedForm_one] using
      bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S 1 1 u v a b
        hn₁ hn₂ h₁ h₂ hu hv k e.val e.property
  have hM (i j) : Continuous (fun e : Dir => M e i j) := by
    have hIm : Continuous (fun e : Dir => (M e i j).im) := by
      refine (hContRe (b i) (fun l => -Complex.I * b j l)).congr ?_
      intro e
      rw [bodyFrameMultipoleMatrixCoefficient_scale_right]
      simp [Complex.mul_re, M]
    exact ((Complex.continuous_ofReal.comp (hContRe (b i) (b j))).add
      ((Complex.continuous_ofReal.comp hIm).mul continuous_const)).congr fun e => Complex.re_add_im (M e i j)
  simp_rw [hMatrix]
  apply Complex.continuous_re.comp
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ i).comp continuous_snd)).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd)).mul ((hM i j).comp continuous_fst)

end Isomerization
