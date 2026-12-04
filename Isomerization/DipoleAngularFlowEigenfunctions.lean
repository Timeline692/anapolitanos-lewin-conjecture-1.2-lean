import Isomerization.AngularHarmonicFlowEigenfunctions
import Isomerization.GroundQuarticAngular

open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

noncomputable section
namespace Isomerization

/-- The physical Coulomb bilinear pairing of two dipoles in direction `e`. -/
def coulombDipoleBilinear (e : Spatial) : Spatial →L[ℝ] Spatial →L[ℝ] ℝ :=
  let innerMap : Spatial →L[ℝ] Spatial →L[ℝ] ℝ := innerSL ℝ
  innerMap - (3 : ℝ) • ((innerMap e).smulRight (innerMap e))

@[simp] theorem coulombDipoleBilinear_apply (e x y : Spatial) :
    coulombDipoleBilinear e x y = dipoleDipoleCoefficient e x y := by
  change ⟪x, y⟫_ℝ - 3 * (⟪e, x⟫_ℝ * ⟪e, y⟫_ℝ) = ⟪x, y⟫_ℝ - 3 * ⟪e, x⟫_ℝ * ⟪e, y⟫_ℝ
  ring

namespace AngularFlowEigenfunction

/-- Finite sums preserve the rotation flow eigenvalue when all summands
have that eigenvalue. -/
def sum {G κ I : Type*} [Group G] [TopologicalSpace G] [Fintype κ] [Fintype I]
    {flow : κ → ℝ → G} {w : κ → ℝ} {eigenvalue : ℝ} {f : I → G → ℝ}
    (h : ∀ i, AngularFlowEigenfunction flow w eigenvalue (f i)) :
    AngularFlowEigenfunction flow w eigenvalue (fun x => ∑ i, f i x) := by
  refine ⟨fun k x => ∑ i, (h i).d₁ k x, fun k x => ∑ i, (h i).d₂ k x,
    continuous_finset_sum _ (fun i _ => (h i).continuous_f),
    fun k => continuous_finset_sum _ (fun i _ => (h i).continuous_d₁ k),
    fun k => continuous_finset_sum _ (fun i _ => (h i).continuous_d₂ k),
    fun k x => HasDerivAt.fun_sum (fun i _ => (h i).first k x),
    fun k x => HasDerivAt.fun_sum (fun i _ => (h i).second k x), ?_⟩
  intro x
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (h i).eigen x

end AngularFlowEigenfunction

namespace SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem trace_spatialHessianMatrix_linear (l : Spatial →L[ℝ] ℝ) (x : Spatial) :
    (spatialHessianMatrix l x).trace = 0 := by
  have h : fderiv ℝ (fun y => l y) = fun _ => l := funext fun _ => l.fderiv
  simp [spatialHessianMatrix, h, Matrix.trace, Matrix.diag]

private def dipolePair_flowEigenfunction (F : Spatial →L[ℝ] Spatial →L[ℝ] ℝ) (A B : Spatial) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (4 / 3)
      (fun U : Frames => F (toIsometry U.1 A) (toIsometry U.2 B)) := by
  by_cases h : A = 0 ∨ B = 0
  · have hZero (U : Frames) : F (toIsometry U.1 A) (toIsometry U.2 B) = 0 := by
      rcases h with rfl | rfl <;> simp
    refine ⟨0, 0, ?_, fun _ => continuous_const, fun _ => continuous_const, ?_, ?_, ?_⟩
    · simpa only [hZero] using (continuous_const : Continuous (fun _ : Frames => (0 : ℝ)))
    · intro k U
      simpa only [hZero, Pi.zero_apply] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    · intro k U
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · intro U
      simp [hZero]
  · push_neg at h
    have hF : ContDiff ℝ 2 (fun p : Spatial × Spatial => F p.1 p.2) := F.isBoundedBilinearMap.contDiff
    have hEig := biharmonicDirectional_flowEigenfunction (n := 1) (m := 1) (fun p => F p.1 p.2) hF
      (fun a b t _ => by simp) (fun a b t _ => by simp)
      (fun a b => trace_spatialHessianMatrix_linear (F.flip b) a)
      (fun a b => trace_spatialHessianMatrix_linear (F a) b) A B h.1 h.2
    convert hEig using 1
    norm_num

/-- The angular function of a finite dipole pairing array. Real signs can
be incorporated into either array by scalar multiplication. -/
def jointDipoleAngular {I : Type*} [Fintype I]
    (F : Spatial →L[ℝ] Spatial →L[ℝ] ℝ) (A B : I → Spatial) (U : Frames) : ℝ :=
  ∑ i, F (toIsometry U.1 (A i)) (toIsometry U.2 (B i))

/-- The actual dipole--dipole angular function has eigenvalue `4 / 3` for
the same weighted product rotation flow as the quadrupole term. -/
def jointDipoleAngular_flowEigenfunction {I : Type*} [Fintype I]
    (F : Spatial →L[ℝ] Spatial →L[ℝ] ℝ) (A B : I → Spatial) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (4 / 3)
      (jointDipoleAngular F A B) :=
  AngularFlowEigenfunction.sum (fun i => dipolePair_flowEigenfunction F (A i) (B i))

end SpatialSO3

open SpatialSO3

set_option maxHeartbeats 3500000 in
/-- The actual rotated second multipole coefficient on a neutral product
ground-space family is a finite pairing of physical body-frame dipoles. -/
theorem bodyFrameMultipoleMatrixCoefficient_second_re_eq_jointDipole_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let κ := Spins n × (ι × ι)
    ∃ A B : κ ⊕ κ → Spatial, ∀ U : SpatialSO3 × SpatialSO3,
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 2).re =
        jointDipoleAngular (coulombDipoleBilinear e) A B U := by
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let κ := Spins n × (ι × ι)
  let D₁ : X → Spatial := bodyFrameChargeDipole m ν false Z₁
  let D₂ : Y → Spatial := bodyFrameChargeDipole m ν true Z₂
  let f (i : κ) : X → ℂ := bodyFrameProductWeightLeft S u z z' i.1 i.2
  let g (i : κ) : Y → ℂ := bodyFrameProductWeightRight S v i.1 i.2
  let A : κ ⊕ κ → Spatial := Sum.elim
    (fun i => ∫ x, (f i x).re • D₁ x) (fun i => ∫ x, (f i x).im • D₁ x)
  let B : κ ⊕ κ → Spatial := Sum.elim
    (fun i => ∫ y, (g i y).re • D₂ y) (fun i => -(∫ y, (g i y).im • D₂ y))
  obtain ⟨hD₁, C₁, hC₁, hGrowth₁⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z₁ S.card
  obtain ⟨hD₂, C₂, hC₂, hGrowth₂⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z₂ (n - S.card)
  have hL (i : κ) : Integrable (fun x => (f i x).re • D₁ x) ∧
      Integrable (fun x => (f i x).im • D₁ x) :=
    integrable_ground_weighted_multipole _ Z₁ h₁ hNeutral₁.le _ _ (hu i.2.1) (hu i.2.2)
      (electronicClusterSpinSplit S i.1).1 (z i.2.1) (z' i.2.2) D₁ hD₁ hC₁ 1 hGrowth₁
  have hR (i : κ) : Integrable (fun y => (g i y).re • D₂ y) ∧
      Integrable (fun y => (g i y).im • D₂ y) := by
    simpa only [g, bodyFrameProductWeightRight, one_mul] using
      integrable_ground_weighted_multipole _ Z₂ h₂ hNeutral₂.le _ _ (hv i.2.1) (hv i.2.2)
        (electronicClusterSpinSplit S i.1).2 1 1 D₂ hD₂ hC₂ 1 hGrowth₂
  refine ⟨A, B, fun U => ?_⟩
  let L := coulombDipoleBilinear e
  let L₁ := (toIsometry U.1).toLinearIsometry.toContinuousLinearMap
  let L₂ := (toIsometry U.2).toLinearIsometry.toContinuousLinearMap
  let F := (L.flip.comp L₂).flip.comp L₁
  let K (p : X × Y) := bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂
    (toIsometry U.1) (toIsometry U.2) (fun w => coulombMultipoleCoeff e w 2) p
  let W (s : Spins n) (p : X × Y) :=
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
  have hK (p : X × Y) : K p = F (D₁ p.1) (D₂ p.2) := by
    dsimp only [K]
    rw [bodyFrameRotatedCrossKernelSum_dipole _ _ _ _ _ _ _ _ hNeutral₁ hNeutral₂]
    change dipoleDipoleCoefficient e _ _ = L (toIsometry U.1 (D₁ p.1)) (toIsometry U.2 (D₂ p.2))
    rw [coulombDipoleBilinear_apply]
    simp only [D₁, D₂, bodyFrameChargeDipole, bodyFrameChargeDipole_eq]
  have hW (s : Spins n) (p : X × Y) : W s p = ∑ ij : ι × ι, f (s, ij) p.1 * g (s, ij) p.2 :=
    bodyFrameProductSum_cross_eq_sum_weights S u v z z' s p.1 p.2
  have hInt (i : κ) : Integrable (fun p : X × Y =>
      (F (D₁ p.1) (D₂ p.2) : ℂ) * (f i p.1 * g i p.2)) := by
    rw [Measure.volume_eq_prod]
    exact integrable_bilinear_mul_complex_prod F D₁ D₂ (f i) (g i)
      (hL i).1 (hL i).2 (hR i).1 (hR i).2
  have hFull (s : Spins n) : Integrable (fun p : X × Y =>
      (K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p) := by
    simp_rw [mul_assoc]
    change Integrable (fun p : X × Y => (K p : ℂ) * W s p)
    simp_rw [hW, hK, Finset.mul_sum]
    exact integrable_finset_sum _ (fun ij _ => hInt (s, ij))
  have hRe (s : Spins n) (p : X × Y) :
      ((K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p).re =
      ∑ ij : ι × ι, F (D₁ p.1) (D₂ p.2) * (f (s, ij) p.1 * g (s, ij) p.2).re := by
    rw [mul_assoc]
    change ((K p : ℂ) * W s p).re = _
    rw [hK, hW]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, Finset.mul_sum]
  rw [bodyFrameMultipoleMatrixCoefficient_rotate]
  change (∑ s : Spins n, ∫ p : X × Y,
      (K p : ℂ) * conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p).re =
    jointDipoleAngular L A B U
  rw [Complex.re_sum, jointDipoleAngular, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hIntegral := integral_re (hFull s)
  simp only [RCLike.re_eq_complex_re, hRe] at hIntegral
  rw [← hIntegral]
  have hIntRe (ij : ι × ι) : Integrable (fun p : X × Y =>
      F (D₁ p.1) (D₂ p.2) * (f (s, ij) p.1 * g (s, ij) p.2).re) := by
    rw [Measure.volume_eq_prod]
    exact integrable_bilinear_mul_re_prod F D₁ D₂ (f (s, ij)) (g (s, ij))
      (hL (s, ij)).1 (hL (s, ij)).2 (hR (s, ij)).1 (hR (s, ij)).2
  rw [integral_finset_sum _ fun ij _ => hIntRe ij, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Measure.volume_eq_prod, integral_bilinear_mul_re_prod F D₁ D₂ (f (s, ij)) (g (s, ij))
    (hL (s, ij)).1 (hL (s, ij)).2 (hR (s, ij)).1 (hR (s, ij)).2]
  change F _ _ - F _ _ = F (A (.inl (s, ij))) (B (.inl (s, ij))) +
    F (A (.inr (s, ij))) (B (.inr (s, ij)))
  simp only [A, B, Sum.elim_inl, Sum.elim_inr, map_neg, sub_eq_add_neg]

/-- The true second multipole matrix coefficient on neutral fragment ground
families is a rotation flow eigenfunction of bidegree `(1,1)`. -/
def bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (4 / 3)
      (fun U : SpatialSO3 × SpatialSO3 =>
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
          (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
          (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
          (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 2).re) := by
  let h := bodyFrameMultipoleMatrixCoefficient_second_re_eq_jointDipole_of_ground
    m ν Z₁ Z₂ S u v z z' e h₁ h₂ hNeutral₁ hNeutral₂ hu hv
  let A := Classical.choose h
  let B := Classical.choose (Classical.choose_spec h)
  have hEq := funext (Classical.choose_spec (Classical.choose_spec h))
  rw [hEq]
  exact jointDipoleAngular_flowEigenfunction (coulombDipoleBilinear e) A B

end Isomerization
