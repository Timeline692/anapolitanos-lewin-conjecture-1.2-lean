import Isomerization.DipoleBodyTensor
import Isomerization.GroundMixedDipoleProductConnectivity
import Isomerization.GroundCapDipoleSeparation
import Isomerization.GroundMixedAxialDensityMoments
import Isomerization.PositiveCompressedMomentPair

open MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix

noncomputable section
namespace Isomerization

open SpatialSO3

/-- Two proper orientations extract an arbitrary separated pair of
unit dipole tests from the fixed-axis physical Coulomb interaction. -/
theorem exists_dipoleDipoleCoefficient_halfTurn_test
    (axis₀ d e : UnitSpatialSphere) :
    ∃ U V V' : SpatialSO3, ∀ x y,
      dipoleDipoleCoefficient axis₀.val (toIsometry U x) (toIsometry V y) +
        dipoleDipoleCoefficient axis₀.val (toIsometry U x) (toIsometry V' y) =
        -4 * ⟪d.val, x⟫_ℝ * ⟪e.val, y⟫_ℝ := by
  let e₀ : UnitSpatialSphere := ⟨dipoleDirectionAxis 0,
    by simpa only [Metric.mem_sphere, dist_zero_right] using norm_dipoleDirectionAxis 0⟩
  obtain ⟨W, hW⟩ := axis_surjective e₀ axis₀
  obtain ⟨A, hA⟩ := axis_surjective d e₀
  obtain ⟨B, hB⟩ := axis_surjective e e₀
  have hW' : toIsometry W (dipoleDirectionAxis 0) = axis₀.val := congrArg Subtype.val hW
  have hA' : toIsometry A d.val = dipoleDirectionAxis 0 := congrArg Subtype.val hA
  have hB' : toIsometry B e.val = dipoleDirectionAxis 0 := congrArg Subtype.val hB
  have hFirst (x : Spatial) : (toIsometry A x) 0 = ⟪d.val, x⟫_ℝ := by
    calc
      _ = ⟪dipoleDirectionAxis 0, toIsometry A x⟫_ℝ :=
        (EuclideanSpace.basisFun_inner (Fin 3) ℝ (toIsometry A x) 0).symm
      _ = _ := by rw [← hA', (toIsometry A).inner_map_map]
  have hSecond (x : Spatial) : (toIsometry B x) 0 = ⟪e.val, x⟫_ℝ := by
    calc
      _ = ⟪dipoleDirectionAxis 0, toIsometry B x⟫_ℝ :=
        (EuclideanSpace.basisFun_inner (Fin 3) ℝ (toIsometry B x) 0).symm
      _ = _ := by rw [← hB', (toIsometry B).inner_map_map]
  have hRotate (x y : Spatial) :
      dipoleDipoleCoefficient axis₀.val (toIsometry W x) (toIsometry W y) =
        dipoleDipoleCoefficient (dipoleDirectionAxis 0) x y := by
    rw [← hW']
    simp only [dipoleDipoleCoefficient, (toIsometry W).inner_map_map]
  refine ⟨W * A, W * B, W * (saddleHalfTurn12 * B), fun x y => ?_⟩
  simp only [toIsometry_mul]
  change dipoleDipoleCoefficient axis₀.val (toIsometry W (toIsometry A x)) (toIsometry W (toIsometry B y)) +
    dipoleDipoleCoefficient axis₀.val (toIsometry W (toIsometry A x))
      (toIsometry W (dipoleBodyHalfTurn (toIsometry B y))) = _
  rw [hRotate, hRotate, dipoleDipoleCoefficient_add_halfTurn, hFirst, hSecond]

private theorem complexCoulombAxial_real_eq_inner (d x : Spatial) :
    complexCoulombAxial (fun i => (d i : ℂ)) x = (⟪d, x⟫_ℝ : ℂ) := by
  rw [complexCoulombAxial, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

private theorem bodyFrameComplexAxialChargeMoment_one_real
    {k : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b)) (d : Spatial) (p : Positions k) :
    bodyFrameComplexAxialChargeMoment m ν b Z (LinearIsometryEquiv.refl ℝ Spatial)
      (fun i => (d i : ℂ)) 1 p = (⟪d, bodyFrameChargeDipole m ν b Z p⟫_ℝ : ℂ) := by
  simp only [bodyFrameComplexAxialChargeMoment, complexCoulombChargeMoment, LinearIsometryEquiv.coe_refl,
    id_eq, pow_one, complexCoulombAxial_real_eq_inner, bodyFrameChargeDipole, chargeDipole,
    inner_sum, real_inner_smul_right, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem sum_dipole_spin_integral_eq_pencil
    {k : ℕ} {ι : Type*} (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b)) (u : ι → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (d : Spatial) (i j : ι) :
    (∑ s : Spins k, ∫ x, (conj ((u i).val (s, none) x) * (u j).val (s, none) x) *
      (⟪d, bodyFrameChargeDipole m ν b Z x⟫_ℝ : ℂ)) =
    bodyFrameDipoleGroundPencil m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u (fun l => (d l : ℂ)) i j := by
  rw [← bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν b Z _ hk hNe u hu]
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  exact ae_of_all _ fun x => congrArg
    ((conj ((u i).val (s, none) x) * (u j).val (s, none) x) * ·)
    (bodyFrameComplexAxialChargeMoment_one_real m ν b Z d x).symm

set_option maxHeartbeats 9500000 in
/-- At the two half-turn frames, the actual entrance coefficient gives
minus four times the real expectation of the two separated dipole tests. -/
theorem bodyFrameGroundQuadratic_halfTurn_eq_compressed
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (axis₀ d e : UnitSpatialSphere) (U V V' : SpatialSO3)
    (hHalf : ∀ x y,
      dipoleDipoleCoefficient axis₀.val (toIsometry U x) (toIsometry V y) +
        dipoleDipoleCoefficient axis₀.val (toIsometry U x) (toIsometry V' y) =
        -4 * ⟪d.val, x⟫_ℝ * ⟪e.val, y⟫_ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let H (V : SpatialSO3) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) (toIsometry U) Z₁)
      (rotateConfiguration (nuclearFragment m ν true) (toIsometry V) Z₂) S
      (fun i => rotateClosedForm S.card (toIsometry U) (u i))
      (fun i => rotateClosedForm (n - S.card) (toIsometry V) (v i))
      z z' axis₀.val 2).re
    let A := bodyFrameDipoleGroundPencil m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
      u (fun i => (d.val i : ℂ))
    let B := bodyFrameDipoleGroundPencil m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
      v (fun i => (e.val i : ℂ))
    H V + H V' = -4 * ∑ i, ∑ j, (conj (z i) * A i j * z' j * B i j).re := by
  intro H A B
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let D : X → Spatial := bodyFrameChargeDipole m ν false Z₁
  let E : Y → Spatial := bodyFrameChargeDipole m ν true Z₂
  let f (s : Spins n) (ij : ι × ι) := bodyFrameProductWeightLeft S u z z' s ij
  let g (s : Spins n) (ij : ι × ι) := bodyFrameProductWeightRight S v s ij
  let K (R : SpatialSO3) (p : X × Y) := bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂
    (toIsometry U) (toIsometry R) (fun x => coulombMultipoleCoeff axis₀.val x 2) p
  let ψ (s : Spins n) (p : X × Y) :=
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
  let dF (s : Spins n) (ij : ι × ι) (x : X) := f s ij x * (⟪d.val, D x⟫_ℝ : ℂ)
  let eG (s : Spins n) (ij : ι × ι) (y : Y) := g s ij y * (⟪e.val, E y⟫_ℝ : ℂ)
  have hψ (s : Spins n) (p : X × Y) : ψ s p = ∑ ij, f s ij p.1 * g s ij p.2 :=
    bodyFrameProductSum_cross_eq_sum_weights S u v z z' s p.1 p.2
  have hK (R : SpatialSO3) (p : X × Y) :
      K R p = dipoleDipoleCoefficient axis₀.val (toIsometry U (D p.1)) (toIsometry R (E p.2)) := by
    unfold K
    rw [bodyFrameRotatedCrossKernelSum_dipole _ _ _ _ _ _ _ _ hN₁ hN₂]
    simp only [D, E, bodyFrameChargeDipole, bodyFrameChargeDipole_eq]
  have hDF (s : Spins n) (ij : ι × ι) : Integrable (dF s ij) := by
    simpa only [dF, D, bodyFrameComplexAxialChargeMoment_one_real] using
      integrable_ground_bodyFrameComplexAxialChargeMoment m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
        h₁ hN₁.le _ _ (hu ij.1) (hu ij.2) (electronicClusterSpinSplit S s).1
        (z ij.1) (z' ij.2) (fun i => (d.val i : ℂ)) 1
  have hEG (s : Spins n) (ij : ι × ι) : Integrable (eG s ij) := by
    simpa only [eG, E, bodyFrameComplexAxialChargeMoment_one_real, g, bodyFrameProductWeightRight, one_mul] using
      integrable_ground_bodyFrameComplexAxialChargeMoment m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
        h₂ hN₂.le _ _ (hv ij.1) (hv ij.2) (electronicClusterSpinSplit S s).2 1 1
        (fun i => (e.val i : ℂ)) 1
  obtain ⟨hContD, C, hC, hGrowthD⟩ := continuous_and_polynomialGrowth_bodyFrameDipole m ν false Z₁ S.card
  obtain ⟨hContE, B₀, hB₀, hGrowthE⟩ :=
    continuous_and_polynomialGrowth_bodyFrameDipole m ν true Z₂ (n - S.card)
  have hInt (R : SpatialSO3) (s : Spins n) : Integrable (fun p => (K R p : ℂ) * ψ s p) := by
    let L₁ := (toIsometry U).toLinearIsometry.toContinuousLinearMap
    let L₂ := (toIsometry R).toLinearIsometry.toContinuousLinearMap
    let L := ((coulombDipoleBilinear axis₀.val).flip.comp L₂).flip.comp L₁
    have hL (p : X × Y) : K R p = L (D p.1) (E p.2) := by
      simpa only [L, L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        coulombDipoleBilinear_apply] using hK R p
    simp only [hψ, hL, Finset.mul_sum]
    rw [Measure.volume_eq_prod]
    apply integrable_finset_sum
    intro ij _
    have hf := integrable_ground_weighted_multipole _ Z₁ h₁ hN₁.le _ _ (hu ij.1) (hu ij.2)
      (electronicClusterSpinSplit S s).1 (z ij.1) (z' ij.2) D hContD hC 1 hGrowthD
    have hg := integrable_ground_weighted_multipole _ Z₂ h₂ hN₂.le _ _ (hv ij.1) (hv ij.2)
      (electronicClusterSpinSplit S s).2 1 1 E hContE hB₀ 1 hGrowthE
    apply integrable_bilinear_mul_complex_prod L D E (f s ij) (g s ij) hf.1 hf.2
    · simpa only [g, bodyFrameProductWeightRight, one_mul] using hg.1
    · simpa only [g, bodyFrameProductWeightRight, one_mul] using hg.2
  have hEval (R : SpatialSO3) : H R = (∑ s : Spins n, ∫ p : X × Y, (K R p : ℂ) * ψ s p).re := by
    unfold H
    rw [bodyFrameMultipoleMatrixCoefficient_rotate]
    simp only [K, ψ, mul_assoc]
    rfl
  have hPair (s : Spins n) (p : X × Y) : (K V p : ℂ) * ψ s p + (K V' p : ℂ) * ψ s p =
      (-4 : ℂ) * ∑ ij, dF s ij p.1 * eG s ij p.2 := by
    rw [← add_mul, ← Complex.ofReal_add, hK, hK, hHalf, hψ, Complex.ofReal_mul, Complex.ofReal_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [dF, eG]; ring
  have hFactor (s : Spins n) :
      (∫ p : X × Y, ∑ ij, dF s ij p.1 * eG s ij p.2) =
        ∑ ij, (∫ x, dF s ij x) * ∫ y, eG s ij y := by
    rw [Measure.volume_eq_prod, integral_finset_sum _ (fun ij _ => (hDF s ij).mul_prod (hEG s ij))]
    exact Finset.sum_congr rfl fun ij _ => integral_prod_mul (dF s ij) (eG s ij)
  let spin := electronicClusterSpinSplit S
  have hSpin (ij : ι × ι) :
      (∑ s : Spins n, (∫ x, dF s ij x) * ∫ y, eG s ij y) =
        conj (z ij.1) * A ij.1 ij.2 * z' ij.2 * B ij.1 ij.2 := by
    rw [← spin.symm.sum_comp, Fintype.sum_prod_type]
    let F (s : Spins S.card) := ∫ x, (conj ((u ij.1).val (s, none) x) *
      (u ij.2).val (s, none) x) * (⟪d.val, D x⟫_ℝ : ℂ)
    let G (t : Spins (n - S.card)) := ∫ y, (conj ((v ij.1).val (t, none) y) *
      (v ij.2).val (t, none) y) * (⟪e.val, E y⟫_ℝ : ℂ)
    have hA : (∑ s, F s) = A ij.1 ij.2 :=
      sum_dipole_spin_integral_eq_pencil m ν false Z₁ u h₁ hN₁.le hu d.val ij.1 ij.2
    have hB : (∑ t, G t) = B ij.1 ij.2 :=
      sum_dipole_spin_integral_eq_pencil m ν true Z₂ v h₂ hN₂.le hv e.val ij.1 ij.2
    have hFact (st : Spins S.card × Spins (n - S.card)) :
        (∫ x, dF (spin.symm st) ij x) = conj (z ij.1) * F st.1 * z' ij.2 := by
      rw [← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        have hs : electronicClusterSpinSplit S (spin.symm st) = st := spin.apply_symm_apply st
        calc
          _ = (conj (z ij.1 * (u ij.1).val (st.1, none) x) *
              (z' ij.2 * (u ij.2).val (st.1, none) x)) * (⟪d.val, D x⟫_ℝ : ℂ) :=
            congrArg (fun t : Spins S.card × Spins (n - S.card) =>
              (conj (z ij.1 * (u ij.1).val (t.1, none) x) *
                (z' ij.2 * (u ij.2).val (t.1, none) x)) * (⟪d.val, D x⟫_ℝ : ℂ)) hs
          _ = _ := by simp only [map_mul]; ring
    have hRight (st : Spins S.card × Spins (n - S.card)) :
        (∫ y, eG (spin.symm st) ij y) = G st.2 := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        have hs : electronicClusterSpinSplit S (spin.symm st) = st := spin.apply_symm_apply st
        exact congrArg (fun t : Spins S.card × Spins (n - S.card) =>
          (conj ((v ij.1).val (t.2, none) y) * (v ij.2).val (t.2, none) y) * (⟪e.val, E y⟫_ℝ : ℂ)) hs
    simp only [hFact, hRight, ← Finset.sum_mul, ← Finset.mul_sum, hA, hB]
  calc
    H V + H V' = (∑ s : Spins n, ∫ p : X × Y,
        (K V p : ℂ) * ψ s p + (K V' p : ℂ) * ψ s p).re := by
      rw [hEval, hEval, ← Complex.add_re, ← Finset.sum_add_distrib]
      exact congrArg Complex.re (Finset.sum_congr rfl fun s _ => (integral_add (hInt V s) (hInt V' s)).symm)
    _ = (-4 : ℝ) * (∑ ij : ι × ι, ∑ s : Spins n, (∫ x, dF s ij x) * ∫ y, eG s ij y).re := by
      simp_rw [hPair, integral_const_mul, hFactor, ← Finset.mul_sum, Finset.sum_comm (γ := ι × ι)]
      norm_num [Complex.mul_re]
    _ = _ := by simp only [hSpin, Complex.re_sum, Fintype.sum_prod_type]

set_option maxHeartbeats 3800000 in
/-- A positive definite dipole pencil tests strictly positively against
the physical mean dipole of every normalized finite ground ensemble. -/
theorem bodyFrameMixedMeanDipole_inner_pos_of_pencil_posDef
    {k : ℕ} {ι a : Type*} [Fintype ι] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b)) (u : ι → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → ι → ℂ) (hz : ∀ a, z a ≠ 0) (α : a → ℝ) (hα : ∀ a, 0 ≤ α a) (hWeight : ∑ a, α a = 1)
    (d : Spatial)
    (hP : (bodyFrameDipoleGroundPencil m ν b Z (LinearIsometryEquiv.refl ℝ Spatial)
      u (fun i => (d i : ℂ))).PosDef) :
    0 < ⟪d, ∫ x, (∑ a, α a * fragmentCoefficientDensity u (z a) x) • bodyFrameChargeDipole m ν b Z x⟫_ℝ := by
  let P := bodyFrameDipoleGroundPencil m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u (fun i => (d i : ℂ))
  let T (a : a) := (∑ ij : ι × ι, conj (z a ij.1) * P ij.1 ij.2 * z a ij.2).re
  have hT (a : a) : 0 < T a := by
    have hEq : (∑ ij : ι × ι, conj (z a ij.1) * P ij.1 ij.2 * z a ij.2) =
        star (z a) ⬝ᵥ P *ᵥ z a := by
      simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
      rfl
    rw [show T a = _ from congrArg Complex.re hEq]
    exact hP.re_dotProduct_pos (hz a)
  have hAny : ∃ a, 0 < α a := by
    by_contra! hn
    have hLe : ∑ a, α a ≤ 0 := Finset.sum_nonpos fun a _ => hn a
    linarith only [hLe, hWeight]
  obtain ⟨a₀, ha₀⟩ := hAny
  have hPos : 0 < ∑ a, α a * T a :=
    Finset.sum_pos' (fun a _ => mul_nonneg (hα a) (hT a).le)
      ⟨a₀, Finset.mem_univ _, mul_pos ha₀ (hT a₀)⟩
  have hEq := congrArg Complex.re
    (bodyFrameComplexAxialMixedMoment_one_eq_dipole m ν b Z hk hNe u hu α z (fun i => (d i : ℂ)))
  rw [complexCoulombAxial_real_eq_inner, Complex.ofReal_re] at hEq
  simp only [bodyFrameComplexAxialMixedMoment,
    bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν b Z _ hk hNe u hu,
    Complex.re_sum, Complex.re_ofReal_mul] at hEq
  simp only [T, Complex.re_sum] at hPos
  exact hPos.trans_eq hEq

set_option maxHeartbeats 9000000 in
/-- The actual quadratic entrance and mixed product reference cannot
be negatively proportional when both fragments have positive definite
dipole pencils in the shared body-frame test directions. -/
theorem mixedProductGroundQuadratic_not_negativeProportional_of_dipole_pencils
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (ψ : i × j → ℂ) (hψ : ψ ≠ 0)
    (z : a → i → ℂ) (hz : ∀ a, z a ≠ 0) (w : b → j → ℂ) (hw : ∀ b, w b ≠ 0)
    (α : a → ℝ) (β : b → ℝ) (hα : ∀ a, 0 ≤ α a) (hβ : ∀ b, 0 ≤ β b)
    (hWeight₁ : ∑ a, α a = 1) (hWeight₂ : ∑ b, β b = 1) (axis₀ d e : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons) (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hA : (bodyFrameDipoleGroundPencil m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
      u (fun i => (d.val i : ℂ))).PosDef)
    (hB : (bodyFrameDipoleGroundPencil m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
      v (fun i => (e.val i : ℂ))).PosDef) :
    let H (p : SpatialSO3 × SpatialSO3) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) (toIsometry p.1) Z₁)
      (rotateConfiguration (nuclearFragment m ν true) (toIsometry p.2) Z₂) S
      (fun ij : i × j => rotateClosedForm S.card (toIsometry p.1) (u ij.1))
      (fun ij : i × j => rotateClosedForm (n - S.card) (toIsometry p.2) (v ij.2))
      ψ ψ axis₀.val 2).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 2 axis₀
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ p, H p = -c * P p := by
  intro H P
  rintro ⟨c, hc, hProp⟩
  obtain ⟨U, V, V', hHalf⟩ := exists_dipoleDipoleCoefficient_halfTurn_test axis₀ d e
  let A := bodyFrameDipoleGroundPencil m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial)
    u (fun i => (d.val i : ℂ))
  let B := bodyFrameDipoleGroundPencil m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial)
    v (fun i => (e.val i : ℂ))
  have hTest : 0 < ∑ a : i × j, ∑ b : i × j,
      (conj (ψ a) * A a.1 b.1 * ψ b * B a.2 b.2).re := by
    simpa only [Complex.mul_re] using compressedMomentPair_real_test_pos A B hA hB ψ hψ
  have hH := bodyFrameGroundQuadratic_halfTurn_eq_compressed m ν Z₁ Z₂ S
    (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2) ψ ψ axis₀ d e U V V' hHalf
    h₁ h₂ hN₁ hN₂ (fun ij => hu ij.1) (fun ij => hv ij.2)
  have hH' : H (U, V) + H (U, V') = -4 * ∑ a : i × j, ∑ b : i × j,
      (conj (ψ a) * A a.1 b.1 * ψ b * B a.2 b.2).re := hH
  let D := ∫ x, (∑ a, α a * fragmentCoefficientDensity u (z a) x) • bodyFrameChargeDipole m ν false Z₁ x
  let E := ∫ x, (∑ b, β b * fragmentCoefficientDensity v (w b) x) • bodyFrameChargeDipole m ν true Z₂ x
  have hD : 0 < ⟪d.val, D⟫_ℝ :=
    bodyFrameMixedMeanDipole_inner_pos_of_pencil_posDef m ν false Z₁ u h₁ hN₁.le hu z hz α hα hWeight₁ d.val hA
  have hE : 0 < ⟪e.val, E⟫_ℝ :=
    bodyFrameMixedMeanDipole_inner_pos_of_pencil_posDef m ν true Z₂ v h₂ hN₂.le hv w hw β hβ hWeight₂ e.val hB
  have hP' : P (U, V) + P (U, V') = -4 * ⟪d.val, D⟫_ℝ * ⟪e.val, E⟫_ℝ := by
    simp only [P, mixedProductGroundQuadratic_eq_dipoleDipole m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv]
    exact hHalf D E
  have hHNeg : H (U, V) + H (U, V') < 0 := by rw [hH']; linarith
  have hPNeg : P (U, V) + P (U, V') < 0 := by
    rw [hP']
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hD) hE
  rw [hProp (U, V), hProp (U, V'), ← mul_add] at hHNeg
  exact (not_lt_of_ge (mul_pos_of_neg_of_neg (neg_neg_of_pos hc) hPNeg).le) hHNeg

end Isomerization
