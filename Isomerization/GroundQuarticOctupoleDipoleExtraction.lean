import Isomerization.GroundFixedAxisComplexProportional
import Isomerization.GroundCapQuadrupoleAxialMatrix
import Isomerization.GroundMaximalCubicMomentTest
import Isomerization.OctupoleDipoleAngularTensor

open scoped BigOperators ComplexConjugate Matrix

noncomputable section
namespace Isomerization

local notation "CubicIndex" => Fin 3 × Fin 3 × Fin 3

open private groundMixtureComplexExpectation groundMixtureComplexExpectation_apply
  groundMixtureComplexExpectation_eq_real from Isomerization.GroundMaximalCubicMomentTest

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 12000 in
/-- Proportionality of the actual quartic entrance and a mixed product
reference of order (3,1) forces proportionality of their complete
joint STF cubic and dipole Cartesian tensors. -/
theorem bodyFrameQuartic_octupoleDipole_coordinates_eq_of_angular_proportional
    {n : ℕ} {a b a' : Type*} [Fintype a] [Fintype b] [Fintype a']
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (u' : a' → sobolevGraphClosure S.card) (ψ : a × b → ℂ)
    (μ : GroundCoefficientMixture a') (ω : GroundCoefficientMixture b)
    (axis₀ : UnitSpatialSphere) (c : ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hu' : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u' i))
    (hLower : ∀ (U : SpatialSO3) e, e ∈ complexNullCone → ∀ d < 3,
      bodyFrameComplexAxialGroundMatrix m ν false Z₁ U.toIsometry e d u = 0)
    (hLowRef : ∀ e ∈ complexNullCone, ∀ d < 3, μ.axialMoment m ν false Z₁ u' e d = 0) :
    let H (p : SpatialSO3 × SpatialSO3) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) p.1.toIsometry Z₁)
        (rotateConfiguration (nuclearFragment m ν true) p.2.toIsometry Z₂) S
        (fun i : a × b => rotateClosedForm S.card p.1.toIsometry (u i.1))
        (fun i : a × b => rotateClosedForm (n - S.card) p.2.toIsometry (v i.2))
        ψ ψ axis₀.val 4).re
    let P := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u' v
      (fun j i => μ.coefficient j i) (fun j i => ω.coefficient j i) μ.weight ω.weight 4 axis₀
    let C (t : CubicIndex) := bodyFrameSTFCubicGroundMatrix m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u t.1 t.2.1 t.2.2
    let C' (t : CubicIndex) := bodyFrameSTFCubicGroundMatrix m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u' t.1 t.2.1 t.2.2
    let D := bodyFrameDipoleCartesianGroundMatrix m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) v
    (∀ p, H p = c * P p) → ∀ t l,
      jointCompressedMomentExpectation ψ (C t) (D l) =
        (c : ℂ) * (((∑ j, μ.weight j * compressedMomentExpectation C' (μ.coefficient j) t : ℝ) : ℂ) *
          ((∑ j, ω.weight j * compressedMomentExpectation D (ω.coefficient j) l : ℝ) : ℂ)) := by
  intro H P C C' D hProp
  let E₁ := groundMixtureComplexExpectation μ
  let E₂ := groundMixtureComplexExpectation ω
  let K (t : CubicIndex) (l : Fin 3) :=
    jointCompressedMomentExpectation ψ (C t) (D l) - (c : ℂ) * (E₁ (C' t) * E₂ (D l))
  have hSwap₁ (i j k l : Fin 3) : K (i, j, k) l = K (j, i, k) l := by
    have hC := bodyFrameSTFCubicGroundMatrix_swapFirst m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u i j k
    have hC' := bodyFrameSTFCubicGroundMatrix_swapFirst m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u' i j k
    change C (i, j, k) = C (j, i, k) at hC
    change C' (i, j, k) = C' (j, i, k) at hC'
    dsimp only [K]
    rw [hC, hC']
  have hSwap₂ (i j k l : Fin 3) : K (i, j, k) l = K (i, k, j) l := by
    have hC := bodyFrameSTFCubicGroundMatrix_swapLast m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u i j k
    have hC' := bodyFrameSTFCubicGroundMatrix_swapLast m ν false Z₁ (LinearIsometryEquiv.refl ℝ Spatial) u' i j k
    change C (i, j, k) = C (i, k, j) at hC
    change C' (i, j, k) = C' (i, k, j) at hC'
    dsimp only [K]
    rw [hC, hC']
  have hTrace (i l : Fin 3) : ∑ j, K (i, j, j) l = 0 := by
    have hC : (∑ j, C (i, j, j)) = 0 :=
      bodyFrameSTFCubicGroundMatrix_trace m ν false Z₁ _ h₁ hN₁.le u hu i
    have hC' : (∑ j, C' (i, j, j)) = 0 :=
      bodyFrameSTFCubicGroundMatrix_trace m ν false Z₁ _ h₁ hN₁.le u' hu' i
    calc
      _ = jointCompressedMomentExpectation ψ (∑ j, C (i, j, j)) (D l) -
          (c : ℂ) * (E₁ (∑ j, C' (i, j, j)) * E₂ (D l)) := by
        simp only [K, Finset.sum_sub_distrib, map_sum, LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum]
      _ = 0 := by rw [hC, hC']; simp
  have hRefL (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      μ.axialMoment m ν false Z₁ u' e 3 =
        ∑ t : CubicIndex, (e t.1 * e t.2.1 * e t.2.2) * E₁ (C' t) := by
    have h := μ.axialMoment_three_eq_cubic_expectations m ν false Z₁ u' h₁ hN₁ hu' e he
    dsimp only at h
    rw [h, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [groundMixtureComplexExpectation_eq_real μ C' (i, j, l)
      (bodyFrameSTFCubicGroundMatrix_isHermitian m ν false Z₁ _ u' i j l)]
  have hRefR (e : Fin 3 → ℂ) :
      ω.axialMoment m ν true Z₂ v e 1 = ∑ l, e l * E₂ (D l) := by
    let L := bodyFrameComplexAxialGroundMatrix m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) e 1 v
    have hL : L = ∑ l, e l • D l := by
      change bodyFrameComplexAxialGroundMatrix m ν true Z₂ (LinearIsometryEquiv.refl ℝ Spatial) e 1 v = _
      rw [bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν true Z₂ _ h₂ hN₂.le v hv]
      simp only [bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, D]
    have h := (groundMixtureComplexExpectation_apply ω L).symm
    change ω.axialMoment m ν true Z₂ v e 1 = E₂ L at h
    rw [h, hL]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hComplex := bodyFrameComplexCoulombCoefficient_eq_mixed_of_fixedAxis_proportional
    m ν Z₁ Z₂ S u v u' v ψ (fun j i => μ.coefficient j i) (fun j i => ω.coefficient j i)
    μ.weight ω.weight axis₀ 4 c h₁ h₂ hN₁.le hN₂.le hu hv hu' hv hProp
  have hRec : ∀ t l, K t l = 0 := by
    apply cubicDipoleTensor_eq_zero_of_independent_null_angular_values K hSwap₁ hSwap₂ hTrace
    intro U V
    let e := standardComplexNullDirection
    have he : e ∈ complexNullCone := standardComplexNullDirection_mem_complexNullCone
    let x := complexSpatialDualRotation U.toIsometry e
    let y := complexSpatialDualRotation V.toIsometry e
    have hx : x ∈ complexNullCone := (complexSpatialDualRotation_mem_complexNullCone_iff U.toIsometry e).2 he
    let L (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U.toIsometry e d u
    let R (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ V.toIsometry e d v
    have hL₃ : L 3 = ∑ t : CubicIndex, (x t.1 * x t.2.1 * x t.2.2) • C t := by
      change bodyFrameComplexAxialGroundMatrix m ν false Z₁ U.toIsometry e 3 u = _
      rw [bodyFrameComplexAxialGroundMatrix_dualRotation,
        bodyFrameComplexAxialGroundMatrix_three_eq_stfCubic_on_cone m ν false Z₁ _ h₁ hN₁.le u hu x hx]
      simp only [Fintype.sum_prod_type, C]
    have hR₁ : R 1 = ∑ l, y l • D l := by
      change bodyFrameComplexAxialGroundMatrix m ν true Z₂ V.toIsometry e 1 v = _
      rw [bodyFrameComplexAxialGroundMatrix_dualRotation,
        bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν true Z₂ _ h₂ hN₂.le v hv]
      simp only [bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, D]
      rfl
    have hL₁ : L 1 = 0 := hLower U e he 1 (by decide)
    have hL₂ : L 2 = 0 := hLower U e he 2 (by decide)
    have hEntrance := bodyFrameComplexCoulombCoefficient_four_of_ground_eq_axialMatrices
      m ν Z₁ Z₂ S U.toIsometry V.toIsometry (fun i : a × b => u i.1) (fun i : a × b => v i.2)
      ψ ψ e he h₁ h₂ hN₁ hN₂ (fun i => hu i.1) (fun i => hv i.2)
    have hRaw :
        bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U.toIsometry V.toIsometry
          (fun i : a × b => u i.1) (fun i : a × b => v i.2) ψ ψ e 4 =
        ∑ ij : (a × b) × (a × b), conj (ψ ij.1) *
          ((105 / 4) * L 2 ij.1.1 ij.2.1 * R 2 ij.1.2 ij.2.2 -
            (35 / 2) * (L 1 ij.1.1 ij.2.1 * R 3 ij.1.2 ij.2.2 + L 3 ij.1.1 ij.2.1 * R 1 ij.1.2 ij.2.2)) *
          ψ ij.2 := hEntrance
    have hEntrance' :
        bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U.toIsometry V.toIsometry
          (fun i : a × b => u i.1) (fun i : a × b => v i.2) ψ ψ e 4 =
        (-35 / 2 : ℂ) * jointCompressedMomentExpectation ψ (L 3) (R 1) := by
      rw [hRaw, jointCompressedMomentExpectation_apply, Finset.mul_sum]
      simp only [hL₁, hL₂, Matrix.zero_apply, mul_zero, zero_mul, zero_add, zero_sub]
      exact Finset.sum_congr rfl fun ij _ => by ring
    let RefL (d : ℕ) := bodyFrameComplexAxialMixedMoment m ν false Z₁ U.toIsometry u'
      μ.weight (fun j i => μ.coefficient j i) e d
    let RefR (d : ℕ) := bodyFrameComplexAxialMixedMoment m ν true Z₂ V.toIsometry v
      ω.weight (fun j i => ω.coefficient j i) e d
    have hRefLrot (d : ℕ) : RefL d = μ.axialMoment m ν false Z₁ u' x d :=
      bodyFrameComplexAxialMixedMoment_rotation m ν false Z₁ U.toIsometry u'
        μ.weight (fun j i => μ.coefficient j i) e d
    have hRefRrot (d : ℕ) : RefR d = ω.axialMoment m ν true Z₂ v y d :=
      bodyFrameComplexAxialMixedMoment_rotation m ν true Z₂ V.toIsometry v
        ω.weight (fun j i => ω.coefficient j i) e d
    have hRef0 (d : ℕ) (hd : d < 1) : RefR d = 0 := by
      obtain rfl : d = 0 := by omega
      exact bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν true Z₂ V.toIsometry v ω.weight
        (fun j i => ω.coefficient j i) e hN₂
    have hMixRaw :
        bodyFrameMixedComplexCoulombCoefficient m ν Z₁ Z₂ S U.toIsometry V.toIsometry u' v
          μ.weight ω.weight (fun j i => μ.coefficient j i) (fun j i => ω.coefficient j i) e 4 =
        coulombNullConeFactor 4 * (((-1 : ℂ) ^ (3 : ℕ) * ((4 : ℕ).choose 3 : ℂ)) * RefL 3 * RefR 1) :=
      bodyFrameMixedComplexCoulombCoefficient_eq_leading_axial m ν Z₁ Z₂ S U.toIsometry V.toIsometry u' v
        μ.weight ω.weight (fun j i => μ.coefficient j i) (fun j i => ω.coefficient j i)
        h₁ h₂ hN₁.le hN₂.le hu' hv e he 4 (p := 3) (q := 1) (by decide)
        (fun d hd => (hRefLrot d).trans (hLowRef x hx d hd)) hRef0
    have hMix :
        bodyFrameMixedComplexCoulombCoefficient m ν Z₁ Z₂ S U.toIsometry V.toIsometry u' v
          μ.weight ω.weight (fun j i => μ.coefficient j i) (fun j i => ω.coefficient j i) e 4 =
        (-35 / 2 : ℂ) * ((∑ t : CubicIndex, (x t.1 * x t.2.1 * x t.2.2) * E₁ (C' t)) *
          ∑ l, y l * E₂ (D l)) := by
      rw [hMixRaw, hRefLrot, hRefRrot, hRefL x hx, hRefR y]
      have hFactor : coulombNullConeFactor (4 : Fin 6) = (35 / 8 : ℂ) := rfl
      rw [hFactor]
      norm_num [Nat.choose]; ring
    have hEq := hComplex U V e
    rw [hEntrance', hMix, hL₃, hR₁] at hEq
    change cubicDipoleTensorValue K x y = 0
    rw [cubicDipoleTensorValue_eq_pair_sub]
    apply sub_eq_zero.mpr
    exact mul_left_cancel₀ (by norm_num : (-35 / 2 : ℂ) ≠ 0) (hEq.trans (by ring))
  intro t l
  have hEq := sub_eq_zero.mp (hRec t l)
  have hHermC : (C' t).IsHermitian :=
    bodyFrameSTFCubicGroundMatrix_isHermitian m ν false Z₁ _ u' t.1 t.2.1 t.2.2
  have hHermD : (D l).IsHermitian := bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν true Z₂ _ v l
  change jointCompressedMomentExpectation ψ (C t) (D l) = (c : ℂ) * (E₁ (C' t) * E₂ (D l)) at hEq
  simpa only [E₁, E₂, groundMixtureComplexExpectation_eq_real μ C' t hHermC,
    groundMixtureComplexExpectation_eq_real ω D l hHermD] using hEq

end Isomerization
