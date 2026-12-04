import Isomerization.GroundMixedCubicProductConnectivity
import Isomerization.GroundMixedCubicReferenceSeparation
import Isomerization.IndependentMixedCompressedMeans
import Isomerization.GroundCapAxialMoments
import Isomerization.GroundMixedAxialDensityMoments

open MeasureTheory
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

section PhysicalReference

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hN₁ : S.card = (nuclearFragment m ν false).electrons)
  (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))

local notation "f₁" => (fun x : Positions S.card => ∑ h, α h * fragmentCoefficientDensity u (z h) x)
local notation "f₂" => (fun x : Positions (n - S.card) => ∑ h, β h * fragmentCoefficientDensity v (w h) x)
local notation "D₁" => (∫ x, f₁ x • bodyFrameChargeDipole m ν false Z₁ x)
local notation "D₂" => (∫ x, f₂ x • bodyFrameChargeDipole m ν true Z₂ x)
local notation "Q₁" => (∫ x, f₁ x • bodyFrameChargeQuadrupole m ν false Z₁ x)
local notation "Q₂" => (∫ x, f₂ x • bodyFrameChargeQuadrupole m ν true Z₂ x)
local notation "Cubic" => mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 3 axis₀

include h₁ h₂ hN₁ hN₂ hu hv in
/-- The physical mixed cubic reference is the two ordered angular pairings
of the actual fragment mean moments. -/
theorem mixedProductGroundCubic_eq_meanAngularKernel (p : SpatialSO3 × SpatialSO3) :
    Cubic p = cubicDipoleQuadrupoleAngularKernel axis₀.val D₁ D₂ Q₁ Q₂ p :=
  mixedProductGroundCubic_eq_dipoleQuadrupole_difference m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv p.1 p.2

include h₁ h₂ hN₁ hN₂ hu hv in
/-- The quadrupole-left reference factors through the left mean quadrupole
and the right mean dipole once the left dipole vanishes. -/
theorem mixedProductGroundCubic_eq_quadrupoleDipole_of_meanDipole_zero
    (hD : D₁ = 0) (p : SpatialSO3 × SpatialSO3) :
    Cubic p = -coulombDipoleQuadrupoleBilinear axis₀.val
      (toIsometry p.2 D₂) (rotateQuadrupole p.1 Q₁) := by
  rw [mixedProductGroundCubic_eq_meanAngularKernel m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv, hD]
  simp [cubicDipoleQuadrupoleAngularKernel]

include h₁ h₂ hN₁ hN₂ hu hv in
/-- The dipole-left reference factors through the left mean dipole
and the right mean quadrupole once the right dipole vanishes. -/
theorem mixedProductGroundCubic_eq_dipoleQuadrupole_of_meanDipole_zero
    (hD : D₂ = 0) (p : SpatialSO3 × SpatialSO3) :
    Cubic p = coulombDipoleQuadrupoleBilinear axis₀.val
      (toIsometry p.1 D₁) (rotateQuadrupole p.2 Q₂) := by
  rw [mixedProductGroundCubic_eq_meanAngularKernel m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv, hD]
  simp [cubicDipoleQuadrupoleAngularKernel]

end PhysicalReference

set_option maxHeartbeats 2600000 in
/-- A positive definite combined dipole and quadrupole compression tests the
mixed mean quadrupole strictly positively when its mean dipole vanishes. -/
theorem bodyFrameMixedMeanQuadrupole_test_pos_of_combined_pencil_posDef
    {k : ℕ} {ι a : Type*} [Fintype ι] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool)
    (Z : Configuration (nuclearFragment m ν b)) (u : ι → sobolevGraphClosure k)
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → ι → ℂ) (hz : ∀ a, z a ≠ 0) (α : a → ℝ)
    (hα : ∀ a, 0 ≤ α a) (hWeight : ∑ a, α a = 1)
    (d : Spatial) (L : M →ₗ[ℝ] ℝ)
    (hP : (bodyFrameDipoleGroundPencil m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u
      (fun i => (d i : ℂ)) + compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν b Z) L u).PosDef)
    (hD : (∫ x, (∑ a, α a * fragmentCoefficientDensity u (z a) x) • bodyFrameChargeDipole m ν b Z x) = 0) :
    0 < L (∫ x, (∑ a, α a * fragmentCoefficientDensity u (z a) x) •
      bodyFrameChargeQuadrupole m ν b Z x) := by
  let P := bodyFrameDipoleGroundPencil m ν b Z (LinearIsometryEquiv.refl ℝ Spatial) u (fun i => (d i : ℂ))
  let Q := bodyFrameChargeQuadrupole m ν b Z (k := k)
  let A := compressedFragmentQuadrupoleTest Q L u
  let F (a : a) (x : Positions k) := fragmentCoefficientDensity u (z a) x • Q x
  obtain ⟨hCont, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν b Z k
  have hF (a : a) : Integrable (F a) := by
    simpa using integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hk hNe u hu
      (fun _ : Unit => z a) (fun _ => 1) Q hCont hC 2 hGrowth
  have hQ (a : a) : L (∫ x, F a x) = (star (z a) ⬝ᵥ A *ᵥ z a).re :=
    fragmentCoefficientDensity_integral_test_eq_compressed _ Z hk hNe u hu (z a) Q hCont hC hGrowth L
  have hQuadrupole : L (∫ x, (∑ a, α a * fragmentCoefficientDensity u (z a) x) • Q x) =
      ∑ a, α a * (star (z a) ⬝ᵥ A *ᵥ z a).re := by
    have hPoint (x : Positions k) : (∑ a, α a * fragmentCoefficientDensity u (z a) x) • Q x =
        ∑ a, α a • F a x := by
      simp only [F, Finset.sum_smul, mul_smul]
    simp_rw [hPoint]
    rw [integral_finset_sum _ (fun a _ => (hF a).fun_smul (α a))]
    simp only [integral_smul, map_sum, map_smul, smul_eq_mul, hQ]
  have hDipole := congrArg Complex.re (bodyFrameComplexAxialMixedMoment_one_eq_dipole
    m ν b Z hk hNe u hu α z (fun i => (d i : ℂ)))
  rw [hD] at hDipole
  have hAxialZero : complexCoulombAxial (fun i => (d i : ℂ)) 0 = 0 := by
    simp [complexCoulombAxial]
  rw [hAxialZero, Complex.zero_re] at hDipole
  simp only [bodyFrameComplexAxialMixedMoment,
    bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν b Z _ hk hNe u hu,
    Complex.re_sum, Complex.re_ofReal_mul] at hDipole
  have hEval (a : a) : (∑ ij : ι × ι, conj (z a ij.1) * P ij.1 ij.2 * z a ij.2) =
      star (z a) ⬝ᵥ P *ᵥ z a := by
    simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
    rfl
  have hDipoleZero : (∑ a, α a * (star (z a) ⬝ᵥ P *ᵥ z a).re) = 0 := by
    calc
      _ = ∑ a, α a * (∑ ij : ι × ι, conj (z a ij.1) * P ij.1 ij.2 * z a ij.2).re :=
        Finset.sum_congr rfl fun a _ => congrArg (fun t : ℂ => α a * t.re) (hEval a).symm
      _ = 0 := by simpa only [P, Complex.re_sum] using hDipole
  have hAny : ∃ a, 0 < α a := by
    by_contra! hn
    have hLe : ∑ a, α a ≤ 0 := Finset.sum_nonpos fun a _ => hn a
    linarith only [hLe, hWeight]
  obtain ⟨a₀, ha₀⟩ := hAny
  have hPos (a : a) : 0 < (star (z a) ⬝ᵥ (P + A) *ᵥ z a).re := hP.re_dotProduct_pos (hz a)
  have hSum : 0 < ∑ a, α a * (star (z a) ⬝ᵥ (P + A) *ᵥ z a).re :=
    Finset.sum_pos' (fun a _ => mul_nonneg (hα a) (hPos a).le)
      ⟨a₀, Finset.mem_univ _, mul_pos ha₀ (hPos a₀)⟩
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re, mul_add,
    Finset.sum_add_distrib, hDipoleZero, zero_add] at hSum
  rwa [hQuadrupole]

end Isomerization
