import Isomerization.AssignmentBodyMultipoleRotation
import Isomerization.CoulombQuadrupoleAngular
import Isomerization.WeightedQuadrupoleExpectation

open MeasureTheory
open scoped Matrix BigOperators ComplexConjugate Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Pointwise traceless charge operator for one fragment in its body coordinates. -/
def bodyFrameChargeQuadrupole (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) {k : ℕ} (p : Positions k) : M :=
  chargeQuadrupoleTensor (fragmentPointCharge m ν d) (bodyFrameChargePosition m ν d Z p)

def bodyFrameProductWeightLeft (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card)
    (z z' : ι → ℂ) (s : Spins n) (ij : ι × ι) (x : Positions S.card) : ℂ :=
  conj (z ij.1 * (u ij.1).val ((electronicClusterSpinSplit S s).1, none) x) *
    (z' ij.2 * (u ij.2).val ((electronicClusterSpinSplit S s).1, none) x)

def bodyFrameProductWeightRight (S : Finset (Fin n)) (v : ι → sobolevGraphClosure (n - S.card))
    (s : Spins n) (ij : ι × ι) (y : Positions (n - S.card)) : ℂ :=
  conj ((v ij.1).val ((electronicClusterSpinSplit S s).2, none) y) *
    (v ij.2).val ((electronicClusterSpinSplit S s).2, none) y

/-- The body-frame real and imaginary moments of the first fragment. -/
def bodyFrameJointQuadrupoleLeft
    (m : Molecule) (ν : Fin m.nuclei → Bool) (Z : Configuration (nuclearFragment m ν false))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (z z' : ι → ℂ) :
    (Spins n × (ι × ι)) ⊕ (Spins n × (ι × ι)) → M :=
  jointQuadrupoleMoment volume (bodyFrameChargeQuadrupole m ν false Z)
    (fun i => bodyFrameProductWeightLeft S u z z' i.1 i.2) 1

/-- The second fragment carries the sign in the imaginary contribution. -/
def bodyFrameJointQuadrupoleRight
    (m : Molecule) (ν : Fin m.nuclei → Bool) (Z : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (v : ι → sobolevGraphClosure (n - S.card)) :
    (Spins n × (ι × ι)) ⊕ (Spins n × (ι × ι)) → M :=
  jointQuadrupoleMoment volume (bodyFrameChargeQuadrupole m ν true Z)
    (fun i => bodyFrameProductWeightRight S v i.1 i.2) (-1)

theorem bodyFrameProductSum_cross_eq_sum_weights
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (s : Spins n) (x : Positions S.card) (y : Positions (n - S.card)) :
    conj (bodyFrameProductSumValue S u v z s (x, y)) * bodyFrameProductSumValue S u v z' s (x, y) =
      ∑ ij : ι × ι, bodyFrameProductWeightLeft S u z z' s ij x * bodyFrameProductWeightRight S v s ij y := by
  simp only [bodyFrameProductSumValue, bodyFrameProductWeightLeft, bodyFrameProductWeightRight,
    map_sum, map_mul, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The actual rotated coefficient of bidegree (2,2), for a possibly
entangled finite superposition of fragment spinors. -/
def bodyFrameQuadrupoleExpectation
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (U : SpatialSO3 × SpatialSO3) : ℝ :=
  ∑ s : Spins n, ∫ p : Positions S.card × Positions (n - S.card),
    chargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true) (fun i j =>
      coulombQuadrupolePairKernel e (toIsometry U.1 (bodyFrameChargePosition m ν false Z₁ p.1 i))
        (toIsometry U.2 (bodyFrameChargePosition m ν true Z₂ p.2 j))) *
    (conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p).re

set_option maxHeartbeats 2300000 in
/-- The physical (2,2) expectation is a finite joint angular tensor with
orientation-independent entries obtained by integrating body-frame charge
operators against matrix elements of the two spinor families. -/
theorem bodyFrameQuadrupoleExpectation_eq_joint_moments
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (hLeftR : ∀ (s : Spins n) (ij : ι × ι), Integrable (fun x =>
      (bodyFrameProductWeightLeft S u z z' s ij x).re • bodyFrameChargeQuadrupole m ν false Z₁ x))
    (hLeftI : ∀ (s : Spins n) (ij : ι × ι), Integrable (fun x =>
      (bodyFrameProductWeightLeft S u z z' s ij x).im • bodyFrameChargeQuadrupole m ν false Z₁ x))
    (hRightR : ∀ (s : Spins n) (ij : ι × ι), Integrable (fun y =>
      (bodyFrameProductWeightRight S v s ij y).re • bodyFrameChargeQuadrupole m ν true Z₂ y))
    (hRightI : ∀ (s : Spins n) (ij : ι × ι), Integrable (fun y =>
      (bodyFrameProductWeightRight S v s ij y).im • bodyFrameChargeQuadrupole m ν true Z₂ y)) :
    let A := bodyFrameJointQuadrupoleLeft m ν Z₁ S u z z'
    let B := bodyFrameJointQuadrupoleRight m ν Z₂ S v
    (∀ i, (A i)ᵀ = A i) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i, (B i)ᵀ = B i) ∧ (∀ i, (B i).trace = 0) ∧
    ∀ U, bodyFrameQuadrupoleExpectation m ν Z₁ Z₂ S u v z z' e U =
      jointQuadrupoleAngular (coulombQuadrupoleBilinear e) A B U := by
  let X := Positions S.card
  let Y := Positions (n - S.card)
  let κ := Spins n × (ι × ι)
  let A : X → M := bodyFrameChargeQuadrupole m ν false Z₁
  let B : Y → M := bodyFrameChargeQuadrupole m ν true Z₂
  let f (i : κ) : X → ℂ := bodyFrameProductWeightLeft S u z z' i.1 i.2
  let g (i : κ) : Y → ℂ := bodyFrameProductWeightRight S v i.1 i.2
  let L := coulombQuadrupoleBilinear e
  have hQA (x : X) : (A x)ᵀ = A x := transpose_chargeQuadrupoleTensor _ _
  have hTA (x : X) : (A x).trace = 0 := trace_chargeQuadrupoleTensor _ _
  have hQB (y : Y) : (B y)ᵀ = B y := transpose_chargeQuadrupoleTensor _ _
  have hTB (y : Y) : (B y).trace = 0 := trace_chargeQuadrupoleTensor _ _
  obtain ⟨hQS, hQT, hRS, hRT, hJoint⟩ :=
    jointQuadrupoleAngular_of_product_integrals (μ := volume) (ν := volume)
      L A B f g hQA hTA hQB hTB (fun i => hLeftR i.1 i.2) (fun i => hLeftI i.1 i.2)
      (fun i => hRightR i.1 i.2) (fun i => hRightI i.1 i.2)
  refine ⟨hQS, hQT, hRS, hRT, fun U => ?_⟩
  let UA := (rotateQuadrupole U.1).toContinuousLinearMap
  let UB := (rotateQuadrupole U.2).toContinuousLinearMap
  let F := (L.flip.comp UB).flip.comp UA
  have hKernel (p : X × Y) :
      chargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true) (fun i j =>
        coulombQuadrupolePairKernel e (toIsometry U.1 (bodyFrameChargePosition m ν false Z₁ p.1 i))
          (toIsometry U.2 (bodyFrameChargePosition m ν true Z₂ p.2 j))) = F (A p.1) (B p.2) := by
    rw [chargeCrossSum_quadrupolePairKernel_eq_quadrupoleBilinear _ _ _ _ e he,
      chargeQuadrupoleTensor_rotate, chargeQuadrupoleTensor_rotate]
    rfl
  have hInt (i : κ) : Integrable (fun p : X × Y =>
      F (A p.1) (B p.2) * (f i p.1 * g i p.2).re) := by
    rw [Measure.volume_eq_prod]
    exact integrable_bilinear_mul_re_prod F A B (f i) (g i)
      (hLeftR i.1 i.2) (hLeftI i.1 i.2) (hRightR i.1 i.2) (hRightI i.1 i.2)
  change _ = jointQuadrupoleAngular L (jointQuadrupoleMoment volume A f 1)
    (jointQuadrupoleMoment volume B g (-1)) U
  rw [← hJoint U, Fintype.sum_prod_type]
  unfold bodyFrameQuadrupoleExpectation
  apply Finset.sum_congr rfl
  intro s _
  have hProduct (p : X × Y) :
      (conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p).re =
        ∑ ij : ι × ι, (f (s, ij) p.1 * g (s, ij) p.2).re := by
    rw [← Complex.re_sum]
    exact congrArg Complex.re (bodyFrameProductSum_cross_eq_sum_weights S u v z z' s p.1 p.2)
  simp only [hKernel, hProduct, Finset.mul_sum]
  rw [integral_finset_sum _ fun i _ => hInt (s, i)]
  simp only [Measure.volume_eq_prod]
  rfl

/-- Existence form of the physical joint quadrupole moment representation. -/
theorem bodyFrameQuadrupoleExpectation_eq_joint
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (hLeftR : ∀ (s : Spins n) (ij : ι × ι), Integrable (fun x =>
      (bodyFrameProductWeightLeft S u z z' s ij x).re • bodyFrameChargeQuadrupole m ν false Z₁ x))
    (hLeftI : ∀ (s : Spins n) (ij : ι × ι), Integrable (fun x =>
      (bodyFrameProductWeightLeft S u z z' s ij x).im • bodyFrameChargeQuadrupole m ν false Z₁ x))
    (hRightR : ∀ (s : Spins n) (ij : ι × ι), Integrable (fun y =>
      (bodyFrameProductWeightRight S v s ij y).re • bodyFrameChargeQuadrupole m ν true Z₂ y))
    (hRightI : ∀ (s : Spins n) (ij : ι × ι), Integrable (fun y =>
      (bodyFrameProductWeightRight S v s ij y).im • bodyFrameChargeQuadrupole m ν true Z₂ y)) :
    let κ := Spins n × (ι × ι)
    ∃ A B : κ ⊕ κ → M,
      (∀ i, (A i)ᵀ = A i) ∧ (∀ i, (A i).trace = 0) ∧
      (∀ i, (B i)ᵀ = B i) ∧ (∀ i, (B i).trace = 0) ∧
      ∀ U, bodyFrameQuadrupoleExpectation m ν Z₁ Z₂ S u v z z' e U =
        jointQuadrupoleAngular (coulombQuadrupoleBilinear e) A B U :=
  ⟨bodyFrameJointQuadrupoleLeft m ν Z₁ S u z z', bodyFrameJointQuadrupoleRight m ν Z₂ S v,
    bodyFrameQuadrupoleExpectation_eq_joint_moments m ν Z₁ Z₂ S u v z z' e he
    hLeftR hLeftI hRightR hRightI⟩

end Isomerization
