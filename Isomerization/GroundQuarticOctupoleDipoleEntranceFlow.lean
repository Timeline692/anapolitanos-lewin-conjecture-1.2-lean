import Isomerization.SeparableDiagonalPolarization
import Isomerization.GroundDiagonalHarmonicPolarization
import Isomerization.GroundCapLowerAxialMatrices
import Isomerization.GroundMixedOctupoleDipoleAngular
import Isomerization.GroundMixedProductReferenceAnalytic

open Set MvPolynomial
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

private theorem jointCompressedMomentExpectation_product
    {a b : Type*} [Fintype a] [Fintype b]
    (z : a → ℂ) (w : b → ℂ) (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    jointCompressedMomentExpectation (fun ij : a × b => z ij.1 * w ij.2) A B =
      coefficientDiagonalExpectation z A * coefficientDiagonalExpectation w B := by
  let f (ij : a × a) := conj (z ij.1) * A ij.1 ij.2 * z ij.2
  let g (ij : b × b) := conj (w ij.1) * B ij.1 ij.2 * w ij.2
  calc
    _ = ∑ ij : (a × a) × (b × b), f ij.1 * g ij.2 := by
      rw [jointCompressedMomentExpectation_apply, ← (Equiv.prodProdProdComm a b a b).sum_comp
        (fun ij => f ij.1 * g ij.2)]
      exact Finset.sum_congr rfl fun ij _ => by
        change conj (z ij.1.1 * w ij.1.2) * A ij.1.1 ij.2.1 *
          (z ij.2.1 * w ij.2.2) * B ij.1.2 ij.2.2 = f (ij.1.1, ij.2.1) * g (ij.1.2, ij.2.2)
        simp only [f, g, map_mul]
        ring
    _ = _ := by
      rw [Fintype.sum_prod_type, coefficientDiagonalExpectation, coefficientDiagonalExpectation, Finset.sum_mul]
      simp only [Finset.mul_sum, f, g]

open private analyticOnNhd_mixedReferenceMatrixPolynomial
  from Isomerization.GroundMixedProductReferenceAnalytic in
set_option maxHeartbeats 17500000 in
set_option maxRecDepth 16000 in
/-- On the actual product ground family with left ranks below three
compressed to zero, the entangled quartic is a physical (3,1) angular
eigenfunction and has an analytic extension in both frame matrices. -/
theorem bodyFrameMultipoleMatrixCoefficient_quartic_octupoleDipole_flow_and_analytic
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (ψ : a × b → ℂ) (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hLower : ∀ e ∈ complexNullCone, ∀ d < 3, bodyFrameComplexAxialGroundMatrix m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) e d u = 0) :
    let H (p : SpatialSO3 × SpatialSO3) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) p.1.toIsometry Z₁)
        (rotateConfiguration (nuclearFragment m ν true) p.2.toIsometry Z₂) S
        (fun i : a × b => rotateClosedForm S.card p.1.toIsometry (u i.1))
        (fun i : a × b => rotateClosedForm (n - S.card) p.2.toIsometry (v i.2))
        ψ ψ axis₀.val 4).re
    Nonempty (AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (14 / 3) H) ∧
      ∃ Hₘ : (Matrix (Fin 3) (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ) → ℝ,
        AnalyticOnNhd ℝ Hₘ univ ∧ ∀ p : SpatialSO3 × SpatialSO3, H p = Hₘ (p.1.val, p.2.val) := by
  intro H
  obtain ⟨c, z, w, hPolar⟩ := exists_finite_separable_diagonal_expansion ψ
  let I := (((a × b) × (a × b)) × Fin 4 × Fin 4)
  let F (j : I) := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v
    (fun _ : Unit => z j) (fun _ : Unit => w j) (fun _ => (c j).re) (fun _ => 1) 4 axis₀
  have hF (j : I) : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (14 / 3) (F j) := by
    apply mixedProductGroundQuartic_octupoleDipole_flowEigenfunction_of_axial m ν Z₁ Z₂ S u v
      (fun _ : Unit => z j) (fun _ : Unit => w j) (fun _ => (c j).re) (fun _ => 1) axis₀ h₁ h₂ hN₁ hN₂ hu hv
    intro e he d hd
    simp only [bodyFrameComplexAxialMixedMoment, hLower e he d hd, Matrix.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero]
  have hNull (p : SpatialSO3 × SpatialSO3) (e : Fin 3 → ℂ) (he : e ∈ complexNullCone)
      (q : a × b → ℂ) :
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S p.1.toIsometry p.2.toIsometry
        (fun i : a × b => u i.1) (fun i : a × b => v i.2) q q e 4 =
        (-35 / 2 : ℂ) * jointCompressedMomentExpectation q
          (bodyFrameComplexAxialGroundMatrix m ν false Z₁ p.1.toIsometry e 3 u)
          (bodyFrameComplexAxialGroundMatrix m ν true Z₂ p.2.toIsometry e 1 v) := by
    let L (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ p.1.toIsometry e d u
    let R (d : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ p.2.toIsometry e d v
    have hL (d : ℕ) (hd : d < 3) : L d = 0 := by
      change bodyFrameComplexAxialGroundMatrix m ν false Z₁ p.1.toIsometry e d u = 0
      rw [bodyFrameComplexAxialGroundMatrix_dualRotation]
      exact hLower _ ((complexSpatialDualRotation_mem_complexNullCone_iff p.1.toIsometry e).2 he) d hd
    have hRaw :
        bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S p.1.toIsometry p.2.toIsometry
          (fun i : a × b => u i.1) (fun i : a × b => v i.2) q q e 4 =
        ∑ ij : (a × b) × (a × b), conj (q ij.1) *
          ((105 / 4) * L 2 ij.1.1 ij.2.1 * R 2 ij.1.2 ij.2.2 -
            (35 / 2) * (L 1 ij.1.1 ij.2.1 * R 3 ij.1.2 ij.2.2 + L 3 ij.1.1 ij.2.1 * R 1 ij.1.2 ij.2.2)) *
          q ij.2 :=
      bodyFrameComplexCoulombCoefficient_four_of_ground_eq_axialMatrices m ν Z₁ Z₂ S
        p.1.toIsometry p.2.toIsometry (fun i : a × b => u i.1) (fun i : a × b => v i.2) q q e he
        h₁ h₂ hN₁ hN₂ (fun i => hu i.1) (fun i => hv i.2)
    change _ = (-35 / 2 : ℂ) * jointCompressedMomentExpectation q (L 3) (R 1)
    rw [hRaw, jointCompressedMomentExpectation_apply, Finset.mul_sum]
    simp only [hL 1 (by decide), hL 2 (by decide), Matrix.zero_apply, mul_zero, zero_mul, zero_add, zero_sub]
    exact Finset.sum_congr rfl fun ij _ => by ring
  have hReal (p : SpatialSO3 × SpatialSO3) : H p = ∑ j : I, F j p := by
    have hExpansion (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S p.1.toIsometry p.2.toIsometry
        (fun i : a × b => u i.1) (fun i : a × b => v i.2) ψ ψ e 4 =
        ∑ j : I, c j * bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S p.1.toIsometry p.2.toIsometry
          (fun i : a × b => u i.1) (fun i : a × b => v i.2)
          (fun i => z j i.1 * w j i.2) (fun i => z j i.1 * w j i.2) e 4 := by
      rw [hNull p e he ψ, hPolar, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [hNull p e he _, jointCompressedMomentExpectation_product]
      ring
    have hAx : ‖axis₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp axis₀.property
    have hEq := bodyFrameMultipoleMatrixCoefficient_real_eq_sum_of_nullCone_diagonal_expansion
      m ν Z₁ Z₂ S p.1.toIsometry p.2.toIsometry (fun i : a × b => u i.1) (fun i : a × b => v i.2)
      ψ (fun (j : I) i => z j i.1 * w j i.2) c 4
      h₁ h₂ hN₁.le hN₂.le (fun i => hu i.1) (fun i => hv i.2) hExpansion axis₀.val hAx
    simpa only [H, F, mixedProductBodyFrameCoefficient, Fintype.sum_prod_type, Fintype.sum_unique, mul_one] using hEq
  refine ⟨?_, ?_⟩
  · rw [funext hReal]
    exact ⟨AngularFlowEigenfunction.sum hF⟩
  · have hPoly (j : I) := mixedProductBodyFrameCoefficient_has_ambient_polynomial
      m ν Z₁ Z₂ S u v (fun _ : Unit => z j) (fun _ : Unit => w j)
      (fun _ => (c j).re) (fun _ => 1) 4 axis₀ h₁ h₂ hN₁.le hN₂.le hu hv
    choose Q hQ using hPoly
    let P := ∑ j : I, Q j
    refine ⟨fun W => P.eval (mixedReferenceMatrixEntries W.1 W.2),
      analyticOnNhd_mixedReferenceMatrixPolynomial P, ?_⟩
    intro p
    rw [hReal]
    simp only [P, map_sum]
    exact Finset.sum_congr rfl fun j _ => hQ j p

end Isomerization
