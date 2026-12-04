import Isomerization.CapHomogeneousContinuation
import Isomerization.GroundQuadraticCapMatrix

open Metric MvPolynomial Set
open scoped BigOperators ComplexOrder Matrix

noncomputable section
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9000000 in
/-- A physical diagonal that is nonnegative on a rectangular image over
an open cap annihilates every compressed vector with nonpositive expectation,
as an operator identity evaluated in any complex direction. -/
theorem bodyFrameGroundComplexCoulombMatrix_rectangularCompression_kills_of_cap
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (J : Matrix ι κ ℂ)
    {V : Set UnitSpatialSphere} (hOpen : IsOpen V) (hNonempty : V.Nonempty) (z : κ → ℂ)
    (hPos : ∀ e ∈ V, ∀ w : κ → ℂ,
      0 ≤ (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (J *ᵥ w) (J *ᵥ w) e.val k).re)
    (hNonpos : ∀ e ∈ V,
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (J *ᵥ z) (J *ᵥ z) e.val k).re ≤ 0) :
    ∀ e : Fin 3 → ℂ,
      (Jᴴ * (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 u v k).map (eval e) * J) *ᵥ z = 0 := by
  let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 u v k
  let L : Matrix κ ι (MvPolynomial (Fin 3) ℂ) := Jᴴ.map MvPolynomial.C
  let R : Matrix ι κ (MvPolynomial (Fin 3) ℂ) := J.map MvPolynomial.C
  let Q : Matrix κ ι (MvPolynomial (Fin 3) ℂ) := L * K
  let P : Matrix κ κ (MvPolynomial (Fin 3) ℂ) := Q * R
  have hK (i j : ι) : (K i j).IsHomogeneous k.val :=
    bodyFrameGroundComplexCoulombMatrix_isHomogeneous m ν Z₁ Z₂ S 1 1 u v k i j
  have hInner (i : κ) (j : ι) : (Q i j).IsHomogeneous k.val := by
    change ((L * K : Matrix κ ι _) i j).IsHomogeneous k.val
    rw [Matrix.mul_apply]
    exact IsHomogeneous.sum _ _ _ fun a _ => (hK a j).C_mul (Jᴴ i a)
  have hP (i j : κ) : (P i j).IsHomogeneous k.val := by
    change ((Q * R : Matrix κ κ _) i j).IsHomogeneous k.val
    rw [Matrix.mul_apply]
    refine IsHomogeneous.sum _ _ _ fun a _ => ?_
    simpa only [add_zero] using (hInner i a).mul (isHomogeneous_C (Fin 3) (J a j))
  have hEval (x : Fin 3 → ℂ) : P.map (eval x) = Jᴴ * K.map (eval x) * J := by
    have hJ : R.map (eval x) = J := Matrix.ext fun i j => eval_C (J i j)
    have hJH : L.map (eval x) = Jᴴ := Matrix.ext fun i j => eval_C (Jᴴ i j)
    change ((L * K) * R).map (eval x) = _
    rw [Matrix.map_mul, Matrix.map_mul, hJ, hJH]
  have hDiag (e : UnitSpatialSphere) (w : κ → ℂ) :
      (star w ⬝ᵥ (P.map (eval fun d => (e.val d : ℂ))) *ᵥ w).re =
        (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (J *ᵥ w) (J *ᵥ w) e.val k).re := by
    rw [hEval, ← bodyFrameGroundComplexCoulombMatrix_identity_expectation_eq_actual m ν Z₁ Z₂
      S u v h₁ h₂ hNe₁ hNe₂ hu hv k (J *ᵥ w) (J *ᵥ w) e,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
    simp only [K, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hPSD (e : UnitSpatialSphere) (he : e ∈ V) :
      (P.map (eval fun d => (e.val d : ℂ))).PosSemidef := by
    have hHermK := bodyFrameGroundComplexCoulombMatrix_isHermitian_of_unit
      m ν Z₁ Z₂ S 1 1 u v h₁ h₂ hNe₁ hNe₂ hu hv k e.val (mem_sphere_zero_iff_norm.mp e.property)
    change (K.map (eval fun d => (e.val d : ℂ))).IsHermitian at hHermK
    have hHerm : (P.map (eval fun d => (e.val d : ℂ))).IsHermitian := by
      rw [hEval]
      unfold Matrix.IsHermitian
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHermK.eq, Matrix.mul_assoc]
    refine ⟨hHerm, fun w => RCLike.nonneg_iff.mpr ⟨?_, hHerm.im_star_dotProduct_mulVec_self w⟩⟩
    change 0 ≤ (star w ⬝ᵥ (P.map (eval fun d => (e.val d : ℂ))) *ᵥ w).re
    rw [hDiag]
    exact hPos e he w
  have hKill := cap_homogeneous_mulVec_eq_zero P k.val hP hOpen hNonempty z hPSD
    (fun e he => (hDiag e z).trans_le (hNonpos e he))
  intro e
  simpa only [hEval] using hKill e

end Isomerization
