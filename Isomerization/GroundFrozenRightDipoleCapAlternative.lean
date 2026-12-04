import Isomerization.GroundComplexCoulombMatrixNullCone
import Isomerization.GroundCapAxialMoments
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity
import Isomerization.CapHomogeneousContinuation
import Isomerization.CapMomentKernelStep

open Metric MvPolynomial Set
open scoped BigOperators ComplexOrder Matrix Kronecker

noncomputable section
namespace Isomerization

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
/-- For a frozen cap with one definite dipole pencil, a physical leading
coefficient either admits a negative trial on the cap or annihilates every
left slice through its first surviving left moment on the null cone. -/
theorem negative_groundTrial_or_leftMoment_annihilates_slices_on_cap
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i))
    (d : Fin 3 → ℝ)
    (hD : (bodyFrameDipoleGroundPencil m ν true Z₂ 1 v (fun i => (d i : ℂ))).PosDef)
    (k : Fin 4) (A : (Fin 3 → ℂ) → Matrix a a ℂ)
    (hAnalytic : ∀ i j, AnalyticOnNhd ℂ (fun e => A e i j) univ)
    (hA : ∀ e ∈ complexNullCone, bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e (k.val + 1) u = A e)
    (hLow : ∀ e ∈ complexNullCone, ∀ j < k.val + 1, bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e j u = 0)
    {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty) (z : a × b → ℂ) :
    let H (e : UnitSpatialSphere) (w : a × b → ℂ) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S (fun i : a × b => u i.1) (fun i : a × b => v i.2)
        w w e.val k.succ.succ).re
    (∀ e ∈ V, H e z ≤ 0) →
    (∃ e ∈ V, ∃ w, H e w < 0) ∨
      (∀ j : b, ∀ e ∈ complexNullCone, A e *ᵥ (fun i => z (i, j)) = 0) := by
  classical
  intro H hExp
  by_cases hNeg : ∃ e ∈ V, ∃ w, H e w < 0
  · exact Or.inl hNeg
  · refine Or.inr ?_
    let U (i : a × b) := u i.1
    let W (i : a × b) := v i.2
    let B := bodyFrameDipoleGroundPencil m ν true Z₂ 1 v
    let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 U W k.succ.succ
    let P (e : UnitSpatialSphere) := K.map (eval fun i => (e.val i : ℂ))
    have hH (e : UnitSpatialSphere) (w : a × b → ℂ) : (star w ⬝ᵥ P e *ᵥ w).re = H e w := by
      change (star w ⬝ᵥ (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 U W k.succ.succ).map
        (eval fun i => (e.val i : ℂ)) *ᵥ w).re = _
      rw [bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S 1 1 U W h₁ h₂ hN₁ hN₂.le
        (fun i => hu i.1) (fun i => hv i.2)]
      have he : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
      simpa only [H, U, W, rotateConfiguration_one, rotateClosedForm_one] using
        congrArg Complex.re (bodyFrameComplexCoulombCoefficient_of_unit m ν Z₁ Z₂ S 1 1 U W w w e.val he
          k.succ.succ)
    have hPSD (e : UnitSpatialSphere) (he : e ∈ V) : (P e).PosSemidef := by
      have hHerm : (P e).IsHermitian := bodyFrameGroundComplexCoulombMatrix_isHermitian_of_unit
        m ν Z₁ Z₂ S 1 1 U W h₁ h₂ hN₁ hN₂.le (fun i => hu i.1) (fun i => hv i.2) k.succ.succ
        e.val (mem_sphere_zero_iff_norm.mp e.property)
      refine ⟨hHerm, fun w => RCLike.nonneg_iff.mpr ⟨?_, hHerm.im_star_dotProduct_mulVec_self w⟩⟩
      change 0 ≤ (star w ⬝ᵥ P e *ᵥ w).re
      rw [hH e w]
      exact le_of_not_gt (fun h => hNeg ⟨e, he, w, h⟩)
    have hZero := cap_homogeneous_mulVec_eq_zero K k.succ.succ.val
      (bodyFrameGroundComplexCoulombMatrix_isHomogeneous m ν Z₁ Z₂ S 1 1 U W k.succ.succ)
      hV hVne z hPSD (fun e he => (hH e z).trans_le (hExp e he))
    let c : ℂ := coulombNullConeFactor k.succ.succ *
      ((-1 : ℂ) ^ (k.val + 1) * (((k.val + 2).choose (k.val + 1) : ℕ) : ℂ))
    have hc : c ≠ 0 := by
      refine mul_ne_zero (coulombNullConeFactor_ne_zero _) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
      exact_mod_cast (Nat.choose_pos (show k.val + 1 ≤ k.val + 2 by omega)).ne'
    have hTensor (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) : (A e ⊗ₖ B e) *ᵥ z = 0 := by
      have hLeading := eval_bodyFrameGroundComplexCoulombMatrix_eq_pure_rightDipole m ν Z₁ Z₂ S 1 1 u v
        h₁ h₂ hN₁ hN₂ hu hv k.succ.succ (show 1 ≤ k.val + 2 by omega) e he
        (fun j hj => hLow e he j (by change j < k.val + 2 - 1 at hj; omega))
      change K.map (eval e) = c • (bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e (k.val + 1) u ⊗ₖ
        bodyFrameComplexAxialGroundMatrix m ν true Z₂ 1 e 1 v) at hLeading
      rw [hA e he, bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν true Z₂ 1 h₂ hN₂.le v hv] at hLeading
      have h := hZero e
      rw [hLeading, Matrix.smul_mulVec] at h
      exact (smul_eq_zero.mp h).resolve_left hc
    exact capMoment_slices_eq_zero_on_complexNullCone A hAnalytic B
      (bodyFrameDipoleGroundPencil_isHermitian_real m ν true Z₂ 1 v) d hD z hTensor

end Isomerization
