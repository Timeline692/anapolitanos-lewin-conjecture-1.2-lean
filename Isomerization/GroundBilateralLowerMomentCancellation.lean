import Isomerization.GroundComplexCoulombMatrixNullCone
import Isomerization.GroundDiagonalHarmonicPolarization
import Isomerization.GroundCapLowerAxialMatrices

open MvPolynomial
open scoped BigOperators Matrix Kronecker

noncomputable section
namespace Isomerization

set_option maxRecDepth 11500 in
set_option maxHeartbeats 11000000 in
/-- When both fragments have the stated lower axial cancellations, every
physical diagonal of degree below the total order vanishes in all frames. -/
theorem bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_axial_matrices
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (z : a × b → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (p q : ℕ) (hk : k.val < p + q)
    (hLow₁ : ∀ d ∈ complexNullCone, ∀ l < p, bodyFrameComplexAxialGroundMatrix m ν false
      Z₁ (LinearIsometryEquiv.refl ℝ Spatial) d l u = 0)
    (hLow₂ : ∀ d ∈ complexNullCone, ∀ l < q, bodyFrameComplexAxialGroundMatrix m ν true
      Z₂ (LinearIsometryEquiv.refl ℝ Spatial) d l v = 0) :
    (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U Z₁)
      (rotateConfiguration (nuclearFragment m ν true) V Z₂) S
      (fun i : a × b => rotateClosedForm S.card U (u i.1))
      (fun i : a × b => rotateClosedForm (n - S.card) V (v i.2)) z z e k).re = 0 := by
  let f (i : a × b) := u i.1
  let g (i : a × b) := v i.2
  have hF (i : a × b) := hu i.1
  have hG (i : a × b) := hv i.2
  let K := bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V f g k
  have hK (d : Fin 3 → ℂ) (hd : d ∈ complexNullCone) : K.map (eval d) = 0 := by
    let A (j : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U d j u
    let B (j : ℕ) := bodyFrameComplexAxialGroundMatrix m ν true Z₂ V d j v
    have hA (j : ℕ) (hj : j < p) : A j = 0 := by
      change bodyFrameComplexAxialGroundMatrix m ν false Z₁ U d j u = 0
      rw [bodyFrameComplexAxialGroundMatrix_dualRotation]
      exact hLow₁ _ ((complexSpatialDualRotation_mem_complexNullCone_iff U d).2 hd) j hj
    have hB (j : ℕ) (hj : j < q) : B j = 0 := by
      change bodyFrameComplexAxialGroundMatrix m ν true Z₂ V d j v = 0
      rw [bodyFrameComplexAxialGroundMatrix_dualRotation]
      exact hLow₂ _ ((complexSpatialDualRotation_mem_complexNullCone_iff V d).2 hd) j hj
    have hRaw := eval_bodyFrameGroundComplexCoulombMatrix_eq_axial_sum m ν Z₁ Z₂ S U V u v
      h₁ h₂ hN₁ hN₂ hu hv k d hd
    change K.map (eval d) = coulombNullConeFactor k • ∑ j ∈ Finset.range (k.val + 1),
      ((-1 : ℂ) ^ j * (k.val.choose j : ℂ)) • (A j ⊗ₖ B (k.val - j)) at hRaw
    rw [hRaw, Finset.sum_eq_zero, smul_zero]
    intro j hj
    have hj' : j ≤ k.val := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    by_cases hLeft : j < p
    · rw [hA j hLeft, Matrix.zero_kronecker, smul_zero]
    · have hRight : k.val - j < q := by omega
      rw [hB _ hRight, Matrix.kronecker_zero, smul_zero]
  have hNull (d : Fin 3 → ℂ) (hd : d ∈ complexNullCone) :
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U V f g z z d k = 0 := by
    have h := bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S U V f g h₁ h₂ hN₁ hN₂
      hF hG z z k d
    change star z ⬝ᵥ (K.map (eval d)) *ᵥ z = _ at h
    rw [hK d hd, Matrix.zero_mulVec, dotProduct_zero] at h
    exact h.symm
  have h := bodyFrameMultipoleMatrixCoefficient_real_eq_sum_of_nullCone_diagonal_expansion
    m ν Z₁ Z₂ S U V f g z (fun _ : Fin 0 => z) (fun _ : Fin 0 => 0) k h₁ h₂ hN₁ hN₂ hF hG
    (fun d hd => by simpa only [Finset.univ_eq_empty, Finset.sum_empty] using hNull d hd) e he
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using h

/-- In a neutral ground family with zero Cartesian dipole matrices the
unrotated axial operators of degree zero and one vanish. -/
theorem bodyFrameComplexAxialGroundMatrix_below_two_eq_zero_of_cartesianGroundMatrix_eq_zero
    {n : ℕ} {ι : Type*} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : ι → sobolevGraphClosure n)
    (hn : 0 < n) (hN : n = (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z n (u i))
    (hD : ∀ i, bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u i = 0)
    (e : Fin 3 → ℂ) (l : ℕ) (hl : l < 2) :
    bodyFrameComplexAxialGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) e l u = 0 := by
  interval_cases l
  · exact bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν side Z _ e u hN
  · rw [bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν side Z _ hn hN.le u hu]
    simp only [bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, hD, smul_zero, Finset.sum_const_zero]

/-- The quadratic diagonal of a neutral pair vanishes whenever the
right-hand ground family is contained in the joint dipole kernel. -/
theorem bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_right_dipoleKernel
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (z : a × b → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (hLow₂ : ∀ d ∈ complexNullCone, ∀ l < 2, bodyFrameComplexAxialGroundMatrix m ν true
      Z₂ (LinearIsometryEquiv.refl ℝ Spatial) d l v = 0) :
    (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U Z₁)
      (rotateConfiguration (nuclearFragment m ν true) V Z₂) S
      (fun i : a × b => rotateClosedForm S.card U (u i.1))
      (fun i : a × b => rotateClosedForm (n - S.card) V (v i.2)) z z e 2).re = 0 :=
  bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_axial_matrices
    m ν Z₁ Z₂ S U V u v h₁ h₂ hN₁.le hN₂ hu hv 2 z e he 1 2 (by decide)
    (fun d _ l hl => by
      obtain rfl : l = 0 := by omega
      exact bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν false Z₁ _ d u hN₁)
    hLow₂

end Isomerization
