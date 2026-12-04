import Isomerization.CapHomogeneousContinuation
import Isomerization.CapMomentKernelStep

open Set MvPolynomial
open scoped Matrix Kronecker ComplexOrder

namespace Isomerization

set_option maxHeartbeats 3500000 in
/-- In the dipole–dipole case a cap with a frozen nonpositive ground vector
must contain a strict negative trial whenever both fragment pencils have
a positive definite real value. -/
theorem exists_negative_cap_expectation_of_two_definite_pencils
    {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (K : Matrix (a × b) (a × b) (MvPolynomial (Fin 3) ℂ)) (degree : ℕ)
    (hK : ∀ i j, (K i j).IsHomogeneous degree)
    (A : (Fin 3 → ℂ) →ₗ[ℂ] Matrix a a ℂ) (B : (Fin 3 → ℂ) →ₗ[ℂ] Matrix b b ℂ)
    (hA : ∀ d : Fin 3 → ℝ, (A (fun i => (d i : ℂ))).IsHermitian)
    (hB : ∀ d : Fin 3 → ℝ, (B (fun i => (d i : ℂ))).IsHermitian)
    (d₁ d₂ : Fin 3 → ℝ)
    (hD₁ : (A (fun i => (d₁ i : ℂ))).PosDef)
    (hD₂ : (B (fun i => (d₂ i : ℂ))).PosDef)
    (c : ℂ) (hc : c ≠ 0)
    (hCone : ∀ z ∈ complexNullCone, K.map (eval z) = c • (A z ⊗ₖ B z))
    {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty)
    (v : a × b → ℂ) (hv : v ≠ 0) :
    let P (e : UnitSpatialSphere) := K.map (eval fun i => (e.val i : ℂ))
    (∀ e ∈ V, (P e).IsHermitian) →
    (∀ e ∈ V, (star v ⬝ᵥ (P e *ᵥ v)).re ≤ 0) →
    ∃ e ∈ V, ∃ w : a × b → ℂ, (star w ⬝ᵥ (P e *ᵥ w)).re < 0 := by
  intro P hHerm hVexp
  by_contra! hNo
  have hPSD (e : UnitSpatialSphere) (he : e ∈ V) : (P e).PosSemidef :=
    ⟨hHerm e he, fun w => RCLike.nonneg_iff.mpr
      ⟨hNo e he w, (hHerm e he).im_star_dotProduct_mulVec_self w⟩⟩
  have hZero := cap_homogeneous_mulVec_eq_zero K degree hK hV hVne v hPSD hVexp
  have hTensor (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) : (A z ⊗ₖ B z) *ᵥ v = 0 := by
    have h := hZero z
    rw [hCone z hz, Matrix.smul_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_left hc
  have hAnalytic (i j : a) : AnalyticOnNhd ℂ (fun z => A z i j) univ := by
    let p : Matrix a a ℂ →ₗ[ℂ] (a → ℂ) := LinearMap.proj i
    let L : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj j).comp (p.comp A)
    exact L.toContinuousLinearMap.analyticOnNhd _
  have hSlice := capMoment_slices_eq_zero_on_complexNullCone A hAnalytic B hB d₂ hD₂ v hTensor
  obtain ⟨z, hz, hInv⟩ := exists_complexNullCone_invertible_of_real_pencil_posDef A hA d₁ hD₁
  have hId := Matrix.nonsing_inv_mul (A z) (isUnit_iff_ne_zero.mpr hInv)
  apply hv
  funext p
  have h := congrArg (fun y => (A z)⁻¹ *ᵥ y) (hSlice p.2 z hz)
  dsimp only at h
  rw [Matrix.mulVec_mulVec, hId, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact congrFun h p.1

end Isomerization
