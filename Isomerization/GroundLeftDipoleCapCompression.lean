import Isomerization.GroundFrozenRightDipoleCapAlternative

open Set
open scoped BigOperators ComplexOrder Matrix

noncomputable section
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7200000 in
/-- The first cap compression step with one unavoidable dipole. If no
negative dipole–dipole trial is available, every slice of the frozen
state belongs to the common kernel of the left Cartesian dipoles. -/
theorem negative_groundDipole_trial_or_left_cartesian_slices_zero_on_cap
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i))
    (d : Fin 3 → ℝ)
    (hD : (bodyFrameDipoleGroundPencil m ν true Z₂ 1 v (fun i => (d i : ℂ))).PosDef)
    {V : Set UnitSpatialSphere} (hV : IsOpen V) (hVne : V.Nonempty) (z : a × b → ℂ) :
    let H (e : UnitSpatialSphere) (w : a × b → ℂ) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S (fun i : a × b => u i.1) (fun i : a × b => v i.2)
        w w e.val 2).re
    (∀ e ∈ V, H e z ≤ 0) →
    (∃ e ∈ V, ∃ w, H e w < 0) ∨
      (∀ j : b, ∀ i : Fin 3,
        bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 u i *ᵥ (fun p => z (p, j)) = 0) := by
  intro H hExp
  let A := bodyFrameDipoleGroundPencil m ν false Z₁ 1 u
  have hAnalytic (i j : a) : AnalyticOnNhd ℂ (fun e => A e i j) univ := by
    let p : Matrix a a ℂ →ₗ[ℂ] (a → ℂ) := LinearMap.proj i
    let L : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj j).comp (p.comp A)
    exact L.toContinuousLinearMap.analyticOnNhd univ
  have hA (e : Fin 3 → ℂ) (_ : e ∈ complexNullCone) :
      bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e 1 u = A e :=
    bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν false Z₁ 1 h₁ hN₁.le u hu e
  have hLow (e : Fin 3 → ℂ) (_ : e ∈ complexNullCone) (j : ℕ) (hj : j < 1) :
      bodyFrameComplexAxialGroundMatrix m ν false Z₁ 1 e j u = 0 := by
    obtain rfl : j = 0 := by omega
    exact bodyFrameComplexAxialGroundMatrix_zero_of_neutral m ν false Z₁ 1 e u hN₁
  rcases negative_groundTrial_or_leftMoment_annihilates_slices_on_cap m ν Z₁ Z₂ S u v h₁ h₂ hN₁.le hN₂ hu hv
    d hD 0 A hAnalytic hA hLow hV hVne z hExp with hNegative | hZero
  · exact Or.inl hNegative
  · refine Or.inr fun j i => linearMoment_mulVec_eq_zero_of_complexNullCone
      (bodyFrameDipoleCartesianGroundMatrix m ν false Z₁ 1 u) (fun p => z (p, j)) (fun e he => ?_) i
    simpa only [A, bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply] using hZero j e he

end Isomerization
