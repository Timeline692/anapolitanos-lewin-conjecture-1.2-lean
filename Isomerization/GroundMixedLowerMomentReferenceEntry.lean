import Isomerization.GroundMixedProductReferenceAngular

open MeasureTheory

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem lowerMoment_eigenvalue_lt_of_degree_lt
    {d p q : ℕ} (hd : d = 2 ∨ d = 3) (hlt : d < p + q) :
    (if d = 2 then (4 / 3 : ℝ) else 8 / 3) < ((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3 := by
  have hSum : (d : ℝ) + 1 ≤ (p : ℝ) + (q : ℝ) := by
    exact_mod_cast (show d + 1 ≤ p + q by omega)
  have hSq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1) hSum 2
  have hDifference := sq_nonneg ((p : ℝ) - (q : ℝ))
  rcases hd with rfl | rfl <;> norm_num at hSum hSq ⊢ <;>
    nlinarith only [hSum, hSq, hDifference]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6500000 in
/-- A negative physical quadratic or cubic entrance component meets
the negative set of a product reference of strictly higher permanent
degree below five, with both coefficients in the same labelled frames. -/
theorem exists_joinedIn_lowerGroundMoment_negative_mixedProductReference
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {n : ℕ} {ι i j a b : Type*} [Fintype ι] [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (z : a → i → ℂ) (w : b → j → ℂ) (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
    (u₀ : ι → sobolevGraphClosure S.card) (v₀ : ι → sobolevGraphClosure (n - S.card))
    (ψ ψ' : ι → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (hu₀ : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u₀ i))
    (hv₀ : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v₀ i))
    (d : Fin 6) (hd : d = 2 ∨ d = 3) {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (k : Fin 4) (hk : k.val < 3) (hpq : p + q = k.val + 2)
    (hlt : d.val < p + q)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0)
    (U₀ : Frames) :
    let H (U : Frames) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry Z₁)
      (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry Z₂) S
      (fun i => rotateClosedForm S.card U.1.toIsometry (u₀ i))
      (fun i => rotateClosedForm (n - S.card) U.2.toIsometry (v₀ i)) ψ ψ' axis₀.val d).re
    H U₀ < 0 → ∃ U, JoinedIn {V | H V < 0} U₀ U ∧
      mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β k.succ.succ axis₀ U < 0 := by
  intro H hStart
  have he : ‖axis₀.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using axis₀.property
  rcases hd with rfl | rfl
  · have hOrder : (4 / 3 : ℝ) < ((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3 := by
      simpa only [if_pos rfl] using lowerMoment_eigenvalue_lt_of_degree_lt (Or.inl rfl) hlt
    exact exists_joinedIn_negative_mixedProductReference_of_lt_angularEigenvalue
      m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv μ hp hq k hk hpq hLow₁ hLow₂ hLead₁ hLead₂ H
      (bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground
        m ν Z₁ Z₂ S u₀ v₀ ψ ψ' axis₀.val h₁ h₂ hN₁ hN₂ hu₀ hv₀) hOrder U₀ hStart
  · have hOrder : (8 / 3 : ℝ) < ((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3 := by
      simpa only [if_neg (by decide : ¬ (3 : ℕ) = 2)] using lowerMoment_eigenvalue_lt_of_degree_lt (Or.inr rfl) hlt
    exact exists_joinedIn_negative_mixedProductReference_of_lt_angularEigenvalue
      m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv μ hp hq k hk hpq hLow₁ hLow₂ hLead₁ hLead₂ H
      (bodyFrameMultipoleMatrixCoefficient_third_flowEigenfunction_of_ground
        m ν Z₁ Z₂ S u₀ v₀ ψ ψ' axis₀.val he h₁ h₂ hN₁ hN₂ hu₀ hv₀) hOrder U₀ hStart

end Isomerization
