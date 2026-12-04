import Isomerization.GroundMixedDipoleProductConnectivity
import Isomerization.GroundMixedCubicProductConnectivity
import Isomerization.GroundMixedOctupoleDipoleConnectivity
import Isomerization.GroundMixedQuadrupoleProductConnectivity
import Isomerization.GroundMixedQuinticReferenceSigns

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxRecDepth 9000 in
set_option maxHeartbeats 5000000 in
/-- Each positive bidegree through total degree five gives a continuous
physical product reference whose strict negative orientation set is path
connected, in the original nuclear labels. -/
theorem continuous_and_isPathConnected_mixedProductGroundCoefficient_of_axial
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (z : a → i → ℂ) (w : b → j → ℂ) (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : Fin 4) (hpq : p + q = k.val + 2)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0) :
    let F := mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β k.succ.succ axis₀
    Continuous F ∧ IsPathConnected {U | F U < 0} := by
  fin_cases k
  · change p + q = 2 at hpq
    obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 1 := by omega
    exact mixedProductGroundQuadratic_dipoleDipole_of_axial
      m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hLead₁ hLead₂
  · change p + q = 3 at hpq
    have hCases : (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) := by omega
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mixedProductGroundCubic_quadrupoleDipole_of_axial
        m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv
        (fun e he => hLow₁ e he 1 (by decide)) hLead₁ hLead₂
    · exact mixedProductGroundCubic_dipoleQuadrupole_of_axial
        m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv
        (fun e he => hLow₂ e he 1 (by decide)) hLead₁ hLead₂
  · change p + q = 4 at hpq
    have hCases : (p = 3 ∧ q = 1) ∨ (p = 1 ∧ q = 3) ∨ (p = 2 ∧ q = 2) := by omega
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact continuous_and_isPathConnected_mixedProductGroundQuartic_octupoleDipole_of_axial
        m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hLow₁ hLead₁ hLead₂
    · exact continuous_and_isPathConnected_mixedProductGroundQuartic_dipoleOctupole_of_axial
        m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hLow₂ hLead₁ hLead₂
    · exact continuous_and_isPathConnected_mixedProductGroundQuartic_quadrupoleQuadrupole_of_axial
        m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv
        (fun e he => hLow₁ e he 1 (by decide)) (fun e he => hLow₂ e he 1 (by decide)) hLead₁ hLead₂
  · change p + q = 5 at hpq
    exact continuous_and_isPathConnected_mixedProductGroundQuintic_of_axial
      m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hp hq hpq hLow₁ hLow₂ hLead₁ hLead₂

end Isomerization
