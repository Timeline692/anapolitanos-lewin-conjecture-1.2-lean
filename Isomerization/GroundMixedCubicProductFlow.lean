import Isomerization.GroundMixedCubicProductConnectivity
import Isomerization.DipoleQuadrupoleAngularFlow

open MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxHeartbeats 3000000 in
/-- The actual mixed cubic coefficient has normalized angular eigenvalue
eight thirds. Both ordered dipole–quadrupole terms have that eigenvalue,
so the statement holds before any lower-moment cancellation. -/
def mixedProductGroundCubic_flowEigenfunction
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j)) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (8 / 3)
      (mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 3 axis₀) := by
  let f (x : Positions S.card) := ∑ h, α h * fragmentCoefficientDensity u (z h) x
  let g (x : Positions (n - S.card)) := ∑ h, β h * fragmentCoefficientDensity v (w h) x
  let D₁ := ∫ x, f x • bodyFrameChargeDipole m ν false Z₁ x
  let D₂ := ∫ x, g x • bodyFrameChargeDipole m ν true Z₂ x
  let Q₁ := ∫ x, f x • bodyFrameChargeQuadrupole m ν false Z₁ x
  let Q₂ := ∫ x, g x • bodyFrameChargeQuadrupole m ν true Z₂ x
  let L := coulombDipoleQuadrupoleBilinear axis₀.val
  let term : Bool → SpatialSO3 × SpatialSO3 → ℝ
    | true, p => L (toIsometry p.1 D₁) (rotateQuadrupole p.2 Q₂)
    | false, p => (-L.flip) (rotateQuadrupole p.1 Q₁) (toIsometry p.2 D₂)
  have hQ₁ := mixedBodyFrameChargeQuadrupole_transpose_trace m ν false Z₁ h₁ hN₁.le u hu z α
  have hQ₂ := mixedBodyFrameChargeQuadrupole_transpose_trace m ν true Z₂ h₂ hN₂.le v hv w β
  have hTerm (side : Bool) :
      AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight (8 / 3) (term side) := by
    cases side
    · exact quadrupoleDipole_flowEigenfunction (-L.flip) Q₁ D₂ hQ₁.1 hQ₁.2
    · exact dipoleQuadrupole_flowEigenfunction L D₁ Q₂ hQ₂.1 hQ₂.2
  have hEq : mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β 3 axis₀ =
      fun p => ∑ side, term side p := by
    funext ⟨U, V⟩
    rw [mixedProductGroundCubic_eq_dipoleQuadrupole_difference m ν Z₁ Z₂ S u v z w α β axis₀
      h₁ h₂ hN₁ hN₂ hu hv]
    simp only [Fintype.sum_bool, term, ContinuousLinearMap.neg_apply, ContinuousLinearMap.flip_apply]
    change L (toIsometry U D₁) (rotateQuadrupole V Q₂) -
      L (toIsometry V D₂) (rotateQuadrupole U Q₁) = _
    ring
  rw [hEq]
  exact AngularFlowEigenfunction.sum hTerm

end Isomerization
