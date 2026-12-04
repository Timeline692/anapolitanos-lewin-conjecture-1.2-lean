import Isomerization.GroundMixedProductReferenceEqualAngular
import Isomerization.GroundMixedProductReferenceSeparation
import Isomerization.GroundDipoleEntranceAnalytic
import Isomerization.AngularSublevelLift

open MeasureTheory Set
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

section Dipole

variable
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (ψ : i × j → ℂ) (hψ : ψ ≠ 0)
    (z : a → i → ℂ) (hz : ∀ a, z a ≠ 0) (w : b → j → ℂ) (hw : ∀ b, w b ≠ 0)
    (α : a → ℝ) (β : b → ℝ) (hα : ∀ a, 0 ≤ α a) (hβ : ∀ b, 0 ≤ β b)
    (hSum₁ : ∑ a, α a = 1) (hSum₂ : ∑ b, β b = 1) (axis₀ d e : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (v j))
    (hA : (bodyFrameDipoleGroundPencil m ν false (Q false) (LinearIsometryEquiv.refl ℝ Spatial)
      u (fun i => (d.val i : ℂ))).PosDef)
    (hB : (bodyFrameDipoleGroundPencil m ν true (Q true) (LinearIsometryEquiv.refl ℝ Spatial)
      v (fun i => (e.val i : ℂ))).PosDef)

local notation "Entrance" => fun W : Frames => Complex.re (bodyFrameMultipoleMatrixCoefficient m ν
  (rotateConfiguration (nuclearFragment m ν false) (toIsometry (Prod.fst W)) (Q false))
  (rotateConfiguration (nuclearFragment m ν true) (toIsometry (Prod.snd W)) (Q true)) S
  (fun ij : i × j => rotateClosedForm (Finset.card S) (toIsometry (Prod.fst W)) (u (Prod.fst ij)))
  (fun ij : i × j => rotateClosedForm (n - Finset.card S) (toIsometry (Prod.snd W)) (v (Prod.snd ij)))
  ψ ψ (Subtype.val axis₀) 2)

local notation "Reference" =>
  mixedProductBodyFrameCoefficient m ν (Q false) (Q true) S u v z w α β 2 axis₀

private theorem axialDipole_nonzero_of_pencil_posDef
    {k : ℕ} {ι c : Type*} [Fintype ι] [Fintype c]
    (mol : Molecule) (sideOf : Fin mol.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment mol sideOf side)) (f : ι → sobolevGraphClosure k)
    (hK : 0 < k) (hNe : k ≤ (nuclearFragment mol sideOf side).electrons)
    (hf : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment mol sideOf side) Z k (f i))
    (coeff : c → ι → ℂ) (hCoeff : ∀ a, coeff a ≠ 0) (weight : c → ℝ)
    (hWeight : ∀ a, 0 ≤ weight a) (hSum : ∑ a, weight a = 1) (direction : Spatial)
    (hTest : (bodyFrameDipoleGroundPencil mol sideOf side Z (LinearIsometryEquiv.refl ℝ Spatial)
      f (fun i => (direction i : ℂ))).PosDef) :
    ∃ x ∈ complexNullCone, bodyFrameComplexAxialMixedMoment mol sideOf side Z
      (LinearIsometryEquiv.refl ℝ Spatial) f weight coeff x 1 ≠ 0 := by
  by_contra! hZero
  have hD := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone
    mol sideOf side Z f weight coeff hK hNe hf).2 hZero
  have hPos := bodyFrameMixedMeanDipole_inner_pos_of_pencil_posDef mol sideOf side Z f hK hNe hf
    coeff hCoeff weight hWeight hSum direction hTest
  rw [hD, inner_zero_right] at hPos
  exact (lt_irrefl _) hPos

include hψ hz hw hα hβ hSum₁ hSum₂ h₁ h₂ hN₁ hN₂ hu hv hA hB in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 6500000 in
/-- The strict negative component of a physical quadratic entrance reaches
the mixed quadratic reference when both fragment dipole pencils admit
positive definite tests. These tests rule out negative proportionality. -/
theorem exists_joinedIn_groundMixedDipoleReference_of_pencils_posDef
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (U₀ : Frames) (hStart : Entrance U₀ < 0) :
    ∃ U, JoinedIn {W | Entrance W < 0} U₀ U ∧ Reference U < 0 := by
  let fu : i × j → sobolevGraphClosure S.card := fun ij => u ij.1
  let fv : i × j → sobolevGraphClosure (n - S.card) := fun ij => v ij.2
  have hH := bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground
    m ν (Q false) (Q true) S fu fv ψ ψ axis₀.val h₁ h₂ hN₁ hN₂
    (fun ij => hu ij.1) (fun ij => hv ij.2)
  obtain ⟨Hₘ, hAnalytic, hExtend⟩ := bodyFrameMultipoleMatrixCoefficient_second_re_has_analytic_extension_of_ground
    m ν (Q false) (Q true) S fu fv ψ ψ axis₀.val h₁ h₂ hN₁ hN₂
    (fun ij => hu ij.1) (fun ij => hv ij.2)
  have hLow₁ (x) (_ : x ∈ complexNullCone) (s : ℕ) (hs : s < 1) :
      bodyFrameComplexAxialMixedMoment m ν false (Q false)
        (LinearIsometryEquiv.refl ℝ Spatial) u α z x s = 0 := by
    obtain rfl : s = 0 := by omega
    exact bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν false (Q false) _ u α z x hN₁
  have hLow₂ (x) (_ : x ∈ complexNullCone) (s : ℕ) (hs : s < 1) :
      bodyFrameComplexAxialMixedMoment m ν true (Q true)
        (LinearIsometryEquiv.refl ℝ Spatial) v β w x s = 0 := by
    obtain rfl : s = 0 := by omega
    exact bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν true (Q true) _ v β w x hN₂
  have hLead₁ := axialDipole_nonzero_of_pencil_posDef m ν false (Q false) u h₁ hN₁.le hu
    z hz α hα hSum₁ d.val hA
  have hLead₂ := axialDipole_nonzero_of_pencil_posDef m ν true (Q true) v h₂ hN₂.le hv
    w hw β hβ hSum₂ e.val hB
  have hCompare := exists_joinedIn_negative_mixedProductReference_or_negativeProportional μ
    m ν (Q false) (Q true) S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv
    (p := 1) (q := 1) (by decide) (by decide) 0 (by decide) (by decide)
    hLow₁ hLow₂ hLead₁ hLead₂ Entrance hH Hₘ hAnalytic hExtend (by norm_num) U₀ hStart
  rcases hCompare with hArc | ⟨_, c, hc, hMultiple⟩
  · exact hArc
  · exfalso
    apply mixedProductGroundQuadratic_not_negativeProportional_of_dipole_pencils
      m ν (Q false) (Q true) S u v ψ hψ z hz w hw α β hα hβ hSum₁ hSum₂ axis₀ d e
      h₁ h₂ hN₁ hN₂ hu hv hA hB
    exact ⟨-c, neg_pos.mpr hc, fun W => by simpa only [neg_neg] using hMultiple W⟩

include hψ hz hw hα hβ hSum₁ hSum₂ h₁ h₂ hN₁ hN₂ hu hv hA hB in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 6500000 in
/-- The quadratic angular splice lifts to the actual strict molecular
sublevel between any prescribed endpoints satisfying the strict trial
margins and the uniform radial bounds. -/
theorem joinedIn_groundMixedDipoleReference_of_pencils_posDef
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {L : ℝ} (Y : Ici L × Frames → Configuration m) (hY : Continuous Y)
    (D C₁ C₂ : ℝ) (r₀ r₁ : Ici L) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val) (U₀ U₁ : Frames)
    (hStart : Entrance U₀ < 0) (hRef : Reference U₁ < 0)
    (hEnd₀ : Entrance U₀ + C₁ / r₀.val < 0) (hEnd₁ : Reference U₁ + C₂ / r₁.val < 0)
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ 3 * (groundEnergy m (Y (r, U)) - D) ≤ Entrance U + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ 3 * (groundEnergy m (Y (r, U)) - D) ≤ Reference U + C₂ / r.val) :
    JoinedIn {W | groundEnergy m W < D} (Y (r₀, U₀)) (Y (r₁, U₁)) := by
  obtain ⟨U, hLeft, hNeg⟩ := exists_joinedIn_groundMixedDipoleReference_of_pencils_posDef
    m ν Q S u v ψ hψ z hz w hw α β hα hβ hSum₁ hSum₂ axis₀ d e h₁ h₂ hN₁ hN₂ hu hv hA hB μ U₀ hStart
  obtain ⟨hPCont, hConnected⟩ := mixedProductGroundQuadratic_dipoleDipole_of_axial
    m ν (Q false) (Q true) S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv
    (axialDipole_nonzero_of_pencil_posDef m ν false (Q false) u h₁ hN₁.le hu z hz α hα hSum₁ d.val hA)
    (axialDipole_nonzero_of_pencil_posDef m ν true (Q true) v h₂ hN₂.le hv w hw β hβ hSum₂ e.val hB)
  have hRight := hConnected.joinedIn U hNeg U₁ hRef
  have hH := bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground
    m ν (Q false) (Q true) S (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2) ψ ψ axis₀.val
    h₁ h₂ hN₁ hN₂ (fun ij => hu ij.1) (fun ij => hv ij.2)
  have hRay₀ := strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (Y (r, U₀)))
    D (Entrance U₀) C₁ 3 hStart hr₀ hEnd₀ (fun r hr => hBound₁ r hr U₀)
  have hRay₁ := strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (Y (r, U₁)))
    D (Reference U₁) C₂ 3 hRef hr₁ hEnd₁ (fun r hr => hBound₂ r hr U₁)
  exact joinedIn_lift_of_multipoleBounds_at_fixed_endpoints Y hY (groundEnergy m) D
    hH.continuous_f hPCont hLeft hRight C₁ C₂ 3 3 hBound₁ hBound₂ r₀ r₁ hRay₀ hRay₁

end Dipole

end Isomerization
