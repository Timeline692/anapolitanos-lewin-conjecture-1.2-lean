import Isomerization.GroundQuinticAngularReferenceReturn
import Isomerization.GroundDispersionStrictAngularSupersolution

open MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxHeartbeats 4500000 in
/-- For the actual sixth-order Rayleigh coefficient on a frozen body
slice, a strictly negative entrance reaches a negative quintic
reference within its own strict direction component. -/
theorem exists_joinedIn_physical_quintic_slice_reference_negative
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ
      (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) h₁ h₂
      (fun i => rotateClosedForm (electronicRegionIndices (some ∘ σ) false).card A (u i))
      (fun i => rotateClosedForm (n - (electronicRegionIndices (some ∘ σ) false).card) B (v i)) D)
    (hCoords : AssignmentZeroCentreGroundCoordinates m ν σ
      (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) h₁ h₂
      (fun i => rotateClosedForm (electronicRegionIndices (some ∘ σ) false).card A (u i))
      (fun i => rotateClosedForm (n - (electronicRegionIndices (some ∘ σ) false).card) B (v i)))
    (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ = 1) (e₀ : UnitSpatialSphere) (p : UnitSpatialSphere → ℝ)
    (hp : AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
      (fun V => p (axis e₀ V))) (hNodal : ∀ᵐ V ∂μ, p (axis e₀ V) ≠ 0) :
    let S := electronicRegionIndices (some ∘ σ) false
    let U (e : UnitSpatialSphere) := (D (fun _ => 0)
      ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩ z).re -
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) A Z₁)
        (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
        (fun i => rotateClosedForm S.card A (u i))
        (fun i => rotateClosedForm (n - S.card) B (v i)) (fun i => z i) (fun i => z i) e.val 5).re
    0 < U e₀ → ∃ e, JoinedIn {x | 0 < U x} e₀ e ∧ p e < 0 := by
  intro S U hStart
  letI : InnerProductSpace ℝ (FermionAmbientL2 n) := InnerProductSpace.complexToReal
  let c : Bool → Spatial := fun _ => 0
  obtain ⟨I, J, _, hDisp⟩ := hD.exists_harmonicDispersionCoefficients
  let Q := dipoleDirectionQuadratic (I z) (J z)
  let K := bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v (fun i => z i) (fun i => z i) 5
  let f (x : Spatial) := ‖Q x‖ ^ 2 - K x
  have hf : ContDiff ℝ 2 f :=
    ((contDiff_dipoleDirectionQuadratic _ _).norm_sq ℝ).sub
      (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S A B u v _ _ 5)
  have hEq (e : UnitSpatialSphere) : f e.val = U e := by
    let dir : {a : Spatial // ‖a‖ = 1} :=
      ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩
    change ‖Q e.val‖ ^ 2 - K e.val = (D c dir z).re - _
    rw [hDisp c dir z, Complex.ofReal_re]
    dsimp only [K]
    rw [bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S A B u v (fun i => z i) (fun i => z i)
      hn₁ hn₂ h₁ h₂ hu hv 5 e.val dir.property]
  obtain ⟨d, L, hd, hL, hFirst, hSecond, hLap⟩ := exists_unitDirection_orbitJet f hf e₀
  have hFunction : (fun e : UnitSpatialSphere => f e.val) = U := funext hEq
  have hCont : Continuous U := hFunction ▸ hf.continuous.comp continuous_subtype_val
  obtain ⟨b, hb, hSup⟩ := exists_strictAngularSupersolution_bodyFrame_quintic hn₁ hn₂ hu hv A B hD hCoords
  have hSuper (V : SpatialSO3) :
      6 * b ≤ (∑ k, quadrupoleAverageWeight k * L k V) + 10 * U (axis e₀ V) := by
    have h := hSup c z hz (axis e₀ V)
    change 18 * b ≤ unitDirectionAngularLaplacian U (axis e₀ V) + 30 * U (axis e₀ V) at h
    rw [← hFunction, hLap V] at h
    change 18 * b ≤ 3 * (∑ k, quadrupoleAverageWeight k * L k V) + 30 * f (axis e₀ V).val at h
    rw [hEq] at h
    linarith only [h]
  exact exists_joinedIn_positiveDirections_and_quintic_reference_negative
    μ e₀ U p hCont d L hd hL
    (by simpa only [hEq] using hFirst) hSecond (by positivity : 0 < 6 * b) hSuper hp hNodal hStart

end Isomerization
