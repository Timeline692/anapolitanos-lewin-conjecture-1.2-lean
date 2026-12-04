import Isomerization.GroundPermanentAxisEigenfunction
import Isomerization.GroundLowerMomentComparison
import Isomerization.GroundLowerQuinticDirectionArc
import Isomerization.GroundPhysicalQuinticArc
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity
import Isomerization.NeutralRayleighTrial

open MeasureTheory Metric Set

noncomputable section
namespace Isomerization

open SpatialSO3

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6200000 in
/-- At any of the four retained orders, a negative coefficient of the
actual neutral Rayleigh trial is connected through its negative directions
to a negative quintic reference. -/
theorem exists_joinedIn_frozenNeutralCoefficient_and_quintic_negative
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true)) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
      (h₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
      (_ : 0 < S.card) (_ : 0 < n - S.card)
      (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (_ : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
      (_ : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
      (D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ)
      (_ : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
      (_ : AssignmentZeroCentreGroundCoordinates m ν σ Z₁ Z₂ h₁ h₂ u v)
      (z : PiLp 2 (fun _ : ι => ℂ)) (_ : ‖z‖ = 1) (k : Fin 4)
      (e₀ : UnitSpatialSphere) (p : UnitSpatialSphere → ℝ)
      (_ : AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
        (fun V => p (axis e₀ V))) (_ : ∀ᵐ V ∂μ, p (axis e₀ V) ≠ 0),
      let F (e : UnitSpatialSphere) :=
        neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z
          (D (fun _ => 0) ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩ z) k
      F e₀ < 0 → ∃ e, JoinedIn {a | F a < 0} e₀ e ∧ p e < 0 := by
  intro S h₁ h₂ hn₁ hn₂ u v hu hv D hD hCoords z hz k e₀ p hp hNodal F hStart
  by_cases hk : k = 3
  · subst k
    have hLast : (3 : Fin 4).succ.succ = (5 : Fin 6) := rfl
    have hMargin (e : UnitSpatialSphere) :
        (D (fun _ => 0) ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩ z).re -
          (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false)
            (fun i => u i) (fun i => v i) (fun i => z i) (fun i => z i) e.val 5).re = -F e := by
      change _ = -(neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z
        (D (fun _ => 0) ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩ z) 3)
      simp only [neutralRayleighCoefficient, if_true, hLast, neg_sub]
      rfl
    have h := exists_joinedIn_physical_quintic_slice_reference_negative μ hn₁ hn₂ hu hv 1 1 (D := D)
      (by simpa only [rotateConfiguration_one, rotateClosedForm_one] using hD)
      (by simpa only [rotateConfiguration_one, rotateClosedForm_one] using hCoords) z hz e₀ p hp hNodal
    have hArc : 0 < -F e₀ → ∃ e, JoinedIn {a | 0 < -F a} e₀ e ∧ p e < 0 := by
      simpa only [rotateConfiguration_one, rotateClosedForm_one, hMargin] using h
    simpa only [neg_pos] using hArc (neg_pos.mpr hStart)
  · let j : Fin 5 := ⟨k.val + 2, by
        have h : k.val ≠ 3 := fun h => hk (Fin.ext h)
        omega⟩
    have hIdent (e : UnitSpatialSphere) : F e =
        (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i)
          (fun i => z i) e.val k.succ.succ).re := by
      simp only [F, neutralRayleighCoefficient, if_neg hk, sub_zero]
    have hEigen : AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight
        ((j.val : ℝ) * ((j.val : ℝ) + 1) / 3) (fun V => -F (axis e₀ V)) := by
      have h := (bodyFrameMultipoleMatrixCoefficient_axis_flowEigenfunction
        m ν Z₁ Z₂ S 1 1 u v (fun i => z i) (fun i => z i) hn₁ hn₂ h₁ h₂ hu hv k.succ.succ e₀).neg
      simpa only [hIdent, rotateConfiguration_one, rotateClosedForm_one] using h
    obtain ⟨e, he, hNeg⟩ := exists_joinedIn_lowerPositiveDirections_and_quintic_reference_negative
      μ e₀ j (fun e => -F e) p hEigen hp hNodal (neg_pos.mpr hStart)
    exact ⟨e, by simpa only [neg_pos] using he, hNeg⟩

end Isomerization
