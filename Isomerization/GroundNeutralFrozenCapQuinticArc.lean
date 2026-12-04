import Isomerization.ExteriorCapLeadingPolynomial
import Isomerization.ExteriorCapSixthProfile
import Isomerization.GroundNeutralLeadingProfile
import Isomerization.GroundNeutralQuinticDirectionReturn

open MeasureTheory Metric Set

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 7800000 in
/-- A physical frozen cap determines a leading Rayleigh coefficient and a
strict direction arc from the cap to a negative quintic reference. The
normalized uniform expansion along that arc uses the same frozen state. -/
theorem exists_frozenNeutralCap_quintic_reference_arc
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
      (z : PiLp 2 (fun _ : ι => ℂ)) (_ : ‖z‖ = 1) (C T δ : ℝ) (_ : 0 < δ)
      (V : Set UnitSpatialSphere) (_ : IsOpen V) (_ : V.Nonempty)
      (p : UnitSpatialSphere → ℝ)
      (_ : ∀ e, AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight 10
        (fun U => p (axis e U))) (_ : ∀ e, ∀ᵐ U ∂μ, p (axis e U) ≠ 0),
      let disp (e : UnitSpatialSphere) := D (fun _ => 0) ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩ z
      let F (k : Fin 4) (e : UnitSpatialSphere) :=
        neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z (disp e) k
      let J (r : ℝ) (e : UnitSpatialSphere) :=
        assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e.val r (fun _ => disp e) z + C * r⁻¹ ^ 7
      (∀ r > T, ∀ e ∈ V, J r e ≤ -(δ / r ^ (6 : ℕ))) →
      ∃ k : Fin 4, ∃ B ≥ 0, Continuous (F k) ∧
        (∀ j < k, ∀ e : UnitSpatialSphere, (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i)
          (fun i => z i) e.val j.succ.succ).re = 0) ∧
        (∀ r, 1 ≤ r → ∀ e, |r ^ (k.val + 3) * J r e - F k e| ≤ B / r) ∧
        ∃ e₀ ∈ V, ∃ e, JoinedIn {a | F k a < 0} e₀ e ∧ p e < 0 := by
  intro S h₁ h₂ hn₁ hn₂ u v hu hv D hD hCoords z hz C T δ hδ V hV hVne p hp hNodal disp F J hCap
  have hDisp : Continuous (fun e => (disp e).re) := by
    let direction (e : UnitSpatialSphere) : {e : Spatial // ‖e‖ = 1} :=
      ⟨e.val, mem_sphere_zero_iff_norm.mp e.property⟩
    have hDir : Continuous direction := continuous_subtype_val.subtype_mk _
    exact Complex.continuous_re.comp ((hD.continuous_direction_coefficients (fun _ => 0)).comp
      (hDir.prodMk continuous_const))
  obtain ⟨k, hLower, hF, hKind, B, hB, hApprox⟩ :=
    exists_unrotatedNeutralRayleigh_profile_with_lower_vanishing m ν Z₁ Z₂ S u v hn₁ hn₂ h₁ h₂ hu hv
      z disp C hDisp
  let R := max T 1
  have hrT {r : ℝ} (hr : r > R) : T < r := (le_max_left T 1).trans_lt hr
  have hr₁ {r : ℝ} (hr : r > R) : 1 ≤ r := (le_max_right T 1).trans hr.le
  have hNeg : ∃ e₀ ∈ V, F k e₀ < 0 := by
    rcases hKind with hk | ⟨poly, hpoly, hHom, hEq⟩
    · subst k
      have h := sixthOrderProfile_le_neg_margin_on_exterior_cap (V := V) J (F 3) R B δ
        (fun r hr e _ => hApprox r (hr₁ hr) e) (fun r hr => hCap r (hrT hr))
      obtain ⟨e₀, he₀⟩ := hVne
      exact ⟨e₀, he₀, (h e₀ he₀).trans_lt (neg_neg_of_pos hδ)⟩
    · have h := leadingPolynomial_nonpositive_and_exists_negative_on_exterior_cap (k := k.val + 3)
        hpoly hHom hV hVne J R B (fun r hr e _ => by rw [← hEq e]; exact hApprox r (hr₁ hr) e)
        (fun r hr e he => (hCap r (hrT hr) e he).trans
          (neg_nonpos.mpr (div_nonneg hδ.le (pow_nonneg (zero_le_one.trans (hr₁ hr)) _))))
      obtain ⟨e₀, he₀, he⟩ := h.2
      exact ⟨e₀, he₀, (hEq e₀).trans_lt he⟩
  obtain ⟨e₀, he₀, hStart⟩ := hNeg
  obtain ⟨e, hArc, he⟩ := exists_joinedIn_frozenNeutralCoefficient_and_quintic_negative
    μ m ν σ Z₁ Z₂ h₁ h₂ hn₁ hn₂ u v hu hv D hD hCoords z hz k e₀ p (hp e₀) (hNodal e₀) hStart
  exact ⟨k, B, hB, hF, hLower, hApprox, e₀, he₀, e, hArc, he⟩

end Isomerization
