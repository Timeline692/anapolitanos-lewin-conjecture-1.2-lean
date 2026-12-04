import Isomerization.CapThinSupport
import Isomerization.ExteriorCapCylinder
import Isomerization.PuncturedSpatialSphere

open Set Metric MeasureTheory
open scoped Topology

namespace Isomerization

/-- A nonzero leading angular profile with a null zero set has uniformly
negative values on the positive support at arbitrarily large radii. If
there were none, the leading expansion would confine that support to
arbitrarily small absolute sublevels of the profile. -/
theorem exists_uniformly_negativeLeading_along_shellWitness
    (μ : Measure Spatial) [μ.IsAddHaarMeasure]
    (u : Spatial → ℝ) (hu : Measurable u) {R₀ κ : ℝ} (hR₀ : 0 < R₀) (hκ : 0 < κ)
    (hBound : BddAbove (u '' {x | R₀ ≤ ‖x‖}))
    (hInt : ∀ x, 2 * R₀ ≤ ‖x‖ → IntegrableOn u (ball x (‖x‖ / 2)) μ)
    (hSubmean : ∀ x, 2 * R₀ ≤ ‖x‖ →
      μ.real (ball x (‖x‖ / 2)) * u x ≤ ∫ y in ball x (‖x‖ / 2), u y ∂μ)
    (H : UnitSpatialSphere → ℝ) (hH : Measurable H)
    (hZero : μ.toSphere {e | H e = 0} = 0)
    (J : ℝ → UnitSpatialSphere → ℝ) (C : ℝ) (k : ℕ)
    (hApprox : ∀ r, R₀ ≤ r → ∀ e, |r ^ k * J r e - H e| ≤ C / r)
    (hNeg : ∀ r, R₀ ≤ r → ∀ e, 0 < u (r • e.val) → J r e < 0)
    (hWitness : ∀ r, R₀ ≤ r → ∃ x, ‖x‖ = r ∧ κ / r ^ 6 ≤ u x) :
    ∃ η : ℝ, 0 < η ∧ ∀ R, R₀ ≤ R → ∃ r ≥ R, ∃ e : UnitSpatialSphere,
      0 < u (r • e.val) ∧ H e ≤ -η := by
  by_contra hn
  have hLower (ε : ℝ) (hε : 0 < ε) :
      ∃ R, R₀ ≤ R ∧ ∀ r, R ≤ r → ∀ e, 0 < u (r • e.val) → -ε < H e := by
    by_contra h
    apply hn
    refine ⟨ε, hε, fun R hR => ?_⟩
    by_contra! hMissing
    exact h ⟨R, hR, hMissing⟩
  refine shrinkingAngularSupport_contradicts_sixthOrder_shellWitness μ u hu R₀ κ hR₀ hκ
    hBound hInt hSubmean H hH hZero ?_ hWitness
  intro ε hε
  obtain ⟨R, hR, hNear⟩ := hLower ε hε
  let T := max R (C / ε)
  have hRT : R ≤ T := le_max_left _ _
  refine ⟨T, hR.trans hRT, fun r hr e he => ?_⟩
  have hRad := hR.trans (hRT.trans hr)
  have hrPos := hR₀.trans_le hRad
  have hC : C / r ≤ ε := by
    have hCe := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hr)
    exact (div_le_iff₀ hrPos).mpr (by simpa only [mul_comm] using hCe)
  have hScaled : r ^ k * J r e ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hrPos.le _) (hNeg r hRad e he).le
  exact abs_le.mpr ⟨(hNear r (hRT.trans hr) e he).le,
    by linarith only [(abs_le.mp (hApprox r hRad e)).1, hScaled, hC]⟩

/-- The leading-profile case of the exterior cap argument. The positive
support belongs to the specified physical component. The submean argument
provides an accumulation direction, and the full exterior cylinder then
belongs to that same component. -/
theorem exists_exteriorCapCylinder_of_shellWitness_and_leadingProfile
    {X : Type*} [TopologicalSpace X] (E : X → ℝ) (D : ℝ) (anchor : X)
    (μ : Measure Spatial) [μ.IsAddHaarMeasure] (u : Spatial → ℝ) (hu : Measurable u)
    {R₀ κ : ℝ} (hR₀ : 0 < R₀) (hκ : 0 < κ)
    (realize : Ici R₀ × UnitSpatialSphere → X) (hRealize : Continuous realize)
    (hBound : BddAbove (u '' {x | R₀ ≤ ‖x‖}))
    (hInt : ∀ x, 2 * R₀ ≤ ‖x‖ → IntegrableOn u (ball x (‖x‖ / 2)) μ)
    (hSubmean : ∀ x, 2 * R₀ ≤ ‖x‖ →
      μ.real (ball x (‖x‖ / 2)) * u x ≤ ∫ y in ball x (‖x‖ / 2), u y ∂μ)
    {H : UnitSpatialSphere → ℝ} (hH : Continuous H)
    (hZero : μ.toSphere {e | H e = 0} = 0)
    (J : ℝ → UnitSpatialSphere → ℝ) (C : ℝ) (k : ℕ) (hk : k ≤ 6)
    (hApprox : ∀ r, R₀ ≤ r → ∀ e, |r ^ k * J r e - H e| ≤ C / r)
    (hEnergy : ∀ (r : Ici R₀) e, 1 ≤ r.val → E (realize (r, e)) - D ≤ J r.val e)
    (hSupport : ∀ (r : Ici R₀) e, 0 < u (r.val • e.val) →
      J r.val e < 0 ∧ JoinedIn {z | E z < D} anchor (realize (r, e)))
    (hWitness : ∀ r, R₀ ≤ r → ∃ x, ‖x‖ = r ∧ κ / r ^ 6 ≤ u x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, max R₀ 1 ≤ R ∧ ∃ V : Set UnitSpatialSphere,
      IsOpen V ∧ IsPathConnected V ∧
      ∀ r : Ici R₀, R < r.val → ∀ e ∈ V,
        J r.val e ≤ -(δ / r.val ^ 6) ∧ JoinedIn {z | E z < D} anchor (realize (r, e)) := by
  letI : Fact (Module.finrank ℝ Spatial = 2 + 1) := ⟨by simp [Spatial]⟩
  letI : LocPathConnectedSpace UnitSpatialSphere :=
    ChartedSpace.locPathConnectedSpace (H := EuclideanSpace ℝ (Fin 2)) (M := UnitSpatialSphere)
  obtain ⟨η, hη, hNeg⟩ := exists_uniformly_negativeLeading_along_shellWitness μ u hu
    hR₀ hκ hBound hInt hSubmean H hH.measurable hZero J C k hApprox
    (fun r hr e he => (hSupport ⟨r, hr⟩ e he).1) hWitness
  have hFar (T : ℝ) : ∃ q : Ici R₀ × UnitSpatialSphere,
      T < q.1.val ∧ H q.2 ≤ -η ∧ JoinedIn {z | E z < D} anchor (realize q) := by
    obtain ⟨r, hr, e, he, hLead⟩ := hNeg (max R₀ (T + 1)) (le_max_left _ _)
    let s : Ici R₀ := ⟨r, (le_max_left _ _).trans hr⟩
    have hRad : T < s.val := (lt_add_one T).trans_le ((le_max_right _ _).trans hr)
    exact ⟨(s, e), hRad, hLead, (hSupport s e he).2⟩
  obtain ⟨e₀, he₀, hHit⟩ :=
    exists_negative_accumulation_of_distant_directions realize E D hH hη anchor hFar
  have hUpper (r : Ici R₀) (_ : 1 ≤ r.val) (e : UnitSpatialSphere) :
      r.val ^ k * J r.val e ≤ H e + C / r.val := by
    linarith only [(abs_le.mp (hApprox r.val r.property e)).2]
  obtain ⟨δ, hδ, R, hR, V, hV, _, hConnected, hCylinder⟩ :=
    exists_exterior_capCylinder_of_negative_leading realize hRealize E D C
      (fun p => J p.1.val p.2) hH he₀ k hk hUpper hEnergy anchor hHit
  exact ⟨δ, hδ, R, hR, V, hV, hConnected, hCylinder⟩

end Isomerization
