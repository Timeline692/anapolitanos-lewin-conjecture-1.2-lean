import Isomerization.GroundMixedQuinticReferenceSlice
import Isomerization.GroundLowerQuinticDirectionArc
import Isomerization.GroundPhysicalQuinticArc

open MeasureTheory Set

noncomputable section
namespace Isomerization

open SpatialSO3
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000

local notation "Frames" => SpatialSO3 × SpatialSO3

section Ensemble

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Q : ∀ d, Configuration (nuclearFragment m ν d))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ)

local notation "Reference" =>
  mixedProductBodyFrameQuintic m ν (Q false) (Q true) S u v z w α β

/-- A common strict direction for the entrance and the physical
product reference gives a splice in the actual molecular sublevel.
The two inequalities evaluate the same configuration after the
common aligning rotation. -/
theorem joinedIn_groundMixedQuinticReference_of_directionArc
    {L : ℝ}
    (Y : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hY : Continuous Y)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Q a)))
    (D C₁ C₂ : ℝ) (k₁ : ℕ) (U₀ U₁ : Frames) (e₀ e₁ : UnitSpatialSphere)
    (H : UnitSpatialSphere → ℝ) (hH : Continuous H)
    (hP : Continuous (Reference e₁)) (hConnected : IsPathConnected {U | Reference e₁ U < 0})
    (hArc : ∃ e, JoinedIn {a | H a < 0} e₀ e ∧ Reference e U₀ < 0)
    (hRef : Reference e₁ U₁ < 0)
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ a,
      r.val ^ k₁ * (groundEnergy m (Y (r, (a, U₀))) - D) ≤ H a + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ (6 : ℕ) * (groundEnergy m (Y (r, (e₁, U))) - D) ≤ Reference e₁ U + C₂ / r.val)
    (r₀ r₁ : Ici L) (hr₀ : 1 ≤ r₀.val) (hr₁ : 1 ≤ r₁.val)
    (hEndpoint₀ : H e₀ + C₁ / r₀.val < 0) (hEndpoint₁ : Reference e₁ U₁ + C₂ / r₁.val < 0) :
    JoinedIn {Y : Configuration m | groundEnergy m Y < D}
      (Y (r₀, (e₀, U₀))) (Y (r₁, (e₁, U₁))) := by
  obtain ⟨e, hArc, he⟩ := hArc
  obtain ⟨V, hV⟩ := axis_surjective e e₁
  have hCross : Reference e₁ (V * U₀.1, V * U₀.2) < 0 :=
    (mixedProductBodyFrameQuintic_commonRotation m ν (Q false) (Q true) S u v z w α β
      e e₁ V U₀ hV).trans_lt he
  exact joinedIn_groundQuinticReference_at_fixed_endpoints m ν Q Y hY hLayout D C₁ C₂ k₁ U₀ U₁ e₀ e₁
    hH hP hConnected hArc V hV hCross hRef hBound₁ hBound₂ r₀ r₁ hr₀ hr₁ hEndpoint₀ hEndpoint₁

/-- The uniform molecular expectation estimate on a product mixture
specializes to the labelled rigid chart with the same reference coefficient
as the orientation path theorem. -/
theorem groundEnergy_directionalLayout_mixedProduct_sixth_upper
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ k, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (u k))
    (hv : ∀ k, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (v k))
    (D C r₀ : ℝ) {L : ℝ} (hL : r₀ ≤ L)
    (Y : Ici L × (UnitSpatialSphere × Frames) → Configuration m)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Q a)))
    (hBound : ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {e : Spatial // ‖e‖ = 1})
      (W : Configuration m) (c : Bool → Spatial) (r : ℝ),
        r₀ ≤ r → c true - c false = r • e.val →
        nuclearFragmentConfiguration m W ν false =
          translate (nuclearFragment m ν false) (c false)
            (rotateConfiguration (nuclearFragment m ν false) A (Q false)) →
        nuclearFragmentConfiguration m W ν true =
          translate (nuclearFragment m ν true) (c true)
            (rotateConfiguration (nuclearFragment m ν true) B (Q true)) →
        r ^ (6 : ℕ) * (groundEnergy m W - D) ≤
          bodyFrameMixedGroundCoulombFifth m ν (Q false) (Q true) S A B u v α β z w e.val + C / r) :
    ∀ (r : Ici L) (e : UnitSpatialSphere) (U : Frames),
      r.val ^ (6 : ℕ) * (groundEnergy m (Y (r, (e, U))) - D) ≤ Reference e U + C / r.val := by
  intro r e U
  let direction : {e : Spatial // ‖e‖ = 1} :=
    ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩
  let c := twoClusterCentre e r.val
  have hSep : c true - c false = r.val • direction.val := by
    simp only [c, direction, twoClusterCentre, if_true, Bool.false_eq_true, if_false, sub_zero]
  rw [mixedProductBodyFrameQuintic_eq_fifth m ν (Q false) (Q true) S u v z w α β h₁ h₂ hNe₁ hNe₂ hu hv]
  exact hBound U.1.toIsometry U.2.toIsometry direction (Y (r, (e, U))) c r.val
    (hL.trans r.property) hSep (hLayout (r, (e, U)) false) (hLayout (r, (e, U)) true)

variable [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3] (μ : Measure SpatialSO3)
  [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ k, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (u k))
  (hv : ∀ k, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (v k))
  {p q : ℕ} (hpq : p + q = 5)
  (hLeft : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false (Q false)
    (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
  (hRight : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true (Q true)
    (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
  (hL : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false (Q false)
    (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
  (hR : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true (Q true)
    (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0)

include μ h₁ h₂ hNe₁ hNe₂ hu hv hpq hLeft hRight hL hR in
/-- When a lower permanent order determines the entrance, its
positive margin component reaches a negative physical quintic at
the same frozen fragment frames. -/
theorem exists_joinedIn_lowerPositiveDirections_and_mixedProductReference_negative
    (U : Frames) (e₀ : UnitSpatialSphere) (k : Fin 5) (H : UnitSpatialSphere → ℝ)
    (hEigen : AngularFlowEigenfunction quadrupoleAverageRotation quadrupoleAverageWeight
      ((k.val : ℝ) * ((k.val : ℝ) + 1) / 3) (fun V => H (axis e₀ V)))
    (he : 0 < H e₀) :
    ∃ e, JoinedIn {a | 0 < H a} e₀ e ∧ Reference e U < 0 := by
  exact exists_joinedIn_lowerPositiveDirections_and_quintic_reference_negative μ e₀ k H
    (fun e => Reference e U) hEigen
    (mixedProductBodyFrameQuintic_axis_flowEigenfunction m ν (Q false) (Q true) S u v z w α β
      h₁ h₂ hNe₁ hNe₂ hu hv e₀ U)
    (ae_mixedProductBodyFrameQuintic_ne_zero_on_slice m ν (Q false) (Q true) S u v z w α β
      h₁ h₂ hNe₁ hNe₂ hu hv μ e₀ U hpq hLeft hRight hL hR) he

include μ h₁ h₂ hNe₁ hNe₂ hu hv hpq hLeft hRight hL hR in
/-- The physical sixth-order dispersion-minus-permanent margin reaches
a negative value of the same mixed product reference used by the
rigid-ray estimate, within its own strict direction component. -/
theorem exists_joinedIn_physical_quintic_slice_mixedProductReference_negative
    {N : ℕ} {ι : Type*} [Fintype ι] (σ : Fin N → Bool)
    {hN₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {hN₂ : N - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    (f : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (g : ι → sobolevGraphClosure (N - (electronicRegionIndices (some ∘ σ) false).card))
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < N - (electronicRegionIndices (some ∘ σ) false).card)
    (hf : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (f i))
    (hg : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (g i))
    (U : Frames)
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ
      (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry (Q false))
      (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry (Q true)) hN₁ hN₂
      (fun i => rotateClosedForm (electronicRegionIndices (some ∘ σ) false).card U.1.toIsometry (f i))
      (fun i => rotateClosedForm (N - (electronicRegionIndices (some ∘ σ) false).card) U.2.toIsometry (g i)) D)
    (hCoords : AssignmentZeroCentreGroundCoordinates m ν σ
      (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry (Q false))
      (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry (Q true)) hN₁ hN₂
      (fun i => rotateClosedForm (electronicRegionIndices (some ∘ σ) false).card U.1.toIsometry (f i))
      (fun i => rotateClosedForm (N - (electronicRegionIndices (some ∘ σ) false).card) U.2.toIsometry (g i)))
    (ψ : PiLp 2 (fun _ : ι => ℂ)) (hψ : ‖ψ‖ = 1) (e₀ : UnitSpatialSphere) :
    let T := electronicRegionIndices (some ∘ σ) false
    let margin (e : UnitSpatialSphere) := (D (fun _ => 0)
      ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩ ψ).re -
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry (Q false))
        (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry (Q true)) T
        (fun i => rotateClosedForm T.card U.1.toIsometry (f i))
        (fun i => rotateClosedForm (N - T.card) U.2.toIsometry (g i)) (fun i => ψ i) (fun i => ψ i) e.val 5).re
    0 < margin e₀ → ∃ e, JoinedIn {a | 0 < margin a} e₀ e ∧ Reference e U < 0 := by
  exact exists_joinedIn_physical_quintic_slice_reference_negative μ hn₁ hn₂ hf hg
    U.1.toIsometry U.2.toIsometry hD hCoords ψ hψ e₀ (fun e => Reference e U)
    (mixedProductBodyFrameQuintic_axis_flowEigenfunction m ν (Q false) (Q true) S u v z w α β
      h₁ h₂ hNe₁ hNe₂ hu hv e₀ U)
    (ae_mixedProductBodyFrameQuintic_ne_zero_on_slice m ν (Q false) (Q true) S u v z w α β
      h₁ h₂ hNe₁ hNe₂ hu hv μ e₀ U hpq hLeft hRight hL hR)

end Ensemble

end Isomerization
