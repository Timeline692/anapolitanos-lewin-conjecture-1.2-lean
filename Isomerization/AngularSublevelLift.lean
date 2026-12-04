import Isomerization.Bridge
import Mathlib.Analysis.Convex.PathConnected

open Set

noncomputable section
namespace Isomerization

/-- A compact path on which the leading coefficient is negative has a strictly
negative normalized energy margin at every sufficiently large separation. -/
theorem uniformNegativePowerBoundOnPath {A : Type*} [TopologicalSpace A]
    {a b : A} (p : Path a b) {H : A → ℝ} (hH : Continuous H) (hNeg : ∀ t, H (p t) < 0)
    {L : ℝ} (E : Ici L → A → ℝ) (D C : ℝ) (k : ℕ)
    (hBound : ∀ r : Ici L, 1 ≤ r.val → ∀ q, r.val ^ k * (E r q - D) ≤ H q + C / r.val) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, max L 1 ≤ R ∧
      ∀ (r : Ici L), R ≤ r.val → ∀ t, r.val ^ k * (E r (p t) - D) ≤ -δ := by
  obtain ⟨η, hη, hMargin⟩ := negativeMarginOnPath p hH hNeg
  let R := max (max L 1) (2 * C / η)
  refine ⟨η / 2, half_pos hη, R, le_max_left _ _, ?_⟩
  intro r hr t
  have hr₁ : 1 ≤ r.val := (le_max_right L 1).trans ((le_max_left _ _).trans hr)
  have hrPos : 0 < r.val := zero_lt_one.trans_le hr₁
  have hScale : 2 * C ≤ r.val * η := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hr)
  have hError : C / r.val ≤ η / 2 := (div_le_iff₀ hrPos).mpr (by nlinarith only [hScale])
  exact (hBound r hr₁ (p t)).trans (by linarith only [hMargin t, hError])

private theorem lt_of_negative_normalized_energy {r E D : ℝ} (hr : 0 ≤ r) (k : ℕ)
    (hNeg : r ^ k * (E - D) < 0) : E < D :=
  lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg (pow_nonneg hr k) (sub_nonneg.mpr h))) hNeg

/-- An endpoint whose leading upper bound is already strict at its prescribed
radius stays in the strict sublevel along the outward fixed-angle ray. -/
theorem strictRadialRay_of_endpoint_powerBound {L : ℝ} {r₀ : Ici L} (E : Ici L → ℝ)
    (D H C : ℝ) (k : ℕ) (hH : H < 0) (hr₀ : 1 ≤ r₀.val) (hEndpoint : H + C / r₀.val < 0)
    (hBound : ∀ r : Ici L, 1 ≤ r.val → r.val ^ k * (E r - D) ≤ H + C / r.val) :
    ∀ r : Ici L, r₀.val ≤ r.val → E r < D := by
  intro r hr
  have hr₁ : 1 ≤ r.val := hr₀.trans hr
  have hrNonneg : 0 ≤ r.val := zero_le_one.trans hr₁
  have hUpper : H + C / r.val < 0 := by
    by_cases hC : 0 ≤ C
    · exact (add_le_add_left (div_le_div_of_nonneg_left hC (zero_lt_one.trans_le hr₀) hr) H).trans_lt hEndpoint
    · exact add_neg_of_neg_of_nonpos hH (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) hrNonneg)
  exact lt_of_negative_normalized_energy hrNonneg k ((hBound r hr₁).trans_lt hUpper)

/-- A compact negative angular arc lifts to the true strict sublevel at every
sufficiently large fixed separation. The threshold is chosen after the arc. -/
theorem exists_joinedIn_lift_of_negativePowerBound
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {L : ℝ}
    (realize : Ici L × A → X) (hRealize : Continuous realize)
    (E : X → ℝ) (D C : ℝ) (k : ℕ) {H : A → ℝ} (hH : Continuous H) {a b : A}
    (hArc : JoinedIn {q | H q < 0} a b)
    (hBound : ∀ r : Ici L, 1 ≤ r.val → ∀ q, r.val ^ k * (E (realize (r, q)) - D) ≤ H q + C / r.val) :
    ∃ R : ℝ, max L 1 ≤ R ∧ ∀ (r : Ici L), R ≤ r.val →
      JoinedIn {x | E x < D} (realize (r, a)) (realize (r, b)) := by
  obtain ⟨p, hp⟩ := hArc
  obtain ⟨δ, hδ, R, hR, hMargin⟩ :=
    uniformNegativePowerBoundOnPath p hH hp (fun r q => E (realize (r, q))) D C k hBound
  refine ⟨R, hR, ?_⟩
  intro r hr
  have hrPos : 0 ≤ r.val := zero_le_one.trans ((le_max_right L 1).trans (hR.trans hr))
  have hArcEnergy : JoinedIn {q | E (realize (r, q)) < D} a b := ⟨p, fun t =>
    lt_of_negative_normalized_energy hrPos k ((hMargin r hr t).trans_lt (neg_lt_zero.mpr hδ))⟩
  exact (hArcEnergy.map (hRealize.comp (continuous_const.prodMk continuous_id))).mono
    (fun _ ⟨q, hq, heq⟩ => heq ▸ hq)

private theorem joinedIn_lift_of_strictRadialRay
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {L : ℝ}
    (realize : Ici L × A → X) (hRealize : Continuous realize) (E : X → ℝ) (D : ℝ)
    (a : A) (r₀ r₁ : Ici L) (hr : r₀.val ≤ r₁.val)
    (hRay : ∀ r : Ici L, r₀.val ≤ r.val → E (realize (r, a)) < D) :
    JoinedIn {x | E x < D} (realize (r₀, a)) (realize (r₁, a)) := by
  have hSelf : r₀.val ≤ r₀.val := le_rfl
  have hI : IsPathConnected (Ici r₀.val) := (convex_Ici r₀.val).isPathConnected ⟨r₀.val, hSelf⟩
  have hConnected : IsPathConnected {r : Ici L | r₀.val ≤ r.val} :=
    hI.preimage_coe (Ici_subset_Ici.mpr r₀.property)
  exact ((hConnected.joinedIn r₀ hSelf r₁ hr).map
    (hRealize.comp (continuous_id.prodMk continuous_const))).mono
    (fun _ ⟨r, hr', heq⟩ => heq ▸ hRay r hr')

/-- Follow two angular charts out to one radius and splice their strict
arcs across a strict fixed-radius connection. The charts may have different angular
parameters, coefficients and powers. -/
theorem joinedIn_splice_of_multipoleBounds_at_fixed_endpoints
    {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] {L : ℝ}
    (leftChart : Ici L × A → X) (hLeftChart : Continuous leftChart)
    (rightChart : Ici L × B → X) (hRightChart : Continuous rightChart) (E : X → ℝ) (D : ℝ)
    {a u : A} {v b : B} {H : A → ℝ} {P : B → ℝ} (hH : Continuous H) (hP : Continuous P)
    (left : JoinedIn {q | H q < 0} a u) (right : JoinedIn {q | P q < 0} v b)
    (hMeet : ∀ r : Ici L, leftChart (r, u) ∈ {x | E x < D} →
      JoinedIn {x | E x < D} (leftChart (r, u)) (rightChart (r, v)))
    (C₁ C₂ : ℝ) (k₁ k₂ : ℕ)
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ q, r.val ^ k₁ * (E (leftChart (r, q)) - D) ≤ H q + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ q, r.val ^ k₂ * (E (rightChart (r, q)) - D) ≤ P q + C₂ / r.val)
    (r₀ r₁ : Ici L)
    (hRay₀ : ∀ r : Ici L, r₀.val ≤ r.val → E (leftChart (r, a)) < D)
    (hRay₁ : ∀ r : Ici L, r₁.val ≤ r.val → E (rightChart (r, b)) < D) :
    JoinedIn {x | E x < D} (leftChart (r₀, a)) (rightChart (r₁, b)) := by
  obtain ⟨R₁, hR₁, hLeft⟩ :=
    exists_joinedIn_lift_of_negativePowerBound leftChart hLeftChart E D C₁ k₁ hH left hBound₁
  obtain ⟨R₂, _, hRight⟩ :=
    exists_joinedIn_lift_of_negativePowerBound rightChart hRightChart E D C₂ k₂ hP right hBound₂
  let R := max (max R₁ R₂) (max r₀.val r₁.val)
  have h₁ : R₁ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : R₂ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  let r : Ici L := ⟨R, (le_max_left L 1).trans (hR₁.trans h₁)⟩
  have h₀ : r₀.val ≤ r.val := (le_max_left _ _).trans (le_max_right _ _)
  have h₁' : r₁.val ≤ r.val := (le_max_right _ _).trans (le_max_right _ _)
  have hStart := joinedIn_lift_of_strictRadialRay leftChart hLeftChart E D a r₀ r h₀ hRay₀
  have hEnd := joinedIn_lift_of_strictRadialRay rightChart hRightChart E D b r₁ r h₁' hRay₁
  have hFirst := hLeft r h₁
  have hMiddle := hMeet r hFirst.target_mem
  exact hStart.trans (hFirst.trans (hMiddle.trans ((hRight r h₂).trans hEnd.symm)))

/-- Connect prescribed endpoints by following their strict radial rays to a
common separation and lifting two buffered angular arcs there. The two powers
and their remainder constants may differ. -/
theorem joinedIn_lift_of_multipoleBounds_at_fixed_endpoints
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] {L : ℝ}
    (realize : Ici L × A → X) (hRealize : Continuous realize) (E : X → ℝ) (D : ℝ)
    {a b w : A} {H P : A → ℝ} (hH : Continuous H) (hP : Continuous P)
    (left : JoinedIn {q | H q < 0} a w) (right : JoinedIn {q | P q < 0} w b)
    (C₁ C₂ : ℝ) (k₁ k₂ : ℕ)
    (hBound₁ : ∀ r : Ici L, 1 ≤ r.val → ∀ q, r.val ^ k₁ * (E (realize (r, q)) - D) ≤ H q + C₁ / r.val)
    (hBound₂ : ∀ r : Ici L, 1 ≤ r.val → ∀ q, r.val ^ k₂ * (E (realize (r, q)) - D) ≤ P q + C₂ / r.val)
    (r₀ r₁ : Ici L)
    (hRay₀ : ∀ r : Ici L, r₀.val ≤ r.val → E (realize (r, a)) < D)
    (hRay₁ : ∀ r : Ici L, r₁.val ≤ r.val → E (realize (r, b)) < D) :
    JoinedIn {x | E x < D} (realize (r₀, a)) (realize (r₁, b)) :=
  joinedIn_splice_of_multipoleBounds_at_fixed_endpoints realize hRealize realize hRealize E D
    hH hP left right (fun _ h => JoinedIn.refl h) C₁ C₂ k₁ k₂ hBound₁ hBound₂ r₀ r₁ hRay₀ hRay₁

end Isomerization
