import Isomerization.GroundMixedRankFourDipoleAxialSign
import Isomerization.GroundMixedOctupoleQuadrupoleAxial
import Isomerization.GroundMixedDipoleRankFourConnectivity
import Isomerization.GroundMixedQuadrupoleOctupoleAxial
import Isomerization.GroundMixedQuinticReferenceReturn

open Set

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- When the fragment carrying the higher leading rank is the source,
the axial data of a leading quintic certify the geometry of the
actual product reference on the full labelled rotation space. -/
theorem continuous_and_isPathConnected_mixedProductGroundQuintic_of_ordered_axial
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (e₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    {p q : ℕ} (hq : 1 ≤ q) (hOrder : q ≤ p) (hpq : p + q = 5)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0) :
    let P := mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β e₀
    Continuous P ∧ IsPathConnected {U | P U < 0} := by
  have hCases : (p = 4 ∧ q = 1) ∨ (p = 3 ∧ q = 2) := by omega
  rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact continuous_and_isPathConnected_mixedProductGroundQuintic_rankFourDipole_of_axial
      m ν Z₁ Z₂ S u v z w α β e₀ h₁ h₂ hN₁ hN₂ hu hv hLow₁ hLead₁ hLead₂
  · exact mixedProductGroundQuintic_octupoleQuadrupole_of_axial m ν Z₁ Z₂ S u v z w α β e₀
      h₁ h₂ hN₁ hN₂ hu hv hLow₁ hLow₂ hLead₁ hLead₂

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- In each possible positive bidegree of total degree five, the
physical product reference is continuous with a path-connected
strict negative set in the original labelled frames. -/
theorem continuous_and_isPathConnected_mixedProductGroundQuintic_of_axial
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
    (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
    (α : a → ℝ) (β : b → ℝ) (e₀ : UnitSpatialSphere)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = 5)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0) :
    let P := mixedProductBodyFrameQuintic m ν Z₁ Z₂ S u v z w α β e₀
    Continuous P ∧ IsPathConnected {U | P U < 0} := by
  by_cases hOrder : q ≤ p
  · exact continuous_and_isPathConnected_mixedProductGroundQuintic_of_ordered_axial m ν Z₁ Z₂ S u v z w α β e₀
      h₁ h₂ hN₁ hN₂ hu hv hq hOrder hpq hLow₁ hLow₂ hLead₁ hLead₂
  have hCases : (p = 1 ∧ q = 4) ∨ (p = 2 ∧ q = 3) := by omega
  rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact continuous_and_isPathConnected_mixedProductGroundQuintic_dipoleRankFour_of_axial
      m ν Z₁ Z₂ S u v z w α β e₀ h₁ h₂ hN₁ hN₂ hu hv hLow₂ hLead₁ hLead₂
  · exact mixedProductGroundQuintic_quadrupoleOctupole_of_axial
      m ν Z₁ Z₂ S u v z w α β e₀ h₁ h₂ hN₁ hN₂ hu hv hLow₁ hLow₂ hLead₁ hLead₂

section Return

local notation "Frames" => SpatialSO3 × SpatialSO3

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Q : ∀ d, Configuration (nuclearFragment m ν d))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card)
  (v : j → sobolevGraphClosure (n - S.card)) (z : a → i → ℂ) (w : b → j → ℂ)
  (α : a → ℝ) (β : b → ℝ)

local notation "Reference" =>
  mixedProductBodyFrameQuintic m ν (Q false) (Q true) S u v z w α β

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- The axial conditions replace the topological hypotheses of the
physical sublevel splice for either ordered quintic product branch. -/
theorem joinedIn_groundMixedQuinticReference_of_ordered_axial
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (v j))
    {p q : ℕ} (hq : 1 ≤ q) (hOrder : q ≤ p) (hpq : p + q = 5)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false (Q false)
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true (Q true)
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false (Q false)
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true (Q true)
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0)
    {L : ℝ}
    (Y : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hY : Continuous Y)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Q a)))
    (D C₁ C₂ : ℝ) (k₁ : ℕ) (U₀ U₁ : Frames) (e₀ e₁ : UnitSpatialSphere)
    (H : UnitSpatialSphere → ℝ) (hH : Continuous H)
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
  obtain ⟨hP, hConnected⟩ := continuous_and_isPathConnected_mixedProductGroundQuintic_of_ordered_axial
    m ν (Q false) (Q true) S u v z w α β e₁ h₁ h₂ hN₁ hN₂ hu hv hq hOrder hpq
      hLow₁ hLow₂ hLead₁ hLead₂
  exact joinedIn_groundMixedQuinticReference_of_directionArc m ν Q S u v z w α β Y hY hLayout
    D C₁ C₂ k₁ U₀ U₁ e₀ e₁ H hH hP hConnected hArc hRef hBound₁ hBound₂ r₀ r₁ hr₀ hr₁ hEndpoint₀ hEndpoint₁


set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- The physical sublevel return for every positive quintic bidegree,
with fixed nuclear labels and no ordering assumption on the ranks. -/
theorem joinedIn_groundMixedQuinticReference_of_axial
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Q false) _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Q true) _ (v j))
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = 5)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false (Q false)
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true (Q true)
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false (Q false)
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true (Q true)
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0)
    {L : ℝ}
    (Y : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hY : Continuous Y)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Q a)))
    (D C₁ C₂ : ℝ) (k₁ : ℕ) (U₀ U₁ : Frames) (e₀ e₁ : UnitSpatialSphere)
    (H : UnitSpatialSphere → ℝ) (hH : Continuous H)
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
  obtain ⟨hP, hConnected⟩ := continuous_and_isPathConnected_mixedProductGroundQuintic_of_axial
    m ν (Q false) (Q true) S u v z w α β e₁ h₁ h₂ hN₁ hN₂ hu hv hp hq hpq
      hLow₁ hLow₂ hLead₁ hLead₂
  exact joinedIn_groundMixedQuinticReference_of_directionArc m ν Q S u v z w α β Y hY hLayout
    D C₁ C₂ k₁ U₀ U₁ e₀ e₁ H hH hP hConnected hArc hRef hBound₁ hBound₂ r₀ r₁ hr₀ hr₁ hEndpoint₀ hEndpoint₁

end Return

end Isomerization
