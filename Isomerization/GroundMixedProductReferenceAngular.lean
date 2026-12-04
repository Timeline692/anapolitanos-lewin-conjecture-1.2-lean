import Isomerization.GroundMixedProductReferenceGeometry
import Isomerization.GroundMixedCoefficientHaarNodal
import Isomerization.GroundMixedCubicProductFlow
import Isomerization.GroundMixedOctupoleDipoleAngular
import Isomerization.GroundLowerMomentComparison
import Isomerization.AngularEigenvalueStrictComparison

open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

section Product

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
  (z : a → i → ℂ) (w : b → j → ℂ) (α : a → ℝ) (β : b → ℝ) (axis₀ : UnitSpatialSphere)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hN₁ : S.card = (nuclearFragment m ν false).electrons)
  (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))

local notation "Coeff" => mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β

set_option maxHeartbeats 4000000 in
private def quadrupoleProduct_flowEigenfunction
    (hLow₁ : ∀ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e 1 = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e 1 = 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight 4 (Coeff 4 axis₀) := by
  let F := coulombQuadrupoleBilinear axis₀.val
  let Q₁ : Matrix (Fin 3) (Fin 3) ℝ := ∫ p,
    (∑ l, α l * fragmentCoefficientDensity u (z l) p) • bodyFrameChargeQuadrupole m ν false Z₁ p
  let Q₂ : Matrix (Fin 3) (Fin 3) ℝ := ∫ p,
    (∑ l, β l * fragmentCoefficientDensity v (w l) p) • bodyFrameChargeQuadrupole m ν true Z₂ p
  have hD₁ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν false Z₁ u α z h₁ hN₁.le hu).2 hLow₁
  have hD₂ := (bodyFrameMixedMeanDipole_eq_zero_iff_axial_on_cone m ν true Z₂ v β w h₂ hN₂.le hv).2 hLow₂
  have h₁t := mixedBodyFrameChargeQuadrupole_transpose_trace m ν false Z₁ h₁ hN₁.le u hu z α
  have h₂t := mixedBodyFrameChargeQuadrupole_transpose_trace m ν true Z₂ h₂ hN₂.le v hv w β
  have hEq : Coeff 4 axis₀ = jointQuadrupoleAngular F (fun _ : Unit => Q₁) (fun _ : Unit => Q₂) := by
    funext U
    simpa only [F, Q₁, Q₂, jointQuadrupoleAngular, Fintype.sum_unique] using
      mixedProductBodyFrameCoefficient_four_eq_quadrupolePair m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hD₁ hD₂ U
  rw [hEq]
  exact jointQuadrupoleAngular_flowEigenfunction F (fun _ : Unit => Q₁) (fun _ : Unit => Q₂)
    (fun _ => h₁t.1) (fun _ => h₁t.2) (fun _ => h₂t.1) (fun _ => h₂t.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5500000 in
/-- The actual leading product coefficient of total degree two, three
or four has the Casimir eigenvalue of its two fragment degrees. -/
def mixedProductGroundCoefficient_flowEigenfunction_of_axial
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : Fin 4) (hk : k.val < 3) (hpq : p + q = k.val + 2)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0) :
    AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight
      (((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3) (Coeff k.succ.succ axis₀) := Classical.choice (by
  fin_cases k
  · change p + q = 2 at hpq
    obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 1 := by omega
    norm_num
    exact ⟨mixedProductGroundQuadratic_flowEigenfunction m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv⟩
  · change p + q = 3 at hpq
    have hCases : (p = 2 ∧ q = 1) ∨ (p = 1 ∧ q = 2) := by omega
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num <;>
      exact ⟨mixedProductGroundCubic_flowEigenfunction m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv⟩
  · change p + q = 4 at hpq
    have hCases : (p = 3 ∧ q = 1) ∨ (p = 1 ∧ q = 3) ∨ (p = 2 ∧ q = 2) := by omega
    rcases hCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    · exact ⟨mixedProductGroundQuartic_octupoleDipole_flowEigenfunction_of_axial
        m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hLow₁⟩
    · exact ⟨mixedProductGroundQuartic_dipoleOctupole_flowEigenfunction_of_axial
        m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv hLow₂⟩
    · exact ⟨quadrupoleProduct_flowEigenfunction m ν Z₁ Z₂ S u v z w α β axis₀ h₁ h₂ hN₁ hN₂ hu hv
        (fun e he => hLow₁ e he 1 (by decide)) (fun e he => hLow₂ e he 1 (by decide))⟩
  · exact False.elim ((by decide : ¬ (3 : ℕ) < 3) hk))

include h₁ h₂ hN₁ hN₂ hu hv in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 5200000 in
/-- A strict negative component of an entrance eigenfunction of smaller
eigenvalue meets the negative set of the actual lower permanent product
reference. Both signs are evaluated at the same fixed laboratory axis. -/
theorem exists_joinedIn_negative_mixedProductReference_of_lt_angularEigenvalue
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : Fin 4) (hk : k.val < 3) (hpq : p + q = k.val + 2)
    (hLow₁ : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hLow₂ : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (hLead₁ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e p ≠ 0)
    (hLead₂ : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e q ≠ 0)
    (H : Frames → ℝ) {eigenvalue : ℝ}
    (hH : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue H)
    (hOrder : eigenvalue < ((p : ℝ) * (p + 1) + (q : ℝ) * (q + 1)) / 3)
    (U₀ : Frames) (h₀ : H U₀ < 0) :
    ∃ U, JoinedIn {V | H V < 0} U₀ U ∧ Coeff k.succ.succ axis₀ U < 0 := by
  letI : IsTopologicalGroup SpatialSO3 :=
    { continuous_mul := continuous_multiplication, continuous_inv := continuous_inverse }
  letI : SecondCountableTopology SpatialSO3 := secondCountableTopology_spatialSO3
  have hP := mixedProductGroundCoefficient_flowEigenfunction_of_axial m ν Z₁ Z₂ S u v z w α β axis₀
    h₁ h₂ hN₁ hN₂ hu hv hp hq k hk hpq hLow₁ hLow₂
  have hNodal := ae_mixedProductBodyFrameCoefficient_ne_zero_prod m ν Z₁ Z₂ S u v z w α β k.succ.succ
    h₁ h₂ hN₁.le hN₂.le hu hv μ axis₀ hpq hLow₁ hLow₂ hLead₁ hLead₂ hP.continuous_f
  obtain ⟨U, hU, hNeg⟩ := exists_negative_reference_in_positive_component_of_angular_eigenvalue_lt
    (μ.prod μ) quadrupoleAngularFlow quadrupoleAngularWeight (fun i => (quadrupoleAngularWeight_pos i).le)
    continuous_quadrupoleAngularFlow quadrupoleAngularFlow_zero quadrupoleAngularFlow_add
    hOrder hH.neg hP hNodal U₀ (neg_pos.mpr h₀)
  exact ⟨U, by simpa only [neg_pos] using (show JoinedIn {V | 0 < -H V} U₀ U from hU), hNeg⟩

end Product

end Isomerization
