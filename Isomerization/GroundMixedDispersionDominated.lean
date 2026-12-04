import Isomerization.AssignmentNeutralUniformSixth
import Isomerization.GroundDispersionUniformRotations
import Isomerization.GroundMixedAxialReferenceSelection
import Isomerization.GroundMixedAxialRotation
import Isomerization.GroundMixedCoulombMomentCancellation
import Isomerization.IndependentMixedChargeMoments
import Isomerization.RigidNeutralMolecularExpansion

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 3000000 in
/-- Every retained permanent coefficient below the total leading degree
vanishes in all rigid orientations of the two mixtures. -/
theorem mixedProduct_neutralRayleighCoefficient_eq_zero_of_total_degree_lt
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (α : a → ℝ) (β : b → ℝ) (z : a → i → ℂ) (w : b → j → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    {p q : ℕ} (k : Fin 4) (hk : k.val + 2 < p + q)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false Z₁
      (LinearIsometryEquiv.refl ℝ Spatial) u α z e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true Z₂
      (LinearIsometryEquiv.refl ℝ Spatial) v β w e d = 0)
    (e : Spatial) (he : ‖e‖ = 1) :
    (∑ ab : a × b, (α ab.1 * β ab.2) *
      neutralRayleighCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) A Z₁)
        (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
        (fun ij : i × j => rotateClosedForm S.card A (u ij.1))
        (fun ij : i × j => rotateClosedForm (n - S.card) B (v ij.2))
        e (WithLp.toLp 2 (fun ij => z ab.1 ij.1 * w ab.2 ij.2)) 0 k) = 0 := by
  simpa only [neutralRayleighCoefficient, Complex.zero_re, ite_self, sub_zero] using
    bodyFrameMixedGroundCoulombCoefficient_of_unit_eq_zero_of_lower_axial
      m ν Z₁ Z₂ S A B u v α β z w h₁ h₂ hNe₁ hNe₂ hu hv k.succ.succ hk
      (fun e he d hd => (bodyFrameComplexAxialMixedMoment_on_cone_zero_rotation_iff
        m ν false Z₁ A u α z d).mpr (fun x hx => hLeft x hx d hd) e he)
      (fun e he d hd => (bodyFrameComplexAxialMixedMoment_on_cone_zero_rotation_iff
        m ν true Z₂ B v β w d).mpr (fun x hx => hRight x hx d hd) e he) e he

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
/-- If the normalized product mixture cancels every permanent term
through fifth degree, physical dispersion yields a uniform strictly
negative inverse-sixth margin over the entire labelled rigid exterior. -/
theorem exists_neutralMolecular_mixedProduct_dispersion_margin_rigid_uniform
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ d, Configuration (nuclearFragment m ν d))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (nuclearFragment m ν d).electrons) <
        ∑ d, fragmentGroundEnergy (nuclearFragment m ν d) (Q d) (p.val d)) :
    ∃ σ : Fin m.electrons → Bool, clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      (let S := electronicRegionIndices (some ∘ σ) false
       let m₁ := nuclearFragment m ν false
       let m₂ := nuclearFragment m ν true
       ∃ (h₁ : S.card = m₁.electrons) (h₂ : m.electrons - S.card = m₂.electrons),
         let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
         let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
         let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
         let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
         let U := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
         let V := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
         let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
         ∃ δ R : ℝ, 0 < δ ∧ 1 ≤ R ∧
           ∀ (ρ : GroundCoefficientMixture I) (τ : GroundCoefficientMixture J) (p q : ℕ),
             6 ≤ p + q →
             (∀ e ∈ complexNullCone, ∀ d < p, ρ.axialMoment m ν false (Q false) U e d = 0) →
             (∀ e ∈ complexNullCone, ∀ d < q, τ.axialMoment m ν true (Q true) V e d = 0) →
             ∀ (A B : SpatialSO3) (e : {e : Spatial // ‖e‖ = 1})
               (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
               R ≤ r → c true - c false = r • e.val →
               nuclearFragmentConfiguration m Y ν false =
                 translate m₁ (c false) (rotateConfiguration m₁ A.toIsometry (Q false)) →
               nuclearFragmentConfiguration m Y ν true =
                 translate m₂ (c true) (rotateConfiguration m₂ B.toIsometry (Q true)) →
               r ^ (6 : ℕ) * (groundEnergy m Y - E₀) ≤ -δ) := by
  classical
  obtain ⟨σ, hσ, h₁, h₂, C, r₀, _, hr₀, hExpansion⟩ :=
    exists_neutralMolecular_sixthOrder_expansion_rigid_uniform m ν Q hNuc₁ hNuc₂ hStrict
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let U := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
  let V := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
  let u (ij : I × J) := U ij.1
  let v (ij : I × J) := V ij.2
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card :=
    h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hU (i : I) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (U i) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ i
  have hV (j : J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (V j) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j
  choose Disp hDisp hBound using hExpansion
  have hCoords (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
      AssignmentZeroCentreGroundCoordinates m ν σ (rotateConfiguration m₁ A (Q false))
        (rotateConfiguration m₂ B (Q true)) h₁.le h₂.le
        (fun i => rotateClosedForm S.card A (u i)) (fun i => rotateClosedForm (m.electrons - S.card) B (v i)) :=
    exists_assignmentRigidGroundBasisCoordinates σ m₁ (Q false) m₂ (Q true) A B (fun _ => 0) hb₁ hb₂
      (fragmentBindingCondition_of_le_charge m₁ _ h₁.le) (fragmentBindingCondition_of_le_charge m₂ _ h₂.le)
  obtain ⟨d, hd, hD⟩ :=
    exists_uniform_positive_assignmentDispersion_rotations (m := m) (ν := ν) (σ := σ)
      (Z₁ := Q false) (Z₂ := Q true) (h₁ := h₁.le) (h₂ := h₂.le) (u := u) (v := v)
      Disp hn₁ hn₂ hDisp hCoords
  let R := max r₀ (2 * C / d)
  refine ⟨σ, hσ, h₁, h₂, d / 2, R, by positivity, hr₀.trans (le_max_left _ _), ?_⟩
  intro ρ τ p q hpq hLeft hRight A B e Y c r hR hSep hY₁ hY₂
  let A' := A.toIsometry
  let B' := B.toIsometry
  let ZA := rotateConfiguration m₁ A' (Q false)
  let ZB := rotateConfiguration m₂ B' (Q true)
  let uA (ij : I × J) := rotateClosedForm S.card A' (u ij)
  let vB (ij : I × J) := rotateClosedForm (m.electrons - S.card) B' (v ij)
  let zw (ab : Fin ρ.size × Fin τ.size) : EuclideanSpace ℂ (I × J) :=
    WithLp.toLp 2 (fun ij => ρ.coefficient ab.1 ij.1 * τ.coefficient ab.2 ij.2)
  let weight (ab : Fin ρ.size × Fin τ.size) := ρ.weight ab.1 * τ.weight ab.2
  have hn (ab : Fin ρ.size × Fin τ.size) : ‖zw ab‖ = 1 :=
    (norm_productCoefficient (ρ.coefficient ab.1) (τ.coefficient ab.2)).trans
      (by rw [ρ.norm_coefficient, τ.norm_coefficient, mul_one])
  have hWeight (ab : Fin ρ.size × Fin τ.size) : 0 ≤ weight ab :=
    mul_nonneg (ρ.weight_nonneg ab.1) (τ.weight_nonneg ab.2)
  have hSum : ∑ ab, weight ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [weight, ← Finset.mul_sum, τ.sum_weight, mul_one, ρ.sum_weight]
  have huA (ij : I × J) : IsClosedFragmentGroundMinimizer m₁ ZA S.card (uA ij) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ (Q false) A' _ (hU ij.1)
  have hvB (ij : I × J) : IsClosedFragmentGroundMinimizer m₂ ZB (m.electrons - S.card) (vB ij) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ (Q true) B' _ (hV ij.2)
  let permanent (k : Fin 4) := ∑ ab, weight ab * neutralRayleighCoefficient m ν ZA ZB S uA vB e.val (zw ab) 0 k
  have hZero (k : Fin 4) : permanent k = 0 :=
    mixedProduct_neutralRayleighCoefficient_eq_zero_of_total_degree_lt m ν (Q false) (Q true) S A' B' U V
      ρ.weight τ.weight (fun a i => ρ.coefficient a i) (fun b j => τ.coefficient b j)
      hn₁ hn₂ h₁.le h₂.le hU hV k (by omega) hLeft hRight e.val e.property
  have hr : r₀ ≤ r := (le_max_left _ _).trans hR
  have hEnergy := (hBound A' B').fixed_ensemble_upper_scaled_sixth_of_dispersion_lower_bound
    (hDisp A' B') hn₁ hn₂ huA hvB e zw hn weight hWeight hSum
    (fun c ab => hD c A B e (zw ab) (hn ab)) (fun k _ => hZero k) Y c r hr hSep hY₁ hY₂
  change r ^ 6 * (groundEnergy m Y - fullProductGroundEnergy m₁ ZA m₂ ZB S) ≤ permanent 3 - d + C / r at hEnergy
  rw [hZero 3, zero_sub] at hEnergy
  have hE : fullProductGroundEnergy m₁ ZA m₂ ZB S = fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S := by
    simp only [ZA, ZB, fullProductGroundEnergy, fragmentGroundEnergy_rotate]
  rw [hE] at hEnergy
  have hrPos : 0 < r := zero_lt_one.trans_le (hr₀.trans hr)
  have hError : C / r ≤ d / 2 := by
    apply (div_le_iff₀ hrPos).2
    have hScale : 2 * C ≤ r * d := (div_le_iff₀ hd).mp ((le_max_right r₀ (2 * C / d)).trans hR)
    linarith only [hScale]
  linarith only [hEnergy, hError]

end Isomerization
