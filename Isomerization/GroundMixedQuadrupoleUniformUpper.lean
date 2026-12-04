import Isomerization.IndependentMixedChargeRotation
import Isomerization.RigidNeutralMolecularExpansion
import Isomerization.RigidTwoClusterLayout
import Isomerization.AngularSublevelLift

open MeasureTheory Set
open scoped BigOperators Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

set_option maxHeartbeats 12000000 in
/-- For the physical neutral ground spaces, independently mixed fragment
states with zero body mean dipoles give a common inverse-fifth upper bound
over every rigid frame. The two body mean quadrupoles are fixed by the mixtures. -/
theorem exists_neutralMolecular_mixed_product_fifth_upper_rigid_uniform
    {a b : Type*} [Fintype a] [Fintype b]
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
         let u (i : I) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ i
         let v (j : J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j
         let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
         ∃ K r₀ : ℝ, 0 ≤ K ∧ 1 ≤ r₀ ∧
           ∀ (z : a → EuclideanSpace ℂ I) (w : b → EuclideanSpace ℂ J) (α : a → ℝ) (β : b → ℝ),
           (∀ a, ‖z a‖ = 1) → (∀ b, ‖w b‖ = 1) →
           (∀ a, 0 ≤ α a) → (∀ b, 0 ≤ β b) → (∑ a, α a) = 1 → (∑ b, β b) = 1 →
           let f (x : Positions S.card) := ∑ a, α a * fragmentCoefficientDensity u (fun i => z a i) x
           let g (y : Positions (m.electrons - S.card)) := ∑ b, β b * fragmentCoefficientDensity v (fun j => w b j) y
           let Q₁ := ∫ x, f x • bodyFrameChargeQuadrupole m ν false (Q false) x
           let Q₂ := ∫ y, g y • bodyFrameChargeQuadrupole m ν true (Q true) y
           (∫ x, f x • bodyFrameChargeDipole m ν false (Q false) x) = 0 →
           (∫ y, g y • bodyFrameChargeDipole m ν true (Q true) y) = 0 →
           ∀ (A B : SpatialSO3) (Y : Configuration m) (c : Bool → Spatial)
             (e : {e : Spatial // ‖e‖ = 1}) (r : ℝ),
             r₀ ≤ r → c true - c false = r • e.val →
             nuclearFragmentConfiguration m Y ν false =
               translate m₁ (c false) (rotateConfiguration m₁ (SpatialSO3.toIsometry A) (Q false)) →
             nuclearFragmentConfiguration m Y ν true =
               translate m₂ (c true) (rotateConfiguration m₂ (SpatialSO3.toIsometry B) (Q true)) →
             r ^ 5 * (groundEnergy m Y - E₀) ≤
               coulombQuadrupoleBilinear e.val
                 (SpatialSO3.rotateQuadrupole A Q₁) (SpatialSO3.rotateQuadrupole B Q₂) + K / r) := by
  obtain ⟨σ, hσ, h₁, h₂, C, r₀, hC, hr₀, hExpansion⟩ :=
    exists_neutralMolecular_sixthOrder_expansion_rigid_uniform m ν Q hNuc₁ hNuc₂ hStrict
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let u (i : I) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ i
  let v (j : J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card :=
    h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hu (i : I) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u i) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ i
  have hv (j : J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (v j) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j
  obtain ⟨M, hM, hPermanent⟩ :=
    exists_neutral_permanent_sixth_upper_rigid_uniform m ν σ (Q false) (Q true)
      (fun ij : I × J => u ij.1) (fun ij : I × J => v ij.2) hn₁ hn₂ h₁ h₂
      (fun ij => hu ij.1) (fun ij => hv ij.2)
  refine ⟨σ, hσ, h₁, h₂, M + C, r₀, add_nonneg hM hC, hr₀, ?_⟩
  intro z w α β hz hw hα hβ hα₁ hβ₁ f g Q₁ Q₂ hd₁ hd₂ A B Y c e r hr hSep hY₁ hY₂
  let A' := SpatialSO3.toIsometry A
  let B' := SpatialSO3.toIsometry B
  let ZA := rotateConfiguration m₁ A' (Q false)
  let ZB := rotateConfiguration m₂ B' (Q true)
  let uA (i : I) := rotateClosedForm S.card A' (u i)
  let vB (j : J) := rotateClosedForm (m.electrons - S.card) B' (v j)
  let fA (x : Positions S.card) := ∑ a, α a * fragmentCoefficientDensity uA (fun i => z a i) x
  let gB (y : Positions (m.electrons - S.card)) := ∑ b, β b * fragmentCoefficientDensity vB (fun j => w b j) y
  obtain ⟨dispersion, hD, hBound⟩ := hExpansion A' B'
  have huA (i : I) : IsClosedFragmentGroundMinimizer m₁ ZA S.card (uA i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ (Q false) A' (u i) (hu i)
  have hvB (j : J) : IsClosedFragmentGroundMinimizer m₂ ZB (m.electrons - S.card) (vB j) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ (Q true) B' (v j) (hv j)
  have hRotation₁ := bodyFrameMixedDipoleQuadrupole_rotate m ν false (Q false)
    hn₁ h₁.le u hu (fun a i => z a i) α A
  have hRotation₂ := bodyFrameMixedDipoleQuadrupole_rotate m ν true (Q true)
    hn₂ h₂.le v hv (fun b j => w b j) β B
  have hDip₁ : (∫ x, fA x • bodyFrameChargeDipole m ν false ZA x) = 0 :=
    hRotation₁.1.trans (by rw [hd₁, map_zero])
  have hDip₂ : (∫ y, gB y • bodyFrameChargeDipole m ν true ZB y) = 0 :=
    hRotation₂.1.trans (by rw [hd₂, map_zero])
  have hMoment₁ : (∫ x, fA x • bodyFrameChargeQuadrupole m ν false ZA x) = SpatialSO3.rotateQuadrupole A Q₁ :=
    hRotation₁.2
  have hMoment₂ : (∫ y, gB y • bodyFrameChargeQuadrupole m ν true ZB y) = SpatialSO3.rotateQuadrupole B Q₂ :=
    hRotation₂.2
  have hUpper := AssignmentNeutralExpansionBound.fixed_mixed_product_upper_scaled_fifth
    (σ := σ) h₁ h₂ uA vB hBound hD hn₁ hn₂ huA hvB Y c e r hr hSep hY₁ hY₂
      z w α β hz hw hα hβ hα₁ hβ₁
      (fun ab => by
        let p : EuclideanSpace ℂ (I × J) := WithLp.toLp 2 (fun ij => z ab.1 ij.1 * w ab.2 ij.2)
        have hp : ‖p‖ = 1 := by
          simpa only [hz ab.1, hw ab.2, one_mul] using norm_productCoefficient (z ab.1) (w ab.2)
        exact hPermanent A' B' Y c e.val e.property.le hY₁ hY₂ p hp.le) hDip₁ hDip₂
  change r ^ 5 * (groundEnergy m Y - fullProductGroundEnergy m₁ ZA m₂ ZB S) ≤
    coulombQuadrupoleBilinear e.val
      (∫ x, fA x • bodyFrameChargeQuadrupole m ν false ZA x)
      (∫ y, gB y • bodyFrameChargeQuadrupole m ν true ZB y) + (M + C) / r at hUpper
  rw [hMoment₁, hMoment₂] at hUpper
  simpa only [ZA, ZB, fullProductGroundEnergy, fragmentGroundEnergy_rotate] using hUpper

/-- A negative normalized reference coefficient yields strict binding on
every sufficiently large point of the same reference ray. -/
theorem eventually_lt_of_fifth_reference_upper
    {E₀ P K r₀ : ℝ} (hP : P < 0) (E : ℝ → ℝ)
    (hUpper : ∀ r, r₀ ≤ r → r ^ 5 * (E r - E₀) ≤ P + K / r) :
    ∃ R ≥ max r₀ 1, ∀ r, R ≤ r → E r < E₀ := by
  let R := max (max r₀ 1) (K / (-P) + 1)
  refine ⟨R, le_max_left _ _, fun r hr => ?_⟩
  have hr₀ : r₀ ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr₁ : 1 ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hrPos : 0 < r := zero_lt_one.trans_le hr₁
  have hTarget : K / (-P) < r := by
    have hLarge : K / (-P) + 1 ≤ r := (le_max_right _ _).trans hr
    linarith only [hLarge]
  have hTail : K / r < -P := by
    apply (div_lt_iff₀ hrPos).2
    simpa only [mul_comm] using (div_lt_iff₀ (neg_pos.mpr hP)).1 hTarget
  have hNegative : r ^ 5 * (E r - E₀) < 0 := (hUpper r hr₀).trans_lt (by linarith only [hTail])
  by_contra! h
  exact hNegative.not_ge (mul_nonneg (pow_nonneg hrPos.le _) (sub_nonneg.mpr h))

/-- The upper bound on physical rigid frames restricts to a continuous
configuration family. Each fixed negative angle gives a strict outward ray. -/
theorem exists_twoClusterRigidLayout_with_fifth_upper
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ d, Configuration (nuclearFragment m ν d)) (e : UnitSpatialSphere)
    (E₀ K r₀ : ℝ) (P : SpatialSO3 × SpatialSO3 → ℝ)
    (hUpper : ∀ (U : SpatialSO3 × SpatialSO3) (X : Configuration m) (r : ℝ), r₀ ≤ r →
      (∀ d, nuclearFragmentConfiguration m X ν d =
        translate (nuclearFragment m ν d) (twoClusterCentre e r d)
          (rotateConfiguration (nuclearFragment m ν d) (twoClusterRotation U d).toIsometry (Q d))) →
      r ^ 5 * (groundEnergy m X - E₀) ≤ P U + K / r) :
    ∃ L ≥ 1, ∃ Y : Ici L × (SpatialSO3 × SpatialSO3) → Configuration m,
      Continuous Y ∧
      (∀ p d, nuclearFragmentConfiguration m (Y p) ν d =
        translate (nuclearFragment m ν d) (twoClusterCentre e p.1.val d)
          (rotateConfiguration (nuclearFragment m ν d) (twoClusterRotation p.2 d).toIsometry (Q d))) ∧
      (∀ p, p.1.val ^ 5 * (groundEnergy m (Y p) - E₀) ≤ P p.2 + K / p.1.val) ∧
      ∀ U, P U < 0 → ∃ R : Ici L,
        ∀ r : Ici L, R.val ≤ r.val → groundEnergy m (Y (r, U)) < E₀ := by
  obtain ⟨L₀, _, X, hX, hLayout⟩ := exists_twoClusterRigidLayout m ν Q e
  let L : ℝ := max (max L₀ r₀) 1
  have hL₀ : L₀ ≤ L := (le_max_left L₀ r₀).trans (le_max_left _ _)
  have hr₀ : r₀ ≤ L := (le_max_right L₀ r₀).trans (le_max_left _ _)
  have hL : 1 ≤ L := le_max_right _ _
  let i (r : Ici L) : Ici L₀ := ⟨r.val, hL₀.trans r.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let Y (p : Ici L × (SpatialSO3 × SpatialSO3)) := X (i p.1, p.2)
  have hY : Continuous Y := hX.comp ((hi.comp continuous_fst).prodMk continuous_snd)
  have hYLayout (p : Ici L × (SpatialSO3 × SpatialSO3)) (d : Bool) :
      nuclearFragmentConfiguration m (Y p) ν d =
        translate (nuclearFragment m ν d) (twoClusterCentre e p.1.val d)
          (rotateConfiguration (nuclearFragment m ν d) (twoClusterRotation p.2 d).toIsometry (Q d)) :=
    hLayout (i p.1, p.2) d
  have hEnergy (p : Ici L × (SpatialSO3 × SpatialSO3)) :
      p.1.val ^ 5 * (groundEnergy m (Y p) - E₀) ≤ P p.2 + K / p.1.val :=
    hUpper p.2 (Y p) p.1.val (hr₀.trans p.1.property) (hYLayout p)
  refine ⟨L, hL, Y, hY, hYLayout, hEnergy, fun U hU => ?_⟩
  let R : Ici L := ⟨max L (K / (-P U) + 1), mem_Ici.mpr (le_max_left L _)⟩
  have hR₁ : 1 ≤ R.val := hL.trans R.property
  have hRPos : 0 < R.val := zero_lt_one.trans_le hR₁
  have hScale : K / (-P U) < R.val := by
    have h : K / (-P U) + 1 ≤ R.val := le_max_right L _
    linarith only [h]
  have hError : K / R.val < -P U := by
    apply (div_lt_iff₀ hRPos).2
    simpa only [mul_comm] using (div_lt_iff₀ (neg_pos.mpr hU)).1 hScale
  have hEndpoint : P U + K / R.val < 0 := by linarith only [hError]
  exact ⟨R, strictRadialRay_of_endpoint_powerBound (fun r => groundEnergy m (Y (r, U)))
    E₀ (P U) K 5 hU hR₁ hEndpoint (fun r _ => hEnergy (r, U))⟩

end Isomerization
