import Isomerization.ClosePairNeutralContactDispersion
import Isomerization.ClosePairGroundSpanTransport
import Isomerization.NeutralSmoothContactEnsemble

open MeasureTheory
open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

/-- The same-point contact criterion for the actual induced neutral pair.
An `O(r⁻⁷)` smooth expectation of a normalized projected correlated state
forces a strict inverse-sixth Dirichlet margin on the new pair. All
constants are selected before the contact geometry or state. -/
def ClosePairContactEnsembleMargin
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {β : Type*} [Fintype β]
    (m : Molecule) (ν : Fin m.nuclei → ι) (a b : ι) : Prop :=
    let M := nuclearSubset m ν {a, b}
    let ν' := nuclearSubsetInsertLabel m ν a {b}
    ∀ (Z : ∀ i, Configuration (nuclearFragment M ν' i)),
      0 < (nuclearFragment M ν' false).nuclei → 0 < (nuclearFragment M ν' true).nuclei →
      ∀ (σ' : Fin M.electrons → Bool), clusterAssignmentAllocation σ' = neutralFragmentAllocation M ν' →
      let S' := electronicRegionIndices (some ∘ σ') false
      ∀ (h₁ : S'.card = (nuclearFragment M ν' false).electrons)
        (h₂ : M.electrons - S'.card = (nuclearFragment M ν' true).electrons) (C₀ : ℝ), 0 ≤ C₀ →
          let u := coulombGroundBasisFormOfBinding (nuclearFragment M ν' false) (Z false)
            (fragmentBindingCondition_of_le_charge (nuclearFragment M ν' false) (Z false) h₁.le)
          let v := coulombGroundBasisFormOfBinding (nuclearFragment M ν' true) (Z true)
            (fragmentBindingCondition_of_le_charge (nuclearFragment M ν' true) (Z true) h₂.le)
          ∃ δ R : ℝ, 0 < δ ∧ 1 ≤ R ∧ ∀ r ≥ R, ∀ (e : {e : Spatial // ‖e‖ = 1})
            (Y : Configuration m) (c : ι → Spatial),
            let W := nuclearSubsetConfiguration m Y ν {a, b}
            let cd (i : Bool) := c (closePairFragmentLabel a b i)
            c b - c a = r • e.val →
            (∀ i, nuclearFragmentConfiguration M W ν' i = translate (nuclearFragment M ν' i) (cd i) (Z i)) →
            (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10) →
            let U := fun i => (translateFermionL2 _ (c a) (formEmbedding _ (u i))).val
            let V := fun j => (translateFermionL2 _ (c b) (formEmbedding _ (v j))).val
            ∀ (σ : Fin n → ι) (S : Finset (Fin n)) (T : Finset (Fin S.card)),
              (∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a) →
              (∀ j : {j : Fin S.card // j ∉ T},
                σ ((clusterInsideIndex S).symm j.val).val ≠ a ∧ σ ((clusterInsideIndex S).symm j.val).val ≠ b) →
              (∀ i : {i : Fin n // i ∉ S}, σ i.val = b) →
              ∀ (hL : T.card = S'.card) (hR : n - S.card = M.electrons - S'.card)
                (A : β → FermionAmbientL2 T.card) (B : β → FermionAmbientL2 (S.card - T.card))
                (D : FermionAmbientL2 (n - S.card)),
                (∀ j, castFermionAmbientL2 hL (A j) ∈ Submodule.span ℂ (Set.range U)) →
                castFermionAmbientL2 hR D ∈ Submodule.span ℂ (Set.range V) →
                Orthonormal ℂ B → (∑ j, ‖A j‖ ^ 2) = 1 → ‖D‖ = 1 →
                let G := smoothAssignedPairCross m Y ν c σ a b S T (r / 10) (8 * (r / 10))
                let z := spinorAmbientProduct S (∑ j, spinorAmbientProduct T (A j) (B j)) D
                (∑ s : Spins n, ∫ x, G x * ‖z s x‖ ^ 2) ≤ C₀ * r⁻¹ ^ 7 →
                closedDirichletGroundEnergy M W (clusterOccupationSector (r / 10) cd (neutralFragmentAllocation M ν')) ≤
                  (∑ i, fragmentGroundEnergy (nuclearFragment M ν' i) (Z i) (nuclearFragment M ν' i).electrons) -
                    2 * δ / r ^ (6 : ℕ)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 18000000 in
theorem exists_closePair_contact_margin_of_smoothAssignedPairCross
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {β : Type*} [Fintype β]
    (m : Molecule) (ν : Fin m.nuclei → ι) {a b : ι} (hab : a ≠ b) :
    ClosePairContactEnsembleMargin (n := n) (β := β) m ν a b := by
  unfold ClosePairContactEnsembleMargin
  intro M ν' Z hNuc₁ hNuc₂ σ' hσ' S' h₁ h₂ C₀ hC₀ u v
  have hn₁ : 0 < S'.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos M ν' false hNuc₁
  have hn₂ : 0 < M.electrons - S'.card := h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos M ν' true hNuc₂
  let hb₁ := fragmentBindingCondition_of_le_charge (nuclearFragment M ν' false) (Z false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge (nuclearFragment M ν' true) (Z true) h₂.le
  ·
    letI := nonempty_coulombGroundBasisIndices_of_binding (nuclearFragment M ν' false) (Z false) hb₁
    obtain ⟨C, hC, hEnsemble⟩ := exists_smoothAssignedPairCross_contact_ensemble (n := n) (β := β)
      m ν hab σ' (Z false) (Z true) u v hn₁ hn₂ h₁ h₂
      (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding _ _ hb₁)
      (isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding _ _ hb₂)
    obtain ⟨δ, R₁, hδ, hR₁, hEnergy⟩ := exists_closePair_neutralSector_contact_margin_of_ensemble
      (β := β) M ν' Z hNuc₁ hNuc₂ σ' hσ' h₁ h₂
    let R₂ := max (10 * sourceScale M ν' (Z false) (Z true)) ((C₀ + C) / δ)
    refine ⟨δ, max R₁ R₂, hδ, hR₁.trans (le_max_left _ _), ?_⟩
    intro r hr e Y c W cd hSep hLayout hNuc U V σ S T hAct hPart hThird hL hR A B D hA hD hB hSum hDnorm G z hCross
    have hr₁ : R₁ ≤ r := (le_max_left _ _).trans hr
    have hr₂ : R₂ ≤ r := (le_max_right _ _).trans hr
    have hrPos : 0 < r := zero_lt_one.trans_le (hR₁.trans hr₁)
    have hU : Orthonormal ℂ U :=
      orthonormal_translated_ambientCoulombGroundBasisFormOfBinding _ _ hb₁ (c a)
    have hV : Orthonormal ℂ V :=
      orthonormal_translated_ambientCoulombGroundBasisFormOfBinding _ _ hb₂ (c b)
    obtain ⟨q, hq, hEq⟩ := hEnsemble Y c e.val r ((le_max_left _ _).trans hr₂) e.property hSep
      (hLayout false) (hLayout true) hNuc hU hV σ S T hAct hPart hThird hL hR A B D hA hD hB hSum hDnorm
    have hScale : (C₀ + C) * r⁻¹ ^ 7 ≤ δ / r ^ (6 : ℕ) := by
      have hBound : C₀ + C ≤ r * δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hr₂)
      rw [inv_pow, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (pow_pos hrPos _) (pow_pos hrPos _)).mpr
      rw [show r ^ (7 : ℕ) = r * r ^ (6 : ℕ) by ring]
      nlinarith only [mul_le_mul_of_nonneg_right hBound (pow_nonneg hrPos.le 6)]
    refine hEnergy r hr₁ e W cd hSep hLayout q (fun j => ‖A j‖ ^ 2) hq (fun j => sq_nonneg ‖A j‖) hSum ?_
    have hLow := (abs_le.mp hEq).1
    dsimp only at hLow
    change -(C * r⁻¹ ^ 7) ≤ (∑ s : Spins n, ∫ x, G x * ‖z s x‖ ^ 2) - _ at hLow
    calc
      _ ≤ (∑ s : Spins n, ∫ x, G x * ‖z s x‖ ^ 2) + C * r⁻¹ ^ 7 := by linarith only [hLow]
      _ ≤ C₀ * r⁻¹ ^ 7 + C * r⁻¹ ^ 7 := add_le_add_right hCross _
      _ ≤ δ / r ^ (6 : ℕ) := by rw [← add_mul]; exact hScale

end Isomerization
