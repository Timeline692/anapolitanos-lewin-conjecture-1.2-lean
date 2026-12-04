import Isomerization.GroundQuinticEnsembleUniformUpper
import Isomerization.GroundMixedQuinticAllFrames
import Isomerization.IndependentMixedChargeMoments

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 3000000 in
/-- The final permanent coefficient in the neutral expansion is exactly
the fifth-degree direction function of the independent ground mixtures. -/
theorem mixedProduct_neutralRayleighCoefficient_three_eq_fifth
    {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
    (α : a → ℝ) (β : b → ℝ) (z : a → i → ℂ) (w : b → j → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))
    (e : Spatial) (he : ‖e‖ = 1) :
    (∑ ab : a × b, (α ab.1 * β ab.2) *
      neutralRayleighCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) A Z₁)
        (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
        (fun ij : i × j => rotateClosedForm S.card A (u ij.1))
        (fun ij : i × j => rotateClosedForm (n - S.card) B (v ij.2))
        e (WithLp.toLp 2 (fun ij => z ab.1 ij.1 * w ab.2 ij.2)) 0 3) =
      bodyFrameMixedGroundCoulombFifth m ν Z₁ Z₂ S A B u v α β z w e := by
  have hEq := weightedBodyFrameGroundCoulombFifth_of_unit m ν Z₁ Z₂ S A B
    (fun ij : i × j => u ij.1) (fun ij : i × j => v ij.2)
    (fun ab : a × b => α ab.1 * β ab.2)
    (fun ab ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ab ij => z ab.1 ij.1 * w ab.2 ij.2)
    h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2) he
  simpa only [bodyFrameMixedGroundCoulombFifth, neutralRayleighCoefficient, Complex.zero_re,
    ite_self, sub_zero] using hEq.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6500000 in
/-- For a leading fifth-degree product reference, the body-frame axial
conditions alone give the lower cancellations at every rigid orientation.
One inverse-sixth remainder works for all orientations of both fragments
and of the separation direction. -/
theorem exists_neutralMolecular_mixedProduct_sixth_upper_rigid_uniform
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
         let U := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
         let V := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
         let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
         ∃ C r₀ : ℝ, 0 ≤ C ∧ 1 ≤ r₀ ∧
           ∀ (z : a → EuclideanSpace ℂ I) (w : b → EuclideanSpace ℂ J) (α : a → ℝ) (β : b → ℝ),
             (∀ a, ‖z a‖ = 1) → (∀ b, ‖w b‖ = 1) →
             (∀ a, 0 ≤ α a) → (∀ b, 0 ≤ β b) → (∑ a, α a) = 1 → (∑ b, β b) = 1 →
             ∀ (p q : ℕ), p + q = 5 →
               (∀ e ∈ complexNullCone, ∀ d < p, bodyFrameComplexAxialMixedMoment m ν false (Q false)
                 (LinearIsometryEquiv.refl ℝ Spatial) U α (fun a i => z a i) e d = 0) →
               (∀ e ∈ complexNullCone, ∀ d < q, bodyFrameComplexAxialMixedMoment m ν true (Q true)
                 (LinearIsometryEquiv.refl ℝ Spatial) V β (fun b j => w b j) e d = 0) →
               ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {e : Spatial // ‖e‖ = 1})
                 (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
                 r₀ ≤ r → c true - c false = r • e.val →
                 nuclearFragmentConfiguration m Y ν false =
                   translate m₁ (c false) (rotateConfiguration m₁ A (Q false)) →
                 nuclearFragmentConfiguration m Y ν true =
                   translate m₂ (c true) (rotateConfiguration m₂ B (Q true)) →
                 r ^ (6 : ℕ) * (groundEnergy m Y - E₀) ≤
                   bodyFrameMixedGroundCoulombFifth m ν (Q false) (Q true) S A B U V
                     α β (fun a i => z a i) (fun b j => w b j) e.val + C / r) := by
  obtain ⟨σ, hσ, h₁, h₂, C, r₀, hC, hr₀, hUpper⟩ :=
    exists_neutralMolecular_ensemble_sixth_upper_rigid_uniform (β := a × b) m ν Q hNuc₁ hNuc₂ hStrict
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let U := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
  let V := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card :=
    h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hU (i : I) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (U i) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ i
  have hV (j : J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (V j) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j
  refine ⟨σ, hσ, h₁, h₂, C, r₀, hC, hr₀, ?_⟩
  intro z w α β hz hw hα hβ hsα hsβ p q hpq hLeft hRight A B e Y c r hr hSep hY₁ hY₂
  let zw (ab : a × b) : EuclideanSpace ℂ (I × J) :=
    WithLp.toLp 2 (fun ij => z ab.1 ij.1 * w ab.2 ij.2)
  let weight (ab : a × b) := α ab.1 * β ab.2
  have hn (ab : a × b) : ‖zw ab‖ = 1 :=
    (norm_productCoefficient (z ab.1) (w ab.2)).trans (by rw [hz, hw, mul_one])
  have hWeight (ab : a × b) : 0 ≤ weight ab := mul_nonneg (hα ab.1) (hβ ab.2)
  have hSum : ∑ ab : a × b, weight ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [weight, ← Finset.mul_sum, hsβ, mul_one, hsα]
  have hZero (k : Fin 4) (hk : k < 3) :=
    mixedProduct_neutralRayleighCoefficient_eq_zero_for_all_frames m ν (Q false) (Q true) S U V
      α β (fun a i => z a i) (fun b j => w b j)
      hn₁ hn₂ h₁.le h₂.le hU hV hLeft hRight hpq A B e.val e.property k hk
  have hEnergy := hUpper zw weight hn hWeight hSum A B e hZero Y c r hr hSep hY₁ hY₂
  have hFinal := mixedProduct_neutralRayleighCoefficient_three_eq_fifth
    m ν (Q false) (Q true) S A B U V α β (fun a i => z a i) (fun b j => w b j)
    hn₁ hn₂ h₁.le h₂.le hU hV e.val e.property
  exact hEnergy.trans_eq (congrArg (· + C / r) hFinal)

end Isomerization
