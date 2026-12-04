import Isomerization.DispersionStrictPositivity
import Isomerization.NeutralRayleighTrial

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- The coefficient isometry onto the isolated product ground span in the
zero-center reference geometry. -/
def AssignmentZeroCentreGroundCoordinates {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)) : Prop :=
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := translate m₁ 0 Z₁
  let Y₂ := translate m₂ 0 Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
  ∃ a : PiLp 2 (fun _ : ι => ℂ) ≃ₗᵢ[ℂ] fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂,
    ∀ z, (a z).val = assignmentGroundProductSum σ (fun _ => 0) Finset.univ (fun i => z i) u v

set_option maxHeartbeats 6500000 in
/-- For each unit direction, the actual assignment dispersion is strictly
positive on some unit coefficient vector in the complete ground space. -/
theorem AssignmentNeutralDispersionModel.exists_unit_positive_at_zero_centers
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hCoords : AssignmentZeroCentreGroundCoordinates m ν σ Z₁ Z₂ h₁ h₂ u v)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (e : {e : Spatial // ‖e‖ = 1}) :
    ∃ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 ∧ 0 < (D (fun _ => 0) e z).re := by
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let c : Bool → Spatial := fun _ => 0
  let Y₁ := translate m₁ 0 Z₁
  let Y₂ := translate m₂ 0 Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
  let E₀ := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let J := fullProductAmbientEmbedding S
  let d₁ := fragmentShapeDipole m ν false Z₁
  let d₂ := fragmentShapeDipole m ν true Z₂
  obtain ⟨a, ha⟩ := hCoords
  obtain ⟨W, U, hW, hWeak, hPair⟩ := hD c e
  have hEnergy : fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S = E₀ := by
    simp only [Y₁, Y₂, E₀, fullProductGroundEnergy, fragmentGroundEnergy_translate]
  have hWeak' (f : FermionAmbientL2 n) (w : fullProductFormDomain S) :
      fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) w (U f).val =
        inner ℂ (J w) (f - P f) := by
    rw [hEnergy]
    exact hWeak f w
  obtain ⟨q, hqNorm, f, _, hF, hPositive⟩ :=
    exists_positive_productDipoleDispersion_pairing
      m₁ Y₁ m₂ Y₂ S hn₁ hn₂ h₁ h₂ hb₁ hb₂ e.val d₁ d₂ e.property U hWeak'
  let z := a.symm q
  have hAz : a z = q := a.apply_symm_apply q
  have hCoordsFormula : q.val = assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v :=
    (congrArg Subtype.val hAz).symm.trans (ha z)
  have hWF : W z = f := by
    apply PiLp.ext
    intro s
    apply Lp.ext
    have hG := assignmentGroundProductSum_ae σ c Finset.univ (fun i => z i) u v s
    rw [← hCoordsFormula] at hG
    filter_upwards [hW z s, hF s, hG] with x h1 h2 h3
    rw [h1, h2, h3]
    have hZero : x - (fun _ : Fin n => (0 : Spatial)) = x := sub_zero x
    simp only [groundDipoleSourceSpinor, productDipoleMultiplier, c, ite_self, hZero]
    rfl
  refine ⟨z, (a.symm.norm_map q).trans hqNorm, ?_⟩
  change 0 < (D c e z).re
  rw [hPair z, hWF]
  exact hPositive

private theorem exists_first_negative_of_nonpos (a : Fin 4 → ℝ)
    (hNonpos : ∀ j, a j ≤ 0) (hLast : a 3 < 0) :
    ∃ k : Fin 4, (∀ j < k, a j = 0) ∧ a k < 0 := by
  classical
  let s := Finset.univ.filter fun j => a j < 0
  have hs : s.Nonempty := ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLast⟩⟩
  let k := s.min' hs
  have hk : k ∈ s := Finset.min'_mem s hs
  refine ⟨k, ?_, (Finset.mem_filter.mp hk).2⟩
  intro j hj
  refine le_antisymm (hNonpos j) (le_of_not_gt fun hNeg => ?_)
  exact (not_lt_of_ge (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeg⟩))) hj

set_option maxHeartbeats 6500000 in
/-- If the permanent Rayleigh terms are nonpositive along a unit direction,
strict dipole dispersion gives a strict full molecular bound below the
isolated reference energy at every sufficiently large separation on that ray. -/
theorem AssignmentNeutralExpansionBound.eventually_groundEnergy_below_reference_of_nonpos_permanent
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ} {C r₀ : ℝ}
    (hBound : AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v D (fun Y _ _ => groundEnergy m Y) C r₀)
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hCoords : AssignmentZeroCentreGroundCoordinates m ν σ Z₁ Z₂ h₁ h₂ u v)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (e : {e : Spatial // ‖e‖ = 1}) :
    let S := electronicRegionIndices (some ∘ σ) false
    (∀ (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ = 1 → ∀ j : Fin 4,
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z i) e.val j.succ.succ).re
        ≤ 0) →
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      R ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      groundEnergy m Y < fullProductGroundEnergy (nuclearFragment m ν false) Z₁
        (nuclearFragment m ν true) Z₂ S := by
  intro S hPermanent
  obtain ⟨z, hz, hPositive⟩ :=
    hD.exists_unit_positive_at_zero_centers hCoords hn₁ hn₂ e
  let a := neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z (D (fun _ => 0) e z)
  have hNonpos (j : Fin 4) : a j ≤ 0 := by
    dsimp only [a, neutralRayleighCoefficient]
    split <;> linarith only [hPermanent z hz j, hPositive]
  have hLast : a 3 < 0 := by
    simp only [a, neutralRayleighCoefficient, if_true]
    linarith only [hPermanent z hz (3 : Fin 4), hPositive]
  obtain ⟨k, hLower, hk⟩ := exists_first_negative_of_nonpos a hNonpos hLast
  exact hBound.eventually_below_reference_of_trial hD hn₁ hn₂ hu hv e z hz k hLower hk

end Isomerization
