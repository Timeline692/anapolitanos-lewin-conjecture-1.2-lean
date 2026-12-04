import Isomerization.HighBlockFragmentIdentification

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

/-- The calibrated high inverse and its dipole source estimates, on the
assignment cell and with the fragment form of the actual configuration. -/
def HighBlockAtConfiguration {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (S : Finset (Fin n))
    (hZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card)
    (v : ι → sobolevGraphClosure (n - S.card)) (C A M g R ρ : ℝ)
    (σ : Fin n → Bool) (c centres : Bool → Spatial) : Prop :=
  let H := FermionAmbientL2 n
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := translate m₁ (c false) Z₁
  let Y₂ := translate m₂ (c true) Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
  let cpos : Positions n := fun i => if i ∈ S then c false else c true
  let T := ambientScaledProductBallCutoff cpos R
  let K0 := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K0 :=
    finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let P := cutoffRangeProjection K0 T
  let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let J0 := fullProductAmbientEmbedding S
  let JD := HighCellEmbedding S ρ centres σ
  let Q0 := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let Q := HighCellDomain S ρ centres σ P
  let BD := HighCellDecoupled m Y ν S ρ centres σ E
  ∃ U : H →L[ℂ] Q0, ∃ UR : H →L[ℂ] Q,
    (∀ t (w : fullProductFormDomain S), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (U t).val =
      inner ℂ (J0 w) (t - P0 t)) ∧
    (∀ t (w : Q), BD w.val (UR t).val = inner ℂ (JD w.val) t) ∧
    (∀ w : Q, (g / 2) * ‖JD w.val‖ ^ 2 ≤ (BD w.val w.val).re) ∧
    ‖(HighCellCoupling S ρ centres σ P).comp UR‖ ≤ (g / 2)⁻¹ ∧
    ∀ e : Spatial, ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
      ∃ w : H, (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
        groundDipoleSourceSpinor S cpos e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
        ‖w‖ ≤ M ∧ ‖w - T w‖ ≤ A / R ∧
        ‖inner ℂ (T w - P (T w)) (JD (UR (T w)).val) -
          inner ℂ w (J0 (U w).val)‖ ≤ C / R

set_option maxHeartbeats 4000000 in
theorem highBlockBundleC_at_configuration
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {Z₁ : Configuration (nuclearFragment m ν false)}
    {Z₂ : Configuration (nuclearFragment m ν true)} {S : Finset (Fin n)}
    {hZ₁ : S.card ≤ (nuclearFragment m ν false).electrons}
    {hZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons}
    {d₁ d₂ : Spatial} {u : ι → sobolevGraphClosure S.card}
    {v : ι → sobolevGraphClosure (n - S.card)} {C A M g R₀ R ρ : ℝ}
    (hb : HighBlockBundleC (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂
      S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀)
    (σ : Fin n → Bool) (c : Bool → Spatial)
    (hS : S = electronicRegionIndices (some ∘ σ) false) (hR : R₀ ≤ R) (hρ : R / 8 ≤ ρ)
    (hY₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true =
      translate (nuclearFragment m ν true) (c true) Z₂) :
    HighBlockAtConfiguration m Y ν Z₁ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R ρ σ c c := by
  let centres : Bool → Spatial := fun a => if a then c true else c false
  have hCentre : centres = c := boolCentres_eq c
  have hAt : HighBlockAtConfiguration m Y ν Z₁ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R ρ σ c centres := by
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let E := fullProductGroundEnergy m₁ (translate m₁ (c false) Z₁) m₂ (translate m₂ (c true) Z₂) S
    have hForm := highCellDecoupled_eq_translated m Y ν Z₁ Z₂ centres hY₁ hY₂ S ρ σ E
    have h := hb σ c hS hR hρ
    dsimp only at h ⊢
    refine h.elim (fun U hU => hU.elim (fun UR hUR => ?_))
    refine ⟨U, UR, hUR.1, ?_, ?_, hUR.2.2.2.1, hUR.2.2.2.2⟩
    · intro t w
      have hEval := DFunLike.congr_fun (DFunLike.congr_fun hForm w.val) (UR t).val
      exact hEval.trans (hUR.2.1 t w)
    · intro w
      have hEval := DFunLike.congr_fun (DFunLike.congr_fun hForm w.val) w.val
      exact (hUR.2.2.1 w).trans_eq (congrArg Complex.re hEval).symm
  exact hCentre ▸ hAt

end Isomerization
