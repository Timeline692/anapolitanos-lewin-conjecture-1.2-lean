import Isomerization.HighBlockSchur
import Isomerization.AssignmentDipoleSourceBridge

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-! ### One centre convention for the high block and the source package

`TranslatedDipoleDiagonalBound` and therefore `HighBlockBundle` quantify over the
two centres `c₁ c₂` as separate points. The assignment source package reads the
same geometry off a single `c : Bool → Spatial`.

The two are the same data (`c₁ = c false`, `c₂ = c true`), so the `c`-form below
is defined with exactly the library's internal centres and parameterised by `c`:
`HighBlockBundleC` is then obtained from `HighBlockBundle` by **instantiation
only**, with no equality to transport. The only place the two readings actually
meet is the cutoff centre, and that is a separate, small lemma
(`cutoffCentre_eq`) applied to the cutoff vector alone — never to the bundle. -/

/-- The cutoff centre of an `S`-split assignment, read off `c : Bool → Spatial`,
is the assignment centre `fun i => c (σ i)`. This is
`AssignmentDipoleSourceBridge.assignmentSplitCenters_eq` in the form used below. -/
theorem cutoffCentre_eq (σ : Fin n → Bool) (c : Bool → Spatial) :
    (fun i : Fin n =>
        if i ∈ electronicRegionIndices (some ∘ σ) false then c false else c true) =
      (fun i => c (σ i)) :=
  assignmentSplitCenters_eq σ c

/-- The `c`-parameterised form of `HighBlockBundle`: the same four conclusions,
with the two centres read off a single `c : Bool → Spatial`. The internal centres
are the library's, so this is the same proposition reorganised, not a transport. -/
def HighBlockBundleC {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (C A M g R₀ : ℝ) : Prop :=
  ∀ (σ : Fin n → Bool) (c : Bool → Spatial),
    S = electronicRegionIndices (some ∘ σ) false →
    ∀ {R ρ : ℝ}, R₀ ≤ R → R / 8 ≤ ρ →
      let H := FermionAmbientL2 n
      let Y₁ := translate m₁ (c false) Z₁
      let Y₂ := translate m₂ (c true) Z₂
      let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
      let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
      let centroid : Bool → Spatial := c
      let Ω := clusterAssignmentCell ρ (fun a : Bool => if a then centroid true else centroid false) σ
      let cpos : Positions n := fun i => if i ∈ S then centroid false else centroid true
      let T := ambientScaledProductBallCutoff cpos R
      let K0 := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      letI : FiniteDimensional ℂ K0 := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      let P := cutoffRangeProjection K0 T
      let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      let J0 := fullProductAmbientEmbedding S
      let JD := fullProductDirichletEmbedding S Ω
      let Q0 := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      let Q := localizedHighDomain JD P
      let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
      ∃ U : H →L[ℂ] Q0, ∃ UR : H →L[ℂ] Q,
        (∀ t (w : fullProductFormDomain S), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (U t).val =
          inner ℂ (fullProductAmbientEmbedding S w) (t - P0 t)) ∧
        (∀ t (w : Q), BD w.val (UR t).val = inner ℂ (JD w.val) t) ∧
        (∀ v : Q, (g / 2) * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re) ∧
        ‖(JD.comp Q.subtypeL).comp UR‖ ≤ (g / 2)⁻¹ ∧
        ∀ e : Spatial, ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
          ∃ w : H, (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
            groundDipoleSourceSpinor S cpos e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
            ‖w‖ ≤ M ∧ ‖w - T w‖ ≤ A / R ∧
            ‖inner ℂ (T w - P (T w)) (JD (UR (T w)).val) -
              inner ℂ w (J0 (U w).val)‖ ≤ C / R

/-- **The thin wrapper.** A bundle in the library's two-centre convention is a
bundle in the single-centre convention: instantiate `c₁ := c false`,
`c₂ := c true`. No equality is transported. -/
theorem highBlockBundleC_of_bundle
    {ι : Type*} [Fintype ι] {m₁ : Molecule} {Z₁ : Configuration m₁}
    {m₂ : Molecule} {Z₂ : Configuration m₂} {S : Finset (Fin n)}
    {hZ₁ : S.card ≤ m₁.electrons} {hZ₂ : n - S.card ≤ m₂.electrons}
    {d₁ d₂ : Spatial} {u : ι → sobolevGraphClosure S.card} {v : ι → sobolevGraphClosure (n - S.card)}
    {C A M g R₀ : ℝ}
    (hb : HighBlockBundle m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀) :
    HighBlockBundleC m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀ := by
  intro σ c hσ R ρ hR hρ
  exact hb (c false) (c true) σ hσ hR hρ

end Isomerization
