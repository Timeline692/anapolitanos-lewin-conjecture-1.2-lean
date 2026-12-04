/-
Milestone 1-B: assemble the high-space inverse, the mass coercivity and the
sixth-order Schur diagonal error into one package.

The module is part of the default build; it enters through `Isomerization.lean`.

Contents
* `translatedDipoleDiagonalBound_mono`         -- the diagonal bound is antitone in `R₀`
* `exists_translatedDipoleDiagonalBound_large` -- choose `R₀` also dominating `6 * B`
* `HighBlockBundle`                            -- the four conclusions of the common inverse
* `highBlockBundle_of_diagonalBound`           -- mass gap on the very same complement
* `exists_highBlockBundle_of_calibration`      -- the calibration produces the bundle
-/
import Isomerization.FullDecoupledDipoleUniform
import Isomerization.FullDecoupledScaledInverse
import Isomerization.OccupationDipoleSchurBridge

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-! ### The radius threshold of the diagonal bound -/

set_option maxHeartbeats 400000 in
/-- `TranslatedDipoleDiagonalBound` is antitone in the radius threshold `R₀`:
raising the threshold only weakens the hypothesis `R₀ ≤ R`. -/
theorem translatedDipoleDiagonalBound_mono
    {ι : Type*} [Fintype ι] {m₁ : Molecule} {Z₁ : Configuration m₁}
    {m₂ : Molecule} {Z₂ : Configuration m₂} {S : Finset (Fin n)}
    {hZ₁ : S.card ≤ m₁.electrons} {hZ₂ : n - S.card ≤ m₂.electrons}
    {d₁ d₂ : Spatial} {u : ι → sobolevGraphClosure S.card} {v : ι → sobolevGraphClosure (n - S.card)}
    {C A M g R₀ R₁ : ℝ}
    (h : TranslatedDipoleDiagonalBound m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀)
    (hR₀ : R₀ ≤ R₁) :
    TranslatedDipoleDiagonalBound m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₁ := by
  intro c₁ c₂ σ hσ R ρ hR hρ
  exact h c₁ c₂ σ hσ (R := R) (ρ := ρ) (le_trans hR₀ hR) hρ

set_option maxHeartbeats 1200000 in
/-- The diagonal bound of `translatedDipoleDiagonal_of_calibration` holds at a
radius threshold which additionally dominates the cutoff requirement `6 * B`.
The interior choice of that theorem is `R₀ = 1 + 6 * B`; here it is exposed by
taking the maximum with `1 + 6 * B`. -/
theorem exists_translatedDipoleDiagonalBound_large
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    {A M g B D L : ℝ} (cal : TranslatedDipoleCalibration m₁ Z₁ m₂ Z₂ S d₁ d₂ u v A M g B D L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ 6 * B ≤ R₀ ∧
      TranslatedDipoleDiagonalBound m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀ := by
  obtain ⟨C, hC, R₀, hR₀, hBd⟩ :=
    translatedDipoleDiagonal_of_calibration m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v cal
  refine ⟨C, hC, max R₀ (1 + 6 * B), ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hR₀ (le_max_left _ _)
  · have h₁ : 6 * B ≤ 1 + 6 * B := by linarith only
    exact h₁.trans (le_max_right _ _)
  · exact translatedDipoleDiagonalBound_mono hBd (le_max_left _ _)

/-! ### The bundle of conclusions -/

set_option maxHeartbeats 750000 in
/-- The four conclusions required from a single high-space inverse `UR` on one
assignment cell: the Schur solve, the mass gap on the very same cutoff
complement, the graph bound on the inverse, and the inverse-radius diagonal
comparison on bounded sources.  The low-space inverse `U` is carried along
because the diagonal comparison refers to it. -/
def HighBlockBundle
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (C A M g R₀ : ℝ) : Prop :=
∀ (c₁ c₂ : Spatial) (σ : Fin n → Bool),
      S = electronicRegionIndices (some ∘ σ) false → ∀ {R ρ : ℝ}, R₀ ≤ R → R / 8 ≤ ρ →
      let H := FermionAmbientL2 n
      let Y₁ := translate m₁ c₁ Z₁
      let Y₂ := translate m₂ c₂ Z₂
      let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
      let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
      let c : Positions n := fun i => if i ∈ S then c₁ else c₂
      let Ω := clusterAssignmentCell ρ (fun a : Bool => if a then c₂ else c₁) σ
      let T := ambientScaledProductBallCutoff c R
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
            groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
            ‖w‖ ≤ M ∧ ‖w - T w‖ ≤ A / R ∧
            ‖inner ℂ (T w - P (T w)) (JD (UR (T w)).val) -
              inner ℂ w (J0 (U w).val)‖ ≤ C / R

set_option maxHeartbeats 600000 in
/-- `HighBlockBundle` is antitone in the radius threshold, like the diagonal
bound it extends. -/
theorem highBlockBundle_mono
    {ι : Type*} [Fintype ι] {m₁ : Molecule} {Z₁ : Configuration m₁}
    {m₂ : Molecule} {Z₂ : Configuration m₂} {S : Finset (Fin n)}
    {hZ₁ : S.card ≤ m₁.electrons} {hZ₂ : n - S.card ≤ m₂.electrons}
    {d₁ d₂ : Spatial} {u : ι → sobolevGraphClosure S.card} {v : ι → sobolevGraphClosure (n - S.card)}
    {C A M g R₀ R₁ : ℝ}
    (h : HighBlockBundle m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀) (hR : R₀ ≤ R₁) :
    HighBlockBundle m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₁ := by
  intro c₁ c₂ σ hσ R ρ hR' hρ
  exact h c₁ c₂ σ hσ (R := R) (ρ := ρ) (le_trans hR hR') hρ

set_option maxHeartbeats 2000000 in
/-- The mass coercivity of `fullDecoupledScaledCutoff_mass_graph_gaps` holds on
the very cutoff complement of `TranslatedDipoleDiagonalBound`, so it can be
attached to the same high-space inverse. -/
theorem highBlockBundle_of_diagonalBound
    {ι : Type*} [Fintype ι] {m₁ : Molecule} {Z₁ : Configuration m₁}
    {m₂ : Molecule} {Z₂ : Configuration m₂} {S : Finset (Fin n)}
    {hZ₁ : S.card ≤ m₁.electrons} {hZ₂ : n - S.card ≤ m₂.electrons}
    {d₁ d₂ : Spatial} {u : ι → sobolevGraphClosure S.card} {v : ι → sobolevGraphClosure (n - S.card)}
    {C A M g B D L R₀ : ℝ}
    (cal : TranslatedDipoleCalibration m₁ Z₁ m₂ Z₂ S d₁ d₂ u v A M g B D L)
    (hBd : TranslatedDipoleDiagonalBound m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀)
    (hR₀ : 0 < R₀) (hB6 : 6 * B ≤ R₀) :
    HighBlockBundle m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀ := by
  intro c₁ c₂ σ hσ R ρ hR hρ
  have hRPos : 0 < R := lt_of_lt_of_le hR₀ hR
  have hRB : 6 * B ≤ R := hB6.trans hR
  have hMassGap :=
    (fullDecoupledScaledCutoff_mass_graph_gaps m₁ (translate m₁ c₁ Z₁)
      m₂ (translate m₂ c₂ Z₂) S
      (fragmentBindingCondition_of_le_charge m₁ (translate m₁ c₁ Z₁) hZ₁)
      (fragmentBindingCondition_of_le_charge m₂ (translate m₂ c₂ Z₂) hZ₂)
      cal.gap_pos (cal.gap c₁ c₂ (fragmentBindingCondition_of_le_charge m₁ (translate m₁ c₁ Z₁) hZ₁)
        (fragmentBindingCondition_of_le_charge m₂ (translate m₂ c₂ Z₂) hZ₂))
      c₁ c₂ (clusterAssignmentCell ρ (fun a : Bool => if a then c₂ else c₁) σ) hRPos cal.B_nonneg hRB
      (cal.ground c₁ c₂ hRPos (fragmentBindingCondition_of_le_charge m₁ (translate m₁ c₁ Z₁) hZ₁)
        (fragmentBindingCondition_of_le_charge m₂ (translate m₂ c₂ Z₂) hZ₂))).1
  exact Exists.elim (hBd c₁ c₂ σ hσ hR hρ) fun U hU' =>
    Exists.elim hU' fun UR hUR' =>
      ⟨U, UR, hUR'.1, hUR'.2.1, hMassGap, hUR'.2.2.1, hUR'.2.2.2⟩

set_option maxHeartbeats 1400000 in
/-- A translated dipole calibration produces, uniformly in the two centers,
the Boolean assignment and the radius, a single high-space inverse together
with the mass gap and the inverse-radius diagonal comparison. -/
theorem exists_highBlockBundle_of_calibration
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    {A M g B D L : ℝ} (cal : TranslatedDipoleCalibration m₁ Z₁ m₂ Z₂ S d₁ d₂ u v A M g B D L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ R₀ : ℝ, 0 < R₀ ∧ 6 * B ≤ R₀ ∧
      HighBlockBundle m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀ := by
  obtain ⟨C, hC, R₀, hR₀, hB6, hBd⟩ :=
    exists_translatedDipoleDiagonalBound_large m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v cal
  exact ⟨C, hC, R₀, hR₀, hB6, highBlockBundle_of_diagonalBound cal hBd hR₀ hB6⟩

/-! ### The high-space data of one assignment cell -/

/-- The high-pass domain of one assignment cell, on the Dirichlet graph. -/
abbrev HighCellDomain {n : ℕ} (S : Finset (Fin n)) (ρ : ℝ) (c : Bool → Spatial) (σ : Fin n → Bool)
    (P : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n) :
    Submodule ℂ (fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ)) :=
  localizedHighDomain (fullProductDirichletEmbedding S (clusterAssignmentCell ρ c σ)) P

/-- The physical embedding of the Dirichlet graph of one assignment cell. -/
abbrev HighCellEmbedding {n : ℕ} (S : Finset (Fin n)) (ρ : ℝ) (c : Bool → Spatial)
    (σ : Fin n → Bool) :
    fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ) →L[ℂ] FermionAmbientL2 n :=
  fullProductDirichletEmbedding S (clusterAssignmentCell ρ c σ)

/-- The Schur coupling of one assignment cell. -/
abbrev HighCellCoupling {n : ℕ} (S : Finset (Fin n)) (ρ : ℝ) (c : Bool → Spatial)
    (σ : Fin n → Bool) (P : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n) :
    HighCellDomain S ρ c σ P →L[ℂ] FermionAmbientL2 n :=
  (HighCellEmbedding S ρ c σ).comp (HighCellDomain S ρ c σ P).subtypeL

/-- The decoupled form of one assignment cell, on the nuclear fragments of
`(m, Y, ν)`. -/
abbrev HighCellDecoupled {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (S : Finset (Fin n)) (ρ : ℝ) (c : Bool → Spatial) (σ : Fin n → Bool) (E : ℝ) :
    fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ) →L⋆[ℂ]
      fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ) →L[ℂ] ℂ :=
  fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
    (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
    (nuclearFragmentConfiguration m Y ν true) S (clusterAssignmentCell ρ c σ) E

/-- The actual interacting form of one assignment cell. -/
abbrev HighCellInteracting {n : ℕ} (m : Molecule) (Y : Configuration m) {ρ : ℝ} (hρ : 0 < ρ)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hFour : Pairwise fun a b => 4 * ρ ≤ dist (c a) (c b))
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false) (E : ℝ) :
    fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ) →L⋆[ℂ]
      fullProductDirichletFormDomain S (clusterAssignmentCell ρ c σ) →L[ℂ] ℂ :=
  occupationAssignmentInteractingAtEnergyPair m Y hρ c q hFour σ hσ S hS E

set_option maxHeartbeats 3000000 in
/-- `exists_occupationAssignmentHighSchur_dipole_error` instantiated at half the
calibration gap.  The bundle's mass gap `(g / 2) * ‖J v‖ ^ 2` is exactly the
Schur mass hypothesis at `g / 2`, the graph bound is the bundle's `(g / 2)⁻¹`,
and the diagonal comparison is the bundle's inverse-radius estimate.  The
constant is displayed explicitly and does not depend on the cell centres, on
the Boolean assignment or on `r`. -/
theorem exists_highBlockSchur_dipole_error
    {n : ℕ} {α : Type*} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * ρ ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ ρ)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (P T : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n)
    (hP : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (b x w : α → FermionAmbientL2 n) (z : α → ℂ) (E shift : ℝ)
    {g r R τ I As Bs Cs N : ℝ}
    (hg : 0 < g) (hr : 1 ≤ r) (hτ : 0 < τ) (hscale : τ * r ≤ R)
    (hSmall : clusterCrossNormBound m n d + |shift| ≤ g / 4)
    (hRate : clusterCrossNormBound m n d + |shift| ≤ I * r⁻¹) (hCs : 0 ≤ Cs)
    (U₀ : FermionAmbientL2 n →L[ℂ] HighCellDomain S ρ c σ P)
    (hGap : ∀ v : HighCellDomain S ρ c σ P,
      (g / 2) * ‖HighCellEmbedding S ρ c σ v.val‖ ^ 2 ≤
        (HighCellDecoupled m Y ν S ρ c σ E v.val v.val).re)
    (hSolve : ∀ t (v : HighCellDomain S ρ c σ P),
      HighCellDecoupled m Y ν S ρ c σ E v.val (U₀ t).val =
        inner ℂ (HighCellEmbedding S ρ c σ v.val) t)
    (hM : ‖(HighCellCoupling S ρ c σ P).comp U₀‖ ≤ (g / 2)⁻¹)
    (hN : ∀ a, ‖T (w a)‖ ≤ N)
    (hb : ∀ a, ‖b a‖ ≤ As * r⁻¹ ^ 4)
    (hx : ∀ a, ‖x a - ((r⁻¹ ^ 3 : ℝ) : ℂ) • T (w a)‖ ≤ Bs * r⁻¹ ^ 4)
    (hPair : ∀ a, ‖inner ℂ (T (w a) - P (T (w a)))
      (HighCellEmbedding S ρ c σ (U₀ (T (w a))).val) - z a‖ ≤ Cs / R) :
    ∃ U : FermionAmbientL2 n →L[ℂ] HighCellDomain S ρ c σ P,
      (∀ f (v : HighCellDomain S ρ c σ P),
        HighCellInteracting m Y hρ c q hFour σ hσ S hS (E + shift) v.val (U f).val =
          inner ℂ (HighCellCoupling S ρ c σ P v) f) ∧
      ∀ a, ‖inner ℂ (b a + x a) ((HighCellCoupling S ρ c σ P).comp U (b a + x a)) -
          (r⁻¹ ^ 6 : ℝ) • z a‖ ≤
        ((As + Bs + N) * (I / (((g / 2) / 2) * (g / 2))) * (As + Bs + N) +
          (As + Bs) * (g / 2)⁻¹ * (As + Bs + N) + N * (g / 2)⁻¹ * (As + Bs) + Cs / τ) *
            r⁻¹ ^ 7 := by
  have hSmall' : clusterCrossNormBound m n d + |shift| ≤ (g / 2) / 2 := by
    linarith only [hSmall]
  exact exists_occupationAssignmentHighSchur_dipole_error m Y ν hρ hd c q hsep hFour hY σ hσ S hS P T hP
    b x w z E shift (g := g / 2) (M := (g / 2)⁻¹) (half_pos hg) hr hτ hscale hSmall' hRate hCs
    U₀ hGap hSolve hM hN hb hx hPair


end Isomerization