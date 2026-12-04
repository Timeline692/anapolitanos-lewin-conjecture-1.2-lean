import Isomerization.DipoleTranslationCalibration

open MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

private theorem translationCalibration_source_at_radius
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    {A M g B D L : ℝ} (cal : TranslatedDipoleCalibration m₁ Z₁ m₂ Z₂ S d₁ d₂ u v A M g B D L)
    (c : Positions n) {R : ℝ} (hR : 0 < R) :
    ∀ e : Spatial, ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
      ∃ w : FermionAmbientL2 n, (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
        groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
        ‖w‖ ≤ M ∧ ‖w - ambientScaledProductBallCutoff c R w‖ ≤ A / R := by
  intro e he z hz
  exact (cal.source c e he z hz).imp fun _ h => ⟨h.1, h.2.1, h.2.2 hR⟩


set_option maxHeartbeats 750000 in
/-- The joint diagonal estimate for translated Dirichlet cells. -/
def TranslatedDipoleDiagonalBound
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
        ‖(JD.comp Q.subtypeL).comp UR‖ ≤ (g / 2)⁻¹ ∧
        ∀ e : Spatial, ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
          ∃ w : H, (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
            groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
            ‖w‖ ≤ M ∧ ‖w - T w‖ ≤ A / R ∧
            ‖inner ℂ (T w - P (T w)) (JD (UR (T w)).val) -
              inner ℂ w (J0 (U w).val)‖ ≤ C / R

set_option maxHeartbeats 1000000 in
theorem translatedDipoleDiagonal_of_calibration
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    {A M g B D L : ℝ} (cal : TranslatedDipoleCalibration m₁ Z₁ m₂ Z₂ S d₁ d₂ u v A M g B D L) :
    ∃ C ≥ (0 : ℝ), ∃ R₀ > (0 : ℝ), TranslatedDipoleDiagonalBound m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀ := by
  let E0 := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  have hA := cal.A_nonneg
  have hM := cal.M_nonneg
  have hg := cal.gap_pos
  have hGap := cal.gap
  have hB := cal.B_nonneg
  have hGround := cal.ground
  have hD := cal.D_nonneg
  have hL := cal.L_nonneg
  have hJet := cal.jet

  let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
  let bw (E : ℝ) := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
  let Cw (E : ℝ) := C * ((fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹ + 2 * bw E * g⁻¹)
  let K (E : ℝ) := ((Cw E / (g / 2)) * M + (3 * (A + B * M) + (3 * B) * M) * g⁻¹) * M
  let R₀ := 1 + 6 * B
  have hg0 : 0 < fullDecoupledComplementCoercivity m₁ m₂ n E0 g :=
    fullDecoupledComplementCoercivity_pos m₁ m₂ n E0 hg
  have hK : 0 ≤ K E0 := by dsimp only [K, Cw, C, bw]; positivity
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨K E0, hK, R₀, hR₀, ?_⟩
  intro c₁ c₂ σ hσ R ρ hR hρ
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
  let c : Positions n := fun i => if i ∈ S then c₁ else c₂
  let centers : Bool → Spatial := fun a => if a then c₂ else c₁
  let Ω := clusterAssignmentCell ρ centers σ
  have hRPos : 0 < R := hR₀.trans_le hR
  have hR₁ : 1 ≤ R := (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hB)).trans hR
  have hRB : 6 * B ≤ R := (le_add_of_nonneg_left zero_le_one).trans hR
  have hsupp (x : Positions n) (hx : scaledProductBallCutoff c R x ≠ 0) : x ∈ Ω :=
    scaledProductBallCutoff_nonzero_mem_assignment centers σ S hσ hRPos hρ x hx
  have hJets := @hJet c R hR₁
  have hslope := hJets.1
  have hcurve := hJets.2
  have hSourceUnit := @translationCalibration_source_at_radius n ι _ m₁ Z₁ m₂ Z₂ S d₁ d₂ u v
    A M g B D L cal c R hRPos
  have hData := @exists_fullDecoupledGroundDipoleDiagonal_fixed n m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g hg
    (hGap c₁ c₂ hb₁ hb₂) c₁ c₂ Ω R B D L hRPos hB hRB hD hL ι _ d₁ d₂ u v A M
    hsupp hslope hcurve (hGround c₁ c₂ hRPos hb₁ hb₂) hSourceUnit
  dsimp only
  obtain ⟨U, UR, hU, hUR, hNorm, hPair⟩ := hData
  refine ⟨U, UR, ?_, ?_, ?_, ?_⟩
  · exact hU
  · exact hUR
  · exact hNorm
  intro e he z hz
  have hwData := hPair e he z hz
  let w := Classical.choose hwData
  have hw := Classical.choose_spec hwData
  refine ⟨w, hw.1, hw.2.1, hw.2.2.1, ?_⟩
  have hConst : fullDecoupledDipoleDiagonalErrorConst m₁ m₂ n
      (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) g A M B D L / R = K E0 / R :=
    congrArg (fun t : ℝ => t / R)
      (fullDecoupledDipoleDiagonalErrorConst_translate m₁ Z₁ m₂ Z₂ S c₁ c₂ g A M B D L)
  exact hw.2.2.2.trans_eq hConst

set_option maxHeartbeats 850000 in
theorem exists_fullDecoupledGroundDipoleDiagonal_translate_uniform
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (v i)) :
    ∃ C ≥ (0 : ℝ), ∃ A M g : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ 0 < g ∧ ∃ R₀ > (0 : ℝ), TranslatedDipoleDiagonalBound m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v C A M g R₀ := by
  obtain ⟨A, M, g, B, D, L, cal⟩ := @exists_translatedDipoleCalibration n ι _ m₁ Z₁ m₂ Z₂ S
    hn₁ hn₂ hZ₁ hZ₂ d₁ d₂ u v hu hv
  have h := @translatedDipoleDiagonal_of_calibration n ι _ m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v A M g B D L cal
  exact h.imp fun _ hC => ⟨hC.1, A, M, g, cal.A_nonneg, cal.M_nonneg, cal.gap_pos, hC.2⟩

end Isomerization

