import Isomerization.RigidDipoleSourceLocalization
import Isomerization.HighBlockSchur

open MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 2200000 in
private theorem translatedDipoleDiagonalBound_explicit
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    {A M g B D L : ℝ} (cal : TranslatedDipoleCalibration m₁ Z₁ m₂ Z₂ S d₁ d₂ u v A M g B D L) :
    TranslatedDipoleDiagonalBound m₁ Z₁ m₂ Z₂ S hZ₁ hZ₂ d₁ d₂ u v
      (fullDecoupledDipoleDiagonalErrorConst m₁ m₂ n (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S) g A M B D L)
      A M g (1 + 6 * B) := by
  intro c₁ c₂ σ hσ R ρ hR hρ
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
  let c := productTranslationVector S c₁ c₂
  let centers : Bool → Spatial := fun a => if a then c₂ else c₁
  let Ω := clusterAssignmentCell ρ centers σ
  have hB := cal.B_nonneg
  have hR₁ : 1 ≤ R := by linarith only [hB, hR]
  have hRPos : 0 < R := zero_lt_one.trans_le hR₁
  have hRB : 6 * B ≤ R := by linarith only [hR]
  have hsupp (x : Positions n) (hx : scaledProductBallCutoff c R x ≠ 0) : x ∈ Ω :=
    scaledProductBallCutoff_nonzero_mem_assignment centers σ S hσ hRPos hρ x hx
  have hSource (e : Spatial) (he : ‖e‖ ≤ 1) (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ = 1) :
      ∃ w : FermionAmbientL2 n, (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
        groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
        ‖w‖ ≤ M ∧ ‖w - ambientScaledProductBallCutoff c R w‖ ≤ A / R := by
    obtain ⟨w, hw, hNorm, hCut⟩ := cal.source c e he z hz
    exact ⟨w, hw, hNorm, hCut hRPos⟩
  have hJets := @cal.jet c R hR₁
  have hData := @exists_fullDecoupledGroundDipoleDiagonal_fixed n m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g cal.gap_pos
    (cal.gap c₁ c₂ hb₁ hb₂) c₁ c₂ Ω R B D L hRPos hB hRB cal.D_nonneg cal.L_nonneg ι _ d₁ d₂ u v A M
    hsupp hJets.1 hJets.2 (cal.ground c₁ c₂ hRPos hb₁ hb₂) hSource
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
  have hConst := congrArg (fun x : ℝ => x / R)
    (fullDecoupledDipoleDiagonalErrorConst_translate m₁ Z₁ m₂ Z₂ S c₁ c₂ g A M B D L)
  exact hw.2.2.2.trans_eq hConst

set_option maxHeartbeats 2200000 in
/-- A single diagonal error constant, inverse bound and radius threshold
work in the high-block comparison for every independent fragment rotation. -/
theorem exists_highBlockBundle_rigid_uniform
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (v i)) :
    ∃ C A M g R₀ : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 ≤ M ∧ 0 < g ∧ 0 < R₀ ∧
      ∀ (O₁ O₂ : Spatial ≃ₗᵢ[ℝ] Spatial),
        HighBlockBundle m₁ (rotateConfiguration m₁ O₁ Z₁) m₂ (rotateConfiguration m₂ O₂ Z₂) S hZ₁ hZ₂
          (O₁ d₁) (O₂ d₂) (fun i => rotateClosedForm S.card O₁ (u i))
          (fun i => rotateClosedForm (n - S.card) O₂ (v i)) C A M g R₀ := by
  obtain ⟨A, M, g, K, D, L, hCal⟩ := exists_rigidDipoleCalibration
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂ d₁ d₂ u v hu hv
  let I := LinearIsometryEquiv.refl ℝ Spatial
  have cal := hCal I I
  let E := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  let C := fullDecoupledDipoleDiagonalErrorConst m₁ m₂ n E g A M K D L
  let R₀ := 1 + 6 * K
  have hC : 0 ≤ C := fullDecoupledDipoleDiagonalErrorConst_nonneg m₁ m₂ n E cal.gap_pos
    cal.A_nonneg cal.M_nonneg cal.B_nonneg cal.D_nonneg cal.L_nonneg
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; linarith only [cal.B_nonneg]
  have hRB : 6 * K ≤ R₀ := by dsimp only [R₀]; linarith
  refine ⟨C, A, M, g, R₀, hC, cal.A_nonneg, cal.M_nonneg, cal.gap_pos, hR₀, fun O₁ O₂ => ?_⟩
  let Y₁ := rotateConfiguration m₁ O₁ Z₁
  let Y₂ := rotateConfiguration m₂ O₂ Z₂
  have hE : fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S = E := by
    simp only [E, Y₁, Y₂, fullProductGroundEnergy, fragmentGroundEnergy_rotate]
  have h := translatedDipoleDiagonalBound_explicit m₁ Y₁ m₂ Y₂ S hZ₁ hZ₂ (O₁ d₁) (O₂ d₂) _ _ (hCal O₁ O₂)
  rw [hE] at h
  exact highBlockBundle_of_diagonalBound (hCal O₁ O₂) h hR₀ hRB

end Isomerization
