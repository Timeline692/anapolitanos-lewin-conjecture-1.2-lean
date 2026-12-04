import Isomerization.FullProductRigidGap
import Isomerization.FullDecoupledDipoleDiagonal
import Isomerization.GroundCutoffAndSourceRates
import Isomerization.OccupationScaledCutoff

open MeasureTheory

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-- Geometric and source bounds whose constants are independent of both centers. -/
structure TranslatedDipoleCalibration {ι : Type*} [Fintype ι]
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (A M g B D L : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  M_nonneg : 0 ≤ M
  gap_pos : 0 < g
  B_nonneg : 0 ≤ B
  D_nonneg : 0 ≤ D
  L_nonneg : 0 ≤ L
  gap : ∀ (a b : Spatial)
    (h₁ : FragmentBindingCondition m₁ (translate m₁ a Z₁) S.card)
    (h₂ : FragmentBindingCondition m₂ (translate m₂ b Z₂) (n - S.card)),
    BoundDecoupledFragmentProductGap m₁ (translate m₁ a Z₁) m₂ (translate m₂ b Z₂) S h₁ h₂ g
  ground : ∀ (a b : Spatial) {R : ℝ}, 0 < R →
    ∀ (h₁ : FragmentBindingCondition m₁ (translate m₁ a Z₁) S.card)
    (h₂ : FragmentBindingCondition m₂ (translate m₂ b Z₂) (n - S.card))
    (p : fullProductAmbientGroundSpan m₁ (translate m₁ a Z₁) m₂ (translate m₂ b Z₂) S h₁ h₂),
    ‖ambientScaledProductBallCutoff (fun i => if i ∈ S then a else b) R p.val - p.val‖ ≤
      (B / R) * ‖p‖
  source : ∀ (c : Positions n) (e : Spatial), ‖e‖ ≤ 1 →
    ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
    ∃ w : FermionAmbientL2 n, (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
      groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
      ‖w‖ ≤ M ∧ ∀ {R : ℝ}, 0 < R →
        ‖w - ambientScaledProductBallCutoff c R w‖ ≤ A / R
  jet : ∀ (c : Positions n) {R : ℝ}, 1 ≤ R →
    (∀ x i j, ‖cutoffSlope (scaledProductBallCutoff c R) i j x‖ ≤ D / R) ∧
    (∀ x i j, ‖cutoffCurvature (scaledProductBallCutoff c R) i j x‖ ≤ L / R)

set_option maxHeartbeats 900000 in
theorem exists_translatedDipoleCalibration
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (v i)) :
    ∃ A M g B D L : ℝ, TranslatedDipoleCalibration m₁ Z₁ m₂ Z₂ S d₁ d₂ u v A M g B D L := by
  obtain ⟨g, hg, hGap⟩ := @exists_boundDecoupledFragmentProductGap_translate_uniform n m₁ Z₁ m₂ Z₂ S
    (fragmentBindingCondition_of_le_charge m₁ Z₁ hZ₁) (fragmentBindingCondition_of_le_charge m₂ Z₂ hZ₂)
  obtain ⟨B, hB, hGround⟩ :=
    @exists_fullProductAmbientGroundSpan_scaledCutoff_invRadius n m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  obtain ⟨A, M, hA, hM, hSource⟩ :=
    @exists_uniform_groundDipoleSource_scaledCutoff_unit_invRadius n ι _ m₁ Z₁ m₂ Z₂ S
      hn₁ hn₂ hZ₁ hZ₂ d₁ d₂ u v hu hv
  obtain ⟨D, L, hD, hL, hJet⟩ := exists_scaledProductBallCutoff_derivative_inv_radius n
  exact ⟨A, M, g, B, D, L, ⟨hA, hM, hg, hB, hD, hL, hGap, hGround, hSource, hJet⟩⟩

/-- Numerator of the inverse-radius bound for the physical dipole diagonal. -/
def fullDecoupledDipoleDiagonalErrorConst (m₁ m₂ : Molecule) (n : ℕ)
    (E g A M B D L : ℝ) : ℝ :=
  let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
  let bw := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
  let Cw := C * ((fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹ + 2 * bw * g⁻¹)
  ((Cw / (g / 2)) * M + (3 * (A + B * M) + (3 * B) * M) * g⁻¹) * M

theorem fullDecoupledDipoleDiagonalErrorConst_nonneg (m₁ m₂ : Molecule) (n : ℕ)
    (E : ℝ) {g A M B D L : ℝ} (hg : 0 < g)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    0 ≤ fullDecoupledDipoleDiagonalErrorConst m₁ m₂ n E g A M B D L := by
  have hκ := fullDecoupledComplementCoercivity_pos m₁ m₂ n E hg
  unfold fullDecoupledDipoleDiagonalErrorConst
  dsimp only
  positivity

theorem fullDecoupledDipoleDiagonalErrorConst_translate
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (a b : Spatial) (g A M B D L : ℝ) :
    fullDecoupledDipoleDiagonalErrorConst m₁ m₂ n
        (fullProductGroundEnergy m₁ (translate m₁ a Z₁) m₂ (translate m₂ b Z₂) S) g A M B D L =
      fullDecoupledDipoleDiagonalErrorConst m₁ m₂ n (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S) g A M B D L := by
  apply congrArg (fun E => fullDecoupledDipoleDiagonalErrorConst m₁ m₂ n E g A M B D L)
  simp only [fullProductGroundEnergy, fragmentGroundEnergy_translate]

end Isomerization
