import Isomerization.AssignmentMultipoleEnergy
import Isomerization.RigidGroundLowCross

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

set_option maxHeartbeats 2600000 in
/-- The actual cutoff neutral cross form has an inverse-seventh-order error
against the four permanent multipole orders, uniformly over rigid motions. -/
theorem exists_assignmentNeutral_physical_cross_sub_multipoleForm_rigid_uniform
    {n : ℕ} {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card →
      S.card = (nuclearFragment m ν false).electrons → n - S.card = (nuclearFragment m ν true).electrons →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ S.card (u i)) →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ (n - S.card) (v i)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
        let ZA := rotateConfiguration (nuclearFragment m ν false) A Z₁
        let ZB := rotateConfiguration (nuclearFragment m ν true) B Z₂
        let uA (i : ι) := rotateClosedForm S.card A (u i)
        let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
        ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) {r : ℝ}
        (hr : 10 * sourceScale m ν ZA ZB ≤ r) (he : ‖e‖ = 1) (hc : c true - c false = r • e)
        (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) ZA)
        (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) ZB)
        (z z' : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
        let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) (8 * (r / 10))
        let V := ambientAssignmentCrossOperator m Y ν (half_pos_of_sourceScale_le m ν ZA ZB hr) c
          (clusterAssignmentAllocation σ) (pairwise_separation_of_sourceScale_le m ν ZA ZB c e hr he hc)
          (fun j => (dist_le_sourceScale m Y ν ZA ZB c hY₁ hY₂ j).trans (sourceScale_le_tenth m ν ZA ZB hr))
        let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) uA vB
        let U' := assignmentGroundProductSum σ c Finset.univ (fun i => z' i) uA vB
        ‖inner ℂ (T U) (V (T U')) - assignmentReferenceMultipoleForm m ν ZA ZB S uA vB e r z z'‖ ≤
          C * r⁻¹ ^ 7 := by
  intro S u v hn₁ hn₂ hZ₁ hZ₂ hu hv
  have hn : 0 < n := by omega
  obtain ⟨C, hC, hTail⟩ := exists_assignmentGroundProductSum_physical_cross_sub_uncutTaylor_le_rigid_uniform
    m ν Z₁ Z₂ σ hn u v hn₁ hn₂ hZ₁.le hZ₂.le hu hv
  refine ⟨C, hC, fun A B Y c e r hr he hc hY₁ hY₂ z z' hz hz' => ?_⟩
  have hCompare := hTail A B Y c e hr he hc hY₁ hY₂ z z' hz hz'
  have hBody := assignmentGround_uncutTaylor_eq_bodyFrameMultipoleMatrix_neutral m Y ν _ _
    c hY₁ hY₂ σ e he.le r _ _ hn₁ hn₂ hZ₁ hZ₂
    (fun i => isClosedFragmentGroundMinimizer_rotateClosedForm _ _ A (u i) (hu i))
    (fun i => isClosedFragmentGroundMinimizer_rotateClosedForm _ _ B (v i) (hv i)) z z' hz hz'
  dsimp only at hCompare hBody ⊢
  rw [hBody] at hCompare
  have hCut : 8 * (r / 10) = 4 * r / 5 := by ring
  rw [hCut]
  simpa only [assignmentReferenceMultipoleForm, div_eq_mul_inv, inv_pow] using hCompare

end Isomerization
