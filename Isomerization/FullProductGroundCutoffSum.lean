import Isomerization.FullProductCutoffLowEnergy

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 1800000 in
/-- The decoupled threshold estimate holds on the entire finite product
ground space with square-summable coefficients in the unit ball. -/
theorem exists_norm_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_sum_le
    {ι : Type*} [Fintype ι]
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons)
    (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R)
      (v : ι → sobolevGraphClosure S.card) (w : ι → sobolevGraphClosure (n - S.card))
      (u : ι → fullProductFormDomain S) (z z' : PiLp 2 (fun _ : ι => ℂ)),
      ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
      (∀ i, IsClosedFragmentGroundMinimizer m₁ (translate m₁ c₁ Z₁) S.card (v i)) →
      (∀ i, IsClosedFragmentGroundMinimizer m₂ (translate m₂ c₂ Z₂) (n - S.card) (w i)) →
      (∀ i, fullProductAmbientEmbedding S (u i) = spinorAmbientProduct S (formEmbedding S.card (v i)).val
        (formEmbedding (n - S.card) (w i)).val) →
      let E := fragmentGroundEnergy m₁ (translate m₁ c₁ Z₁) S.card +
        fragmentGroundEnergy m₂ (translate m₂ c₂ Z₂) (n - S.card)
      let F := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
      ‖fullDecoupledAtEnergyPair m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S E
        (F (∑ i, z i • u i)) (F (∑ i, z' i • u i))‖ ≤
        ((Fintype.card ι : ℝ) ^ 2 * M) / R ^ 2 * Real.exp (-a * R) := by
  obtain ⟨a, M, ha, hM, hEntries⟩ :=
    exists_norm_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_matrix_le m₁ Z₁ m₂ Z₂ S
      hn₁ hZ₁ hn₂ hZ₂
  refine ⟨a, M, ha, hM, ?_⟩
  intro c₁ c₂ R hR v w u z z' hz hz' hv hw hu
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let E := fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)
  let F := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let b := M / R ^ 2 * Real.exp (-a * R)
  have hEntry (i j : ι) : ‖B (F (u i)) (F (u j))‖ ≤ b :=
    hEntries c₁ c₂ hR (v i) (v j) (w i) (w j) (u i) (u j) (hv i) (hv j) (hw i) (hw j) (hu i) (hu j)
  have hExpand :
      B (F (∑ i, z i • u i)) (F (∑ i, z' i • u i)) =
        ∑ i, ∑ j, (starRingEnd ℂ (z i) * z' j) * B (F (u i)) (F (u j)) := by
    simp only [map_sum, map_smul, map_smulₛₗ, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change ‖B (F (∑ i, z i • u i)) (F (∑ i, z' i • u i))‖ ≤ _
  rw [hExpand]
  calc
    _ ≤ ∑ i : ι, ∑ _j : ι, b := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hzi := (PiLp.norm_apply_le z i).trans hz
      have hzj := (PiLp.norm_apply_le z' j).trans hz'
      have hc : ‖starRingEnd ℂ (z i) * z' j‖ ≤ 1 := by
        rw [norm_mul, starRingEnd_apply, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) hzi).trans hzj
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by simpa using hEntry i j)
    _ = ((Fintype.card ι : ℝ) ^ 2 * M) / R ^ 2 * Real.exp (-a * R) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, b]
      ring

end Isomerization
