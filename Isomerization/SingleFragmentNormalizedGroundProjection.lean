import Isomerization.CoulombGroundSpanNuclearReindex
import Isomerization.ClosePairNormalizedGroundProjection

open scoped InnerProductSpace

set_option warningAsError true
noncomputable section
namespace Isomerization

open private exists_unit_mem_submodule_close_of_lt_one from Isomerization.ClosePairNormalizedGroundProjection in
set_option maxHeartbeats 3000000 in
/-- The isolated gap controls the change from a normalized physical spectator
to a normalized state in its exact translated ground span. The gap is
uniform over all translations. -/
theorem exists_singleFragment_normalized_ambientGround_near {n : ℕ}
    (m : Molecule) (Z : Configuration m) (hB : FragmentBindingCondition m Z n) :
    ∃ g > 0, ∀ (d : Spatial) (u : sobolevGraphClosure n) (ε : ℝ),
      closedMass u = 1 → closedFragmentEnergyForm m (translate m d Z) n u ≤ fragmentGroundEnergy m Z n + ε →
      ε / g < 1 →
      let Y := translate m d Z
      let hb := fragmentBinding_translate m Z d hB
      ∃ v ∈ Submodule.span ℂ (Set.range (fun i => (coulombGroundBasisVectorOfBinding m Y hb i).val)),
        ‖v‖ = 1 ∧ ‖v - (formEmbedding n u).val‖ ≤ 2 * Real.sqrt (ε / g) := by
  obtain ⟨g, hg, hGap⟩ := exists_coulombGroundProjectionGapOfBinding_translation_uniform m Z hB
  refine ⟨g, hg, ?_⟩
  intro d u ε hMass hEnergy hSmall Y hb
  let G := coulombHamiltonianGroundEigenspace m Y n
  let f := formEmbedding n u
  let p := coulombGroundProjectionOfBinding m Y hb f
  have hMem : p ∈ G := coulombGroundProjectionOfBinding_mem m Y hb f
  have hOrtho : inner ℂ p (f - p) = 0 :=
    (G.mem_orthogonal (f - p)).mp (sub_coulombGroundProjectionOfBinding_mem_orthogonal m Y hb f) p hMem
  have hSq : ‖f‖ ^ 2 = ‖p‖ ^ 2 + ‖f - p‖ ^ 2 := calc
    ‖f‖ ^ 2 = ‖p + (f - p)‖ ^ 2 := by congr 2; abel
    _ = _ := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) p (f - p) hOrtho
  have hG := hGap d u
  change g * (‖f‖ ^ 2 - ‖p‖ ^ 2) ≤ closedFragmentEnergyForm m (translate m d Z) n u -
    fragmentGroundEnergy m (translate m d Z) n * closedMass u at hG
  rw [fragmentGroundEnergy_translate, hMass, mul_one, hSq] at hG
  have hDefect : ‖f - p‖ ^ 2 ≤ ε / g := by
    apply (le_div_iff₀ hg).mpr
    nlinarith only [hG, hEnergy]
  have hF : ‖f‖ = 1 := by
    rw [closedMass_eq_norm_sq_formEmbedding] at hMass
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hMass.trans (one_pow 2).symm)
  have hDiff : ‖p.val - f.val‖ = ‖f - p‖ := norm_sub_rev _ _
  have hNear : ‖p.val - f.val‖ ≤ Real.sqrt (ε / g) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [hDiff, Real.sq_sqrt ((sq_nonneg _).trans hDefect)]
  have hClose : ‖p.val - f.val‖ < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hDiff, one_pow]
    exact hDefect.trans_lt hSmall
  let P := Submodule.span ℂ (Set.range (fun i => (coulombGroundBasisVectorOfBinding m Y hb i).val))
  have hp : p.val ∈ P := by
    dsimp only [P]
    rw [span_ambientCoulombGroundBasisVectorOfBinding]
    exact ⟨p, hMem, rfl⟩
  obtain ⟨v, hv, hNorm, hClose⟩ := exists_unit_mem_submodule_close_of_lt_one P
    (show ‖f.val‖ = 1 from hF) hp hClose
  exact ⟨v, hv, hNorm, hClose.trans (mul_le_mul_of_nonneg_left hNear zero_le_two)⟩

end Isomerization
