import Isomerization.ThreeFragmentReferencePlacement
import Isomerization.FixedShapeSubsetProjections

open Set

noncomputable section
namespace Isomerization

/-- A directed reference pair determines one fixed nuclear projection
before the distance of the third fragment is chosen. -/
theorem exists_labelled_fixedShape_three_reference_layout_fixed_projection
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k) :
    ∃ B : ℝ, 0 < B ∧ ∀ d ≥ B, ∀ e : {e : Spatial // ‖e‖ = 1},
      ∃ P : Configuration (nuclearSubset m ν {i, j}),
        ∀ D ≥ B, ∃ (Y : Configuration m) (c : ι → Spatial),
          (Y, c) ∈ fixedShapeCentreLayouts m ν Q ∧ c i = 0 ∧ c j - c i = d • e.val ∧
          ‖c k‖ = D ∧ dist (c i) (c k) = D ∧ dist (c j) (c k) = d + D ∧
          nuclearSubsetConfiguration m Y ν {i, j} = P := by
  obtain ⟨B, hB, hLayout⟩ := exists_labelled_fixedShape_three_reference_layout m ν Q hij hik hjk hCover
  refine ⟨B, hB, fun d hd e => ?_⟩
  obtain ⟨Y₀, c₀, hY₀, hi₀, hJ₀, _, _⟩ := hLayout d B hd le_rfl e
  refine ⟨nuclearSubsetConfiguration m Y₀ ν {i, j}, fun D hD => ?_⟩
  obtain ⟨Y, c, hY, hi, hJ, hIK, hJK⟩ := hLayout d D hd hD e
  have hNorm : ‖c k‖ = D := by rwa [hi, dist_zero_left] at hIK
  have hPair : nuclearSubsetConfiguration m Y ν {i, j} = nuclearSubsetConfiguration m Y₀ ν {i, j} := by
    apply nuclearSubsetConfiguration_eq_of_fixedShape_centres m ν {i, j} Q hY hY₀
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hi.trans hi₀.symm
    · rw [Finset.mem_singleton.mp ha]
      simpa only [hi, hi₀, sub_zero] using hJ.trans hJ₀.symm
  exact ⟨Y, c, hY, hi, hJ, hNorm, hIK, hJK, hPair⟩

end Isomerization
