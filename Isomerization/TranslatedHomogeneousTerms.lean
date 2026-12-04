import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Translating the diagonal polynomial of a continuous tensor gives an
exact finite expansion into smooth terms of each homogeneous degree. -/
theorem translated_tensor_has_homogeneous_expansion
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) (z : E) :
    ∃ H : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ 2 (H j)) ∧
      (∀ j (x : E) (t : ℝ), H j (t • x) = t ^ j * H j x) ∧
      (∀ x, A (fun _ => z + x) = ∑ j ∈ Finset.range (n + 1), H j x) := by
  let H (j : ℕ) (x : E) : ℝ :=
    ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      A (s.piecewise (fun _ => x) (fun _ => z))
  refine ⟨H, ?_, ?_, ?_⟩
  · intro j
    apply ContDiff.sum
    intro s _
    apply A.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    by_cases hi : i ∈ s
    · simpa only [Finset.piecewise_eq_of_mem _ _ _ hi] using (contDiff_id : ContDiff ℝ 2 (@id E))
    · simpa only [Finset.piecewise_eq_of_notMem _ _ _ hi] using
        (contDiff_const : ContDiff ℝ 2 (fun _ : E => z))
  · intro j x t
    change (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
      A (s.piecewise (fun _ => t • x) (fun _ => z))) = t ^ j * H j x
    unfold H
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have hMix := A.toMultilinearMap.map_piecewise_smul (fun _ => t)
      (s.piecewise (fun _ => x) (fun _ => z)) s
    have hPiece : s.piecewise (fun _ => t • x) (fun _ => z) =
        s.piecewise (fun i => t • s.piecewise (fun _ => x) (fun _ => z) i)
          (s.piecewise (fun _ => x) (fun _ => z)) := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [hPiece]
    change A _ = _
    rw [show A _ = (∏ _ ∈ s, t) • A (s.piecewise (fun _ => x) (fun _ => z)) from hMix,
      Finset.prod_const, (Finset.mem_powersetCard.mp hs).2, smul_eq_mul]
  · intro x
    simp only [add_comm z x]
    change A ((fun _ => x) + (fun _ => z)) = _
    rw [show A ((fun _ => x) + (fun _ => z)) = ∑ s : Finset (Fin n),
      A (s.piecewise (fun _ => x) (fun _ => z)) from A.toMultilinearMap.map_add_univ _ _]
    rw [← Finset.powerset_univ, Finset.powerset_card_disjiUnion, Finset.sum_disjiUnion,
      Finset.card_univ, Fintype.card_fin]

end Isomerization
