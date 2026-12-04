import Isomerization.BallPartition
import Isomerization.ClusterPartition
import Isomerization.IMSEnergy

open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem ballProductLocalization_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ (c : Spatial) (ψ : Spinor n),
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      localizationKineticError (electronProductPartition (ballPartition R c)) ψ ≤
        (n : ℝ) * (C / R ^ 2) * mass ψ := by
  obtain ⟨C, hC, hgrad⟩ := ballPartition_gradient_square_sum_le
  refine ⟨C, hC, fun {R} hR c ψ hψ => ?_⟩
  apply localizationKineticError_le _
    (fun label => electronProductPartition_smooth _ (ballPartition_smooth R c) label) ψ hψ
  intro x
  simp_rw [electronProductPartition_derivative_square_sum _
    (fun b => (ballPartition_smooth R c b).differentiable (by simp))
    (ballPartition_square_sum R c)]
  calc
    _ ≤ ∑ _i : Fin n, C / R ^ 2 := Finset.sum_le_sum fun i _ => hgrad hR c (x i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem ballProductLocalization_support {R : ℝ} (hR : 0 < R) (c : Spatial)
    (label : Fin n → Bool) (ψ : Spinor n) (s : Spins n) (x : Positions n)
    (hx : localizeSpinor (electronProductPartition (ballPartition R c) label) ψ s x ≠ 0)
    (i : Fin n) :
    (label i = false → dist (x i) c < 2 * R) ∧ (label i = true → R < dist (x i) c) := by
  have hcut : ballPartition R c (label i) (x i) ≠ 0 := by
    intro hi
    apply hx
    unfold localizeSpinor electronProductPartition
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ballPartition R c (label j) (x j))
        (Finset.mem_univ i), hi, zero_mul, zero_smul]
  constructor
  · intro hi
    rw [hi] at hcut
    exact Metric.mem_ball.mp (ballPartition_inside_support hR c hcut)
  · intro hi
    rw [hi] at hcut
    exact lt_of_not_ge fun h => hcut (ballPartition_on_inner hR h).2

theorem ballProductLocalization_all_inside_antisymmetric {R : ℝ} (c : Spatial)
    {ψ : Spinor n} (hψ : antisymmetric ψ) :
    antisymmetric (localizeSpinor (electronProductPartition (ballPartition R c) (fun _ => false)) ψ) :=
  fun p s x => electronProductPartition_localized_perm _ _ hψ p (fun _ => rfl) s x

end Isomerization
