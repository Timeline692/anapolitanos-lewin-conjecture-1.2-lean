import Isomerization.OccupationAssignmentCrossDifference

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The actual assignment cross multiplier retains the same bound on the
ambient spinor space, including when its input is a projected source. -/
theorem norm_ambientAssignmentCrossOperator_le
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) :
    ‖ambientAssignmentCrossOperator m Y ν hd c q hsep hY‖ ≤ clusterCrossNormBound m n d := by
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  let C := clusterCrossNormBound m n d
  have hC : 0 ≤ C := (abs_nonneg _).trans (clusterSectorCrossPotential_abs_le m Y ν hd c q hsep hY 0)
  apply V.opNorm_le_bound hC
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ambientAssignmentCrossOperator_ae m Y ν hd c q hsep hY x s] with y hy
  rw [hy, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (clusterSectorCrossPotential_abs_le m Y ν hd c q hsep hY y) (norm_nonneg _)

private theorem norm_inner_cross_shift_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : H →L[ℂ] H) {C : ℝ} (hC : ‖V‖ ≤ C) (shift : ℝ) (x y : H) :
    ‖inner ℂ x (V y - (shift : ℂ) • y)‖ ≤ (C + |shift|) * ‖x‖ * ‖y‖ := by
  have h := (V.le_opNorm y).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg y))
  calc
    _ ≤ ‖x‖ * ‖V y - (shift : ℂ) • y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖V y‖ + ‖(shift : ℂ) • y‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖x‖ * (C * ‖y‖ + |shift| * ‖y‖) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (add_le_add_right h _) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 2700000 in
theorem norm_occupationAssignmentInteracting_sub_decoupled_apply_le
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (E shift : ℝ) (u v : fullProductDirichletFormDomain S (clusterAssignmentCell R c σ)) :
    let Ω := clusterAssignmentCell R c σ
    let JD := fullProductDirichletEmbedding S Ω
    let B₀ := fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
      (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
      (nuclearFragmentConfiguration m Y ν true) S Ω E
    ‖occupationAssignmentInteractingAtEnergyPair m Y hR c q hFour σ hσ S hS (E + shift) u v - B₀ u v‖ ≤
      (clusterCrossNormBound m n d + |shift|) * ‖JD u‖ * ‖JD v‖ := by
  have hDiff := occupationAssignmentInteracting_sub_decoupled_apply m Y ν hR hd c q hsep hFour hY
    σ hσ S hS E shift u v
  dsimp only at hDiff ⊢
  rw [hDiff]
  exact norm_inner_cross_shift_le _ (norm_ambientAssignmentCrossOperator_le m Y ν hd c q hsep hY) shift _ _

end Isomerization
