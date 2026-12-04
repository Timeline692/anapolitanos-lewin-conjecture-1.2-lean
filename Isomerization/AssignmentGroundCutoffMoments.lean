import Isomerization.AssignedClusterMoments
import Isomerization.ProductBallCutoffSplit
import Isomerization.AssignmentSourcePackage

open MeasureTheory Filter
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {n : ℕ}

private theorem fragmentNuclearSixth_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c : Bool → Spatial)
    {B : ℝ} (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (a : Bool) :
    (∑ i : Fin (nuclearFragment m ν a).nuclei, |((nuclearFragment m ν a).charge i : ℝ)| *
      ‖(nuclearFragmentConfiguration m Y ν a).val i - c a‖ ^ 6) ≤
      ((nuclearFragment m ν a).electrons : ℝ) * B ^ 6 := by
  calc
    _ ≤ ∑ i : Fin (nuclearFragment m ν a).nuclei,
      ((nuclearFragment m ν a).charge i : ℝ) * B ^ 6 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply pow_le_pow_left₀ (norm_nonneg _) _ 6
        rw [← dist_eq_norm, nuclearFragmentConfiguration_apply]
        simpa only [nuclearFragmentEmbedding_label] using hY (nuclearFragmentEmbedding m ν a i)
    _ = _ := by simp [Molecule.electrons, Finset.sum_mul]

/-- Uniform charge factor for the sixth-moment envelope on an assigned cell. -/
def clusterCrossSixthMomentFactor (m : Molecule) (ν : Fin m.nuclei → Bool) (a b : ℕ) : ℝ :=
  2 * ((nuclearFragment m ν false).electrons + (a : ℝ)) *
    ((nuclearFragment m ν true).electrons + (b : ℝ))

theorem clusterCrossSixthMomentFactor_nonneg (m : Molecule) (ν : Fin m.nuclei → Bool) (a b : ℕ) :
    0 ≤ clusterCrossSixthMomentFactor m ν a b := by
  unfold clusterCrossSixthMomentFactor
  positivity

private theorem clusterCrossNuclearMoment6_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c : Bool → Spatial)
    {B : ℝ} (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (a b : ℕ) :
    clusterCrossNuclearMoment6 m Y ν (c false) (c true) a b ≤
      clusterCrossSixthMomentFactor m ν a b * B ^ 6 := by
  unfold clusterCrossNuclearMoment6
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (fragmentNuclearSixth_le m Y ν c hY false) (by positivity))
    (mul_le_mul_of_nonneg_left (fragmentNuclearSixth_le m Y ν c hY true) (by positivity))).trans ?_
  unfold clusterCrossSixthMomentFactor
  have h : 0 ≤ (a : ℝ) * (((nuclearFragment m ν true).electrons : ℝ) + b) * B ^ 6 +
      (((nuclearFragment m ν false).electrons : ℝ) + a) * b * B ^ 6 := by positivity
  linarith only [h, show
      2 * (((nuclearFragment m ν false).electrons : ℝ) + a) *
        (((nuclearFragment m ν true).electrons : ℝ) + b) * B ^ 6 -
      (((nuclearFragment m ν false).electrons : ℝ) * B ^ 6 *
        (((nuclearFragment m ν true).electrons : ℝ) + b) +
        (((nuclearFragment m ν false).electrons : ℝ) + a) *
        (((nuclearFragment m ν true).electrons : ℝ) * B ^ 6)) =
      (a : ℝ) * (((nuclearFragment m ν true).electrons : ℝ) + b) * B ^ 6 +
      (((nuclearFragment m ν false).electrons : ℝ) + a) * b * B ^ 6 by ring]

private theorem clusterCrossElectronFactor_le (m : Molecule) (ν : Fin m.nuclei → Bool) (a b : ℕ) :
    clusterCrossElectronFactor m ν a b ≤ clusterCrossSixthMomentFactor m ν a b := by
  unfold clusterCrossElectronFactor clusterCrossSixthMomentFactor
  have h₁ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
    (Nat.cast_nonneg (α := ℝ) (nuclearFragment m ν false).electrons) (a := (a : ℝ)))
    (show 0 ≤ ((nuclearFragment m ν true).electrons : ℝ) + b by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (Nat.cast_nonneg (α := ℝ) (nuclearFragment m ν true).electrons) (a := (b : ℝ)))
    (show 0 ≤ ((nuclearFragment m ν false).electrons : ℝ) + a by positivity)
  linarith only [h₁, h₂]

/-- The true sixth-moment envelope of the split cutoff spin components is
integrable, with total integral controlled by the uncut assigned moment. -/
theorem clusterCrossMomentEnvelope6_scaledCutoff_le_assignmentPhysicalSixthMoment
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (S : Finset (Fin n)) (hn : 0 < n) (c : Bool → Spatial) {B r R : ℝ}
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B)
    (hR : 0 < R) (hRr : R / 8 ≤ r / 10) (hsep : r ≤ dist (c false) (c true))
    (u : FermionAmbientL2 n)
    (hmom : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖u s x‖ ^ 2)) :
    let e := electronicClusterFinSplit S
    let F (z : Positions S.card × Positions (n - S.card)) :=
      scaledProductBallCutoff (fun _ => c false) R z.1 *
      scaledProductBallCutoff (fun _ => c true) R z.2
    let W := clusterCrossMomentEnvelope6 m Y ν (a := S.card) (b := n - S.card) (c false) (c true)
    (∀ s : Spins n, Integrable (fun z => W z * ‖F z • u s (e.symm z)‖ ^ 2)) ∧
    (∑ s : Spins n, ∫ z, W z * ‖F z • u s (e.symm z)‖ ^ 2) ≤
      clusterCrossSixthMomentFactor m ν S.card (n - S.card) * assignmentPhysicalSixthMoment hn c B u := by
  let e := electronicClusterFinSplit S
  let χ := scaledProductBallCutoff (fun i : Fin n => if i ∈ S then c false else c true) R
  let ψ (s : Spins n) (x : Positions n) : ℂ := χ x • u s x
  let ρ (x : Positions n) := farthestClusterDistance c x hn
  let K := clusterCrossSixthMomentFactor m ν S.card (n - S.card)
  let W := clusterCrossMomentEnvelope6 m Y ν (a := S.card) (b := n - S.card) (c false) (c true)
  let C := clusterCrossNuclearMoment6 m Y ν (c false) (c true) S.card (n - S.card)
  let D := clusterCrossElectronFactor m ν S.card (n - S.card)
  have hr : 0 ≤ r := by linarith only [hR, hRr]
  have hK : 0 ≤ K := clusterCrossSixthMomentFactor_nonneg _ _ _ _
  have hψ (s : Spins n) : AEStronglyMeasurable (ψ s) :=
    (scaledProductBallCutoff_contDiff _ _).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hpoint (s : Spins n) (x : Positions n) : ‖ψ s x‖ ^ 2 ≤ ‖u s x‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [show ψ s x = χ x • u s x from rfl, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (scaledProductBallCutoff_norm_le_one _ _ _)
  have hmass (s : Spins n) : Integrable (fun x => ‖u s x‖ ^ 2) := spinorL2_integrable_norm_sq _
  have hψmass (s : Spins n) : Integrable (fun x => ‖ψ s x‖ ^ 2) :=
    (hmass s).mono' ((hψ s).norm.pow 2) (ae_of_all _ fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖ψ s x‖)] using hpoint s x)
  have hρm : Continuous ρ := by
    unfold ρ farthestClusterDistance nearestClusterDistance
    exact Continuous.finset_sup'_apply _ fun i _ => Continuous.finset_inf'_apply _ fun j _ =>
      (continuous_apply i).dist continuous_const
  have hψmoment (s : Spins n) : Integrable (fun x => ρ x ^ 6 * ‖ψ s x‖ ^ 2) :=
    (hmom s).mono' ((hρm.aestronglyMeasurable.pow 6).mul ((hψ s).norm.pow 2))
      (ae_of_all _ fun x => by
        have hρ : 0 ≤ ρ x ^ 6 := pow_nonneg (farthestClusterDistance_nonneg c x hn) _
        simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ (sq_nonneg ‖ψ s x‖))] using
          mul_le_mul_of_nonneg_left (hpoint s x) hρ)
  have hsupp (s : Spins n) : ∀ᵐ x, ψ s x ≠ 0 →
      (∀ i : S, dist (x i) (c false) ≤ r / 10) ∧
      (∀ i : {i : Fin n // i ∉ S}, dist (x i) (c true) ≤ r / 10) := by
    refine ae_of_all _ fun x hx => ?_
    have hχ : χ x ≠ 0 := fun hz => hx (by simp [ψ, hz])
    have h := scaledProductBallCutoff_nonzero _ x hR hχ
    exact ⟨fun i => (by simpa only [if_pos i.property] using (h i).le.trans hRr),
      fun i => (by simpa only [if_neg i.property] using (h i).le.trans hRr)⟩
  have main (s : Spins n) := integrable_clusterCrossMomentEnvelope6_of_assigned_balls
    m Y ν S hn c hr hsep (ψ s) (hψ s) (hψmass s) (hψmoment s) (hsupp s)
  have hsplit (s : Spins n) (z : Positions S.card × Positions (n - S.card)) :
      ψ s (e.symm z) =
        (scaledProductBallCutoff (fun _ => c false) R z.1 *
          scaledProductBallCutoff (fun _ => c true) R z.2) • u s (e.symm z) := by
    simp only [ψ, χ, scaledProductBallCutoff_split S (c false) (c true) R, e,
      MeasurableEquiv.apply_symm_apply]
  dsimp only
  simp only [e] at hsplit
  simp only [← hsplit]
  refine ⟨fun s => (main s).1, ?_⟩
  change (∑ s : Spins n, ∫ z, W z * ‖ψ s (e.symm z)‖ ^ 2) ≤
    K * assignmentPhysicalSixthMoment hn c B u
  calc
    _ ≤ ∑ s : Spins n, K * (B ^ 6 * ‖u s‖ ^ 2 + ∫ x, ρ x ^ 6 * ‖u s x‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      refine (main s).2.trans ?_
      have hmass' := integral_mono (hψmass s) (hmass s) (hpoint s)
      have hmoment' := integral_mono (hψmoment s) (hmom s) fun x =>
        mul_le_mul_of_nonneg_left (hpoint s x) (pow_nonneg (farthestClusterDistance_nonneg c x hn) _)
      have hC : C ≤ K * B ^ 6 := clusterCrossNuclearMoment6_le m Y ν c hY _ _
      have hD : D ≤ K := clusterCrossElectronFactor_le _ _ _ _
      change C * (∫ x, ‖ψ s x‖ ^ 2) + D * (∫ x, ρ x ^ 6 * ‖ψ s x‖ ^ 2) ≤ _
      rw [mul_add, ← mul_assoc K, spinorL2_norm_sq_eq_integral]
      exact add_le_add
        (mul_le_mul hC hmass' (integral_nonneg fun _ => sq_nonneg _) (by positivity))
        (mul_le_mul hD hmoment' (integral_nonneg fun x =>
          mul_nonneg (pow_nonneg (farthestClusterDistance_nonneg c x hn) _) (sq_nonneg _)) hK)
    _ = _ := by
      rw [← Finset.mul_sum]
      simp only [assignmentPhysicalSixthMoment, ρ, Finset.sum_add_distrib,
        ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]

end Isomerization
