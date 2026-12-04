import Isomerization.Coulomb
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped BigOperators ContDiff

namespace Isomerization

noncomputable section

private def axis : Spatial := EuclideanSpace.single (0 : Fin 3) 1

private def centre {n : ℕ} (i : Fin n) : Spatial :=
  (i.val : ℝ) • axis

private theorem centre_separated {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    1 ≤ dist (centre i) (centre j) := by
  have hnorm : ‖axis‖ = 1 := by simp [axis, EuclideanSpace.norm_single]
  rw [dist_eq_norm_sub, centre, centre, ← sub_smul, norm_smul, hnorm, mul_one,
    Real.norm_eq_abs]
  rcases lt_or_gt_of_ne (Fin.val_injective.ne h) with hlt | hgt
  · have hi : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hj : (i.val : ℝ) - j.val ≤ 0 := by linarith
    rw [abs_of_nonpos hj]
    linarith
  · have hj : (j.val : ℝ) + 1 ≤ i.val := by
      exact_mod_cast Nat.succ_le_of_lt hgt
    have hi : 0 ≤ (i.val : ℝ) - j.val := by linarith
    rw [abs_of_nonneg hi]
    linarith

private def orbital {n : ℕ} (j : Fin n) : ContDiffBump (centre j) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def trialMatrix {n : ℕ} (x : Positions n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (orbital j (x i) : ℝ)

private def trialSpinor (n : ℕ) : Spinor n :=
  fun _ x => (trialMatrix x).det

private theorem trialSpinor_antisymmetric (n : ℕ) : antisymmetric (trialSpinor n) := by
  intro p _ x
  change ((trialMatrix x).submatrix p id).det =
    ((p.sign : ℤ) : ℂ) * (trialMatrix x).det
  exact Matrix.det_permute p (trialMatrix x)

private theorem trialSpinor_contDiff (n : ℕ) (s : Spins n) :
    ContDiff ℝ ∞ (trialSpinor n s) := by
  have h (i j : Fin n) :
      ContDiff ℝ ∞ (fun x : Positions n => (trialMatrix x) i j) :=
    Complex.ofRealCLM.contDiff.comp ((orbital j).contDiff.comp (contDiff_apply ℝ Spatial i))
  change ContDiff ℝ ∞ (fun x : Positions n => (trialMatrix x).det)
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro p hp
  exact contDiff_const.mul (contDiff_prod fun i _ => h (p i) i)

private theorem trialSpinor_compact (n : ℕ) (s : Spins n) :
    HasCompactSupport (trialSpinor n s) := by
  let K := ⋃ j : Fin n, Metric.closedBall (centre j) (1 / 2)
  have hK : IsCompact K := isCompact_iUnion fun _ => isCompact_closedBall _ _
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_pi_infinite (fun _ : Fin n => hK)) ?_
  intro x hx
  show ∀ i, x i ∈ K
  intro i
  by_contra hi
  change (trialMatrix x).det ≠ 0 at hx
  apply hx (Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_)
  have hj : x i ∉ Metric.closedBall (centre j) (1 / 2) :=
    fun hj => hi (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hd : (orbital j).rOut ≤ dist (x i) (centre j) := by
    exact le_of_lt (lt_of_not_ge (fun h => hj (Metric.mem_closedBall.mpr h)))
  simp only [trialMatrix, (orbital j).zero_of_le_dist hd, Complex.ofReal_zero]

private theorem trialSpinor_at_centres (n : ℕ) (s : Spins n) :
    trialSpinor n s centre = 1 := by
  have hmat : trialMatrix (centre : Positions n) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [trialMatrix, Matrix.one_apply_eq]
      have hcentre : centre i ∈ Metric.closedBall (centre i) (orbital i).rIn :=
        Metric.mem_closedBall_self (orbital i).rIn_pos.le
      rw [(orbital i).one_of_mem_closedBall hcentre, Complex.ofReal_one]
    · have hd : (orbital j).rOut ≤ dist (centre i) (centre j) :=
        (by norm_num [orbital] : (orbital j).rOut ≤ 1).trans (centre_separated hij)
      rw [Matrix.one_apply_ne hij]
      simp only [trialMatrix, (orbital j).zero_of_le_dist hd, Complex.ofReal_zero]
  simp only [trialSpinor, hmat, Matrix.det_one]

private theorem mass_trialSpinor_pos (n : ℕ) : 0 < mass (trialSpinor n) := by
  unfold mass
  apply Finset.sum_pos
  · intro s _
    have hcont : Continuous (fun x : Positions n => ‖trialSpinor n s x‖ ^ 2) :=
      (trialSpinor_contDiff n s).continuous.norm.pow 2
    have hcomp : HasCompactSupport (fun x : Positions n => ‖trialSpinor n s x‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact (trialSpinor_compact n s) ?_
      intro x hx
      apply subset_tsupport
      intro hzero
      exact hx (by simp [show trialSpinor n s x = 0 from hzero])
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp
      (fun _ => sq_nonneg _) (x := centre) (by simp [trialSpinor_at_centres])
  · exact ⟨fun _ => 0, Finset.mem_univ _⟩

theorem mass_real_mul {n : ℕ} (c : ℝ) (ψ : Spinor n) :
    mass (fun s x => (c : ℂ) * ψ s x) = c ^ 2 * mass ψ := by
  simp only [mass, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    integral_const_mul, Finset.mul_sum]

/-- A real scalar multiplies both parts of the Coulomb quadratic form by its square. -/
theorem energyForm_real_mul (m : Molecule) (Y : Configuration m) (c : ℝ)
    (ψ : Spinor m.electrons) (hψ : ∀ s, Differentiable ℝ (ψ s)) :
    energyForm m Y (fun s x => (c : ℂ) * ψ s x) = c ^ 2 * energyForm m Y ψ := by
  unfold energyForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [fderiv_const_mul (hψ s x) (c : ℂ)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
  ring

/-- There is a normalized, smooth, compactly supported, antisymmetric trial
state for every finite electron number, including the vacuum. -/
theorem testState_nonempty (n : ℕ) : ({ψ : Spinor n | testState ψ} : Set (Spinor n)).Nonempty := by
  let φ := trialSpinor n
  let c := (Real.sqrt (mass φ))⁻¹
  have hm : 0 < mass φ := mass_trialSpinor_pos n
  refine ⟨fun s x => (c : ℂ) * φ s x, ?_, ?_, ?_⟩
  · intro p s x
    change (c : ℂ) * trialSpinor n (s ∘ p) (x ∘ p) =
      ((p.sign : ℤ) : ℂ) * ((c : ℂ) * trialSpinor n s x)
    rw [trialSpinor_antisymmetric n p s x]
    exact mul_left_comm _ _ _
  · intro s
    exact ⟨contDiff_const.mul (trialSpinor_contDiff n s),
      (trialSpinor_compact n s).mul_left⟩
  · rw [mass_real_mul]
    simp only [c, inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']

/-- The variational set of Coulomb trial energies is nonempty for every geometry. -/
theorem coulomb_trial_energies_nonempty (m : Molecule) (Y : Configuration m) :
    (energyForm m Y '' {ψ | testState ψ}).Nonempty :=
  (testState_nonempty m.electrons).image (energyForm m Y)

end

end Isomerization
