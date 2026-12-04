import Isomerization.DirichletComplementGap

noncomputable section

namespace Isomerization

/-- Graph-norm coercivity constant supplied by a positive physical mass gap. -/
def coulombComplementCoercivityConstant (m : Molecule) (Y : Configuration m)
    (n : ℕ) (g : ℝ) : ℝ :=
  (2 * (1 + max (fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n) 0 / g))⁻¹

theorem coulombComplementCoercivityConstant_pos (m : Molecule) (Y : Configuration m)
    (n : ℕ) {g : ℝ} (hg : 0 < g) :
    0 < coulombComplementCoercivityConstant m Y n g := by
  unfold coulombComplementCoercivityConstant
  positivity

/-- The ground-energy excess controls the graph norm whenever it controls
the physical mass with a positive constant. -/
theorem closedFragmentGroundExcessPair_coercive_of_massGap (m : Molecule)
    (Y : Configuration m) {n : ℕ} {g : ℝ} (hg : 0 < g) (v : sobolevGraphClosure n)
    (hgap : g * closedMass v ≤ (closedFragmentGroundExcessPair m Y n v v).re) :
    coulombComplementCoercivityConstant m Y n g * ‖v‖ ^ 2 ≤
      (closedFragmentGroundExcessPair m Y n v v).re := by
  let X := (closedFragmentGroundExcessPair m Y n v v).re
  let β := fragmentGroundEnergy m Y n - nuclearEnergyShift m Y n
  let K := max β 0
  have hK : 0 ≤ K := le_max_right _ _
  have hmass : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hmass_le : closedMass v ≤ X / g :=
    (le_div_iff₀ hg).mpr (by rw [mul_comm]; exact hgap)
  have hshift : (closedShiftedElectronicPair m Y n (coulombFormShift m n) v v).re =
      X + β * closedMass v := by
    dsimp only [X, β]
    rw [closedFragmentGroundExcessPair_diag_re,
      closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n)]
    unfold nuclearEnergyShift
    ring
  have hhalf : ‖v‖ ^ 2 / 2 ≤ (1 + K / g) * X := by
    calc
      _ ≤ (closedShiftedElectronicPair m Y n (coulombFormShift m n) v v).re :=
        ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y v).1
      _ = X + β * closedMass v := hshift
      _ ≤ X + K * closedMass v :=
        add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hmass) X
      _ ≤ X + K * (X / g) := add_le_add_left (mul_le_mul_of_nonneg_left hmass_le hK) X
      _ = _ := by ring
  have hden : 0 < 2 * (1 + K / g) := by positivity
  change (2 * (1 + K / g))⁻¹ * ‖v‖ ^ 2 ≤ X
  rw [← div_eq_inv_mul, div_le_iff₀ hden]
  calc
    _ ≤ 2 * ((1 + K / g) * X) := by linarith only [hhalf]
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The Coulomb excess form is coercive in the graph norm on the physical
orthogonal complement of the cut-off ground vectors. -/
theorem coulombHamiltonian_dirichletComplementCoercive_of_le_charge (m : Molecule)
    (Y : Configuration m) {n : ℕ} (hnZ : n ≤ m.electrons) :
    ∃ g > 0, ∀ (F : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n) {δ : ℝ}, δ < 1 →
      (∀ u, IsClosedFragmentGroundMinimizer m Y n u →
        ‖formEmbedding n u - formEmbedding n (F u)‖ ^ 2 ≤ δ) →
      0 < coulombComplementCoercivityConstant m Y n (g * (1 - δ)) ∧
        ∀ v : sobolevGraphClosure n,
          (∀ u, IsClosedFragmentGroundMinimizer m Y n u →
            inner ℂ (formEmbedding n (F u)) (formEmbedding n v) = 0) →
          coulombComplementCoercivityConstant m Y n (g * (1 - δ)) * ‖v‖ ^ 2 ≤
            (closedFragmentGroundExcessPair m Y n v v).re := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_dirichletComplementGap_of_le_charge m Y hnZ
  refine ⟨g, hg, fun F δ hδ hcut => ?_⟩
  obtain ⟨hpositive, hbound⟩ := hgap F hδ hcut
  refine ⟨coulombComplementCoercivityConstant_pos m Y n hpositive, fun v hv => ?_⟩
  apply closedFragmentGroundExcessPair_coercive_of_massGap m Y hpositive v
  rw [closedFragmentGroundExcessPair_diag_re]
  exact hbound v hv

end Isomerization
