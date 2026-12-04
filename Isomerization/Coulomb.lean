import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The clamped-nuclei Coulomb quadratic form, summed over the two spin states.
The kinetic coefficient here is the coefficient in Anapolitanos–Lewin, equation (1). -/

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

abbrev Spatial := EuclideanSpace ℝ (Fin 3)
abbrev Positions (n : ℕ) := Fin n → Spatial
abbrev Spins (n : ℕ) := Fin n → Fin 2
abbrev Spinor (n : ℕ) := Spins n → Positions n → ℂ

structure Molecule where
  nuclei : ℕ
  charge : Fin nuclei → ℕ
  positive : ∀ a, 0 < charge a

def Molecule.electrons (m : Molecule) : ℕ := ∑ a, m.charge a

abbrev Configuration (m : Molecule) :=
  {Y : Positions m.nuclei // Function.Injective Y}

def invDistance (x y : Spatial) : ℝ := (dist x y)⁻¹

def repulsionSum {n : ℕ} (q : Fin n → ℝ) (x : Positions n) : ℝ :=
  ∑ i, ∑ j, if i < j then q i * q j * invDistance (x i) (x j) else 0

def potential (m : Molecule) (Y : Configuration m) (x : Positions m.electrons) : ℝ :=
  repulsionSum (fun a => (m.charge a : ℝ)) Y.val +
    repulsionSum (fun _ => 1) x -
    ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)

def translate (m : Molecule) (u : Spatial) (Y : Configuration m) : Configuration m :=
  ⟨fun a => Y.val a + u, fun _ _ h => Y.property (add_right_cancel h)⟩

theorem invDistance_translate (x y u : Spatial) :
    invDistance (x + u) (y + u) = invDistance x y := by
  simp only [invDistance, dist_add_right]

theorem potential_translate (m : Molecule) (Y : Configuration m)
    (x : Positions m.electrons) (u : Spatial) :
    potential m (translate m u Y) (fun i => x i + u) = potential m Y x := by
  simp only [potential, translate, repulsionSum, invDistance_translate]

theorem invDistance_le_nuclearRepulsion (m : Molecule) (Y : Configuration m)
    {a b : Fin m.nuclei} (hab : a < b) :
    invDistance (Y.val a) (Y.val b) ≤
      repulsionSum (fun i => (m.charge i : ℝ)) Y.val := by
  let interaction (i j : Fin m.nuclei) : ℝ :=
    if i < j then (m.charge i : ℝ) * (m.charge j : ℝ) *
      invDistance (Y.val i) (Y.val j) else 0
  have hterm (i j : Fin m.nuclei) : 0 ≤ interaction i j := by
    unfold interaction
    split
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (inv_nonneg.mpr dist_nonneg)
    · exact le_rfl
  have hA : (1 : ℝ) ≤ m.charge a := by
    exact_mod_cast Nat.succ_le_of_lt (m.positive a)
  have hB : (1 : ℝ) ≤ m.charge b := by
    exact_mod_cast Nat.succ_le_of_lt (m.positive b)
  calc
    invDistance (Y.val a) (Y.val b) ≤ interaction a b := by
      rw [show interaction a b = (m.charge a : ℝ) * (m.charge b : ℝ) *
          invDistance (Y.val a) (Y.val b) from if_pos hab]
      exact le_mul_of_one_le_left (inv_nonneg.mpr dist_nonneg)
        (one_le_mul_of_one_le_of_one_le hA hB)
    _ ≤ ∑ j, interaction a j :=
      Finset.single_le_sum (fun j _ => hterm a j) (Finset.mem_univ b)
    _ ≤ ∑ i, ∑ j, interaction i j :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hterm i j))
        (Finset.mem_univ a)
    _ = repulsionSum (fun i => (m.charge i : ℝ)) Y.val := rfl

def coordinateDirection {n : ℕ} (i : Fin n) (k : Fin 3) : Positions n :=
  Pi.single i (EuclideanSpace.single k 1)

def antisymmetric {n : ℕ} (ψ : Spinor n) : Prop :=
  ∀ (p : Equiv.Perm (Fin n)) (s : Spins n) (x : Positions n),
    ψ (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * ψ s x

noncomputable def mass {n : ℕ} (ψ : Spinor n) : ℝ :=
  ∑ s, ∫ x, ‖ψ s x‖ ^ 2

def testState {n : ℕ} (ψ : Spinor n) : Prop :=
  antisymmetric ψ ∧
    (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) ∧ mass ψ = 1

noncomputable def energyForm (m : Molecule) (Y : Configuration m)
    (ψ : Spinor m.electrons) : ℝ :=
  ∑ s, ∫ x, (∑ i, ∑ k, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2) +
    potential m Y x * ‖ψ s x‖ ^ 2

noncomputable def groundEnergy (m : Molecule) (Y : Configuration m) : ℝ :=
  sInf (energyForm m Y '' {ψ | testState ψ})

/-- Uniform nuclear collision exclusion from the electronic lower bound. -/
theorem nuclear_separation_of_energy_bound (m : Molecule) {energy : Configuration m → ℝ}
    {L c : ℝ}
    (lower : ∀ Y, repulsionSum (fun i => (m.charge i : ℝ)) Y.val ≤ energy Y + L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y, energy Y ≤ c →
      ∀ a b, a ≠ b → δ ≤ dist (Y.val a) (Y.val b) := by
  have hM : 0 < max 1 (c + L) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(max 1 (c + L))⁻¹, inv_pos.mpr hM, ?_⟩
  intro Y hE a b hab
  have hd : 0 < dist (Y.val a) (Y.val b) := dist_pos.mpr (Y.property.ne hab)
  have hrep : invDistance (Y.val a) (Y.val b) ≤
      repulsionSum (fun i => (m.charge i : ℝ)) Y.val := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact invDistance_le_nuclearRepulsion m Y hlt
    · rw [invDistance, dist_comm]
      exact invDistance_le_nuclearRepulsion m Y hgt
  apply (inv_le_comm₀ hd hM).mp
  exact hrep.trans ((lower Y).trans ((add_le_add_right hE L).trans (le_max_right _ _)))

end Isomerization
