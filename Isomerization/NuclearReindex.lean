import Isomerization.FragmentEnergy
import Isomerization.NuclearFragments

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace Isomerization

/-- Counting both orientations replaces the order-dependent pair sum by
a symmetric sum with a factor of two. -/
theorem two_mul_repulsionSum_eq_symmetric_sum {n : ℕ} (q : Fin n → ℝ) (x : Positions n) :
    2 * repulsionSum q x = ∑ i, ∑ j, q i * q j * invDistance (x i) (x j) := by
  let v (i j : Fin n) := q i * q j * invDistance (x i) (x j)
  let a (i j : Fin n) := if i < j then v i j else 0
  have hs (i j : Fin n) : v j i = v i j := by
    have hd : invDistance (x j) (x i) = invDistance (x i) (x j) := by
      rw [invDistance, dist_comm (x j) (x i)]
      rfl
    dsimp [v]
    rw [hd, mul_comm (q j) (q i)]
  have hpair (i j : Fin n) : a i j + a j i = v i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [a, if_pos hij, if_neg (not_lt_of_ge hij.le), add_zero]
    · simp [a, v, invDistance]
    · simp only [a, if_pos hji, if_neg (not_lt_of_ge hji.le), zero_add, hs]
  have hswap : (∑ i, ∑ j, a j i) = ∑ i, ∑ j, a i j := Finset.sum_comm
  calc
    _ = (∑ i, ∑ j, a i j) + (∑ i, ∑ j, a j i) := by
      rw [hswap, two_mul]
      rfl
    _ = ∑ i, ∑ j, (a i j + a j i) := by simp_rw [Finset.sum_add_distrib]
    _ = _ := by simp only [hpair, v]

theorem nuclearRepulsion_reindex_nuclei (m m' : Molecule)
    (Y : Configuration m) (Y' : Configuration m') (e : Fin m.nuclei ≃ Fin m'.nuclei)
    (hq : ∀ a, m'.charge (e a) = m.charge a) (hY : ∀ a, Y'.val (e a) = Y.val a) :
    nuclearRepulsion m' Y' = nuclearRepulsion m Y := by
  apply (mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num)).mp
  unfold nuclearRepulsion
  rw [two_mul_repulsionSum_eq_symmetric_sum, two_mul_repulsionSum_eq_symmetric_sum]
  let w (i j : Fin m'.nuclei) :=
    (m'.charge i : ℝ) * m'.charge j * invDistance (Y'.val i) (Y'.val j)
  calc
    (∑ i', ∑ j', w i' j') = ∑ i, ∑ j', w (e i) j' :=
      (Equiv.sum_comp e (fun i' => ∑ j', w i' j')).symm
    _ = ∑ i, ∑ j, w (e i) (e j) :=
      Finset.sum_congr rfl fun i _ => (Equiv.sum_comp e (w (e i))).symm
    _ = _ := by simp only [w, hq, hY]

theorem fragmentElectronNuclearAttraction_reindex_nuclei (m m' : Molecule)
    (Y : Configuration m) (Y' : Configuration m') (e : Fin m.nuclei ≃ Fin m'.nuclei)
    (hq : ∀ a, m'.charge (e a) = m.charge a) (hY : ∀ a, Y'.val (e a) = Y.val a)
    {k : ℕ} (ψ : Spinor k) :
    fragmentElectronNuclearAttraction m' Y' k ψ = fragmentElectronNuclearAttraction m Y k ψ := by
  unfold fragmentElectronNuclearAttraction
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  let w (a : Fin m'.nuclei) := (m'.charge a : ℝ) *
    (∫ x, invDistance (x i) (Y'.val a) * ‖ψ s x‖ ^ 2)
  calc
    (∑ a', w a') = ∑ a, w (e a) := (Equiv.sum_comp e w).symm
    _ = _ := by simp only [w, hq, hY]

/-- Relabelling nuclei preserves the fragment form for every occupation. -/
theorem fragmentEnergyForm_reindex_nuclei (m m' : Molecule)
    (Y : Configuration m) (Y' : Configuration m') (e : Fin m.nuclei ≃ Fin m'.nuclei)
    (hq : ∀ a, m'.charge (e a) = m.charge a) (hY : ∀ a, Y'.val (e a) = Y.val a)
    {k : ℕ} (ψ : Spinor k) :
    fragmentEnergyForm m' Y' k ψ = fragmentEnergyForm m Y k ψ := by
  simp only [fragmentEnergyForm, nuclearRepulsion_reindex_nuclei m m' Y Y' e hq hY,
    fragmentElectronNuclearAttraction_reindex_nuclei m m' Y Y' e hq hY]

/-- Relabelling nuclei preserves the exact fragment ground energy. -/
theorem fragmentGroundEnergy_reindex_nuclei (m m' : Molecule)
    (Y : Configuration m) (Y' : Configuration m') (e : Fin m.nuclei ≃ Fin m'.nuclei)
    (hq : ∀ a, m'.charge (e a) = m.charge a) (hY : ∀ a, Y'.val (e a) = Y.val a) (k : ℕ) :
    fragmentGroundEnergy m' Y' k = fragmentGroundEnergy m Y k := by
  have h : fragmentEnergyForm m' Y' k = fragmentEnergyForm m Y k :=
    funext (fragmentEnergyForm_reindex_nuclei m m' Y Y' e hq hY)
  simp only [fragmentGroundEnergy, h]

theorem electrons_reindex_nuclei (m m' : Molecule) (e : Fin m.nuclei ≃ Fin m'.nuclei)
    (hq : ∀ a, m'.charge (e a) = m.charge a) : m'.electrons = m.electrons := by
  calc
    m'.electrons = ∑ a, m'.charge (e a) := (Equiv.sum_comp e m'.charge).symm
    _ = m.electrons := by simp only [hq, Molecule.electrons]

/-- The embedding of a nuclear fragment has precisely its assigned labels as its range. -/
theorem nuclearFragmentEmbedding_range {ι : Type*} (m : Molecule) (label : Fin m.nuclei → ι) (a : ι) :
    Set.range (nuclearFragmentEmbedding m label a) = {i | label i = a} := by
  unfold nuclearFragmentEmbedding
  rw [Finset.range_orderEmbOfFin]
  ext i
  exact mem_nuclearFragmentIndices m label a i

/-- Two injective enumerations of the same nuclear labels differ by a reindexing. -/
theorem exists_nuclearReindex_of_range_eq {k l n : ℕ} (f : Fin k → Fin n) (g : Fin l → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) (h : Set.range f = Set.range g) :
    ∃ e : Fin k ≃ Fin l, ∀ i, g (e i) = f i := by
  refine ⟨(Equiv.ofInjective f hf).trans
    ((Equiv.setCongr h).trans (Equiv.ofInjective g hg).symm), fun i => ?_⟩
  change g ((Equiv.ofInjective g hg).symm (Equiv.setCongr h ((Equiv.ofInjective f hf) i))) = f i
  rw [Equiv.apply_ofInjective_symm hg]
  rfl

end Isomerization
