import Isomerization.TwoClusterGroundEnergyShellOnCompact
import Isomerization.TwoClusterRayBinding

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

/-- For every genuine two-fragment partition, sufficiently separated
closed-sublevel layouts at fixed shape reach the chosen inner shell.
Both charged and neutral optimal occupations are covered. -/
theorem uniform_twoCluster_groundEnergy_shell_entry_on_compact
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν)
    (c : ℝ) {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ Q ∈ K, ∀ (Y : Configuration m) (centres : Bool → Spatial),
      T ≤ dist (centres false) (centres true) →
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (centres a) (Q a)) →
      groundEnergy m Y ≤ c →
      ∃ (W : Configuration m) (centres' : Bool → Spatial),
        dist (centres' false) (centres' true) ∈ Icc T (2 * T) ∧
        (∀ a, nuclearFragmentConfiguration m W ν a =
          translate (nuclearFragment m ν a) (centres' a) (Q a)) ∧
        groundEnergy m W ≤ c ∧ JoinedIn {Z | groundEnergy m Z ≤ c} Y W := by
  have hNuc (a : Bool) : 0 < (nuclearFragment m ν a).nuclei := by
    obtain ⟨i, hi⟩ := hν a
    exact Finset.card_pos.mpr ⟨i, (mem_nuclearFragmentIndices m ν a i).mpr hi⟩
  have hElectrons : 0 < m.electrons := by
    obtain ⟨i, _⟩ := hν false
    exact Finset.sum_pos' (fun j _ => Nat.zero_le (m.charge j))
      ⟨i, Finset.mem_univ _, m.positive i⟩
  exact uniform_twoCluster_groundEnergy_shell_entry_for_layouts_on_compact m ν hν hElectrons c hK hne
    (fun Q _ base B => exists_twoCluster_shell_binding_witness m ν Q base (hNuc false) (hNuc true) B)

end Isomerization
