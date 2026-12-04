import Isomerization.TwoClusterBoundaryShellPatch
import Isomerization.TwoClusterUnconditionalShellEntry
import Isomerization.TwoClusterDispersionLayouts
import Isomerization.TwoClusterRayBinding

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
/-- A fixed-shape two-cluster exterior bounded by the critical energy
in all directions gives the local boundary splice at the same level. -/
theorem exists_twoClusterBoundaryPatch_of_uniform_exterior
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x)
    (hTarget :
      let ν := ξ.symm ∘ nuclearClusterLabel x
      let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
      ∃ R : ℝ, ∀ (Y : Configuration m) (centres : Bool → Spatial),
        R ≤ dist (centres true) (centres false) →
        (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (centres a) (Z a)) →
        groundEnergy m Y ≤ c) :
    let S := {y : AnchoredConfiguration m i | groundEnergy m y.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  apply exists_twoClusterBoundaryShellPatch_of_shellEntry x Q hQ ξ ?_ hTarget
  intro ν K hK hne
  have hν : Function.Surjective ν := fun a => ⟨(ξ a).out, by
    change ξ.symm (nuclearClusterLabel x (ξ a).out) = a
    rw [nuclearClusterLabel_out (ξ a), ξ.symm_apply_apply]⟩
  exact uniform_twoCluster_groundEnergy_shell_entry_on_compact m ν hν c hK hne

set_option maxHeartbeats 5000000 in
/-- An optimal ionic allocation gives the local two-cluster boundary
splice, including equality of the threshold with the energy level. -/
theorem exists_twoClusterBoundaryPatch_of_optimal_ionic_allocation
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) (q : ElectronAllocation Bool m.electrons)
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons ≤ c) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (q.val a)) =
      fragmentThreshold (nuclearFragment m ν) Z m.electrons →
    (∃ a b : Bool, q.val a < (nuclearFragment m ν a).electrons ∧
      (nuclearFragment m ν b).electrons < q.val b) →
    let S := {y : AnchoredConfiguration m i | groundEnergy m y.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  intro ν Z hMin hOpposite
  obtain ⟨R, _, hAll⟩ := exists_groundEnergy_lt_fragmentThreshold_on_separated_ionic_layouts m ν Z q hMin hOpposite
  have hThreshold : fragmentThreshold (nuclearFragment m ν) Z m.electrons ≤ c :=
    (fragmentThreshold_relabel m (nuclearClusterLabel x) ξ Q m.electrons).le.trans hLevel
  apply exists_twoClusterBoundaryPatch_of_uniform_exterior x Q hQ ξ
  exact ⟨R, fun Y centres hR hShape => (hAll Y centres hR hShape).le.trans hThreshold⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6500000 in
/-- If normalized neutral mixtures cancel all retained permanent orders,
the strict dispersion exterior gives the local two-cluster boundary splice. -/
theorem exists_twoClusterBoundaryPatch_of_dispersion_mixtures
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i) {c : ℝ}
    (Q : ∀ a, Configuration (nuclearFragment m (nuclearClusterLabel x) a))
    (hQ : ∀ a j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) a j, a.out) = ↑((Q a).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) (p q : ℕ) (hOrder : 6 ≤ p + q)
    (hLevel : fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons ≤ c) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∀ s : ElectronAllocation Bool m.electrons, s ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (s.val a)) →
    (let f := nuclearFragment m ν false
     let b : FragmentBindingCondition f (Z false) f.electrons :=
       fragmentBindingCondition_of_le_charge f (Z false) le_rfl
     let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f (Z false) f.electrons))
     ∃ ρ : GroundCoefficientMixture I, ∀ e ∈ complexNullCone, ∀ j < p,
       ρ.axialMoment m ν false (Z false) (coulombGroundBasisFormOfBinding f (Z false) b) e j = 0) →
    (let f := nuclearFragment m ν true
     let b : FragmentBindingCondition f (Z true) f.electrons :=
       fragmentBindingCondition_of_le_charge f (Z true) le_rfl
     let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f (Z true) f.electrons))
     ∃ ρ : GroundCoefficientMixture I, ∀ e ∈ complexNullCone, ∀ j < q,
       ρ.axialMoment m ν true (Z true) (coulombGroundBasisFormOfBinding f (Z true) b) e j = 0) →
    let S := {y : AnchoredConfiguration m i | groundEnergy m y.val ≤ c}
    ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
        JoinedIn (nuclearEmbedding '' S) y z := by
  intro ν Z hStrict hLeft hRight
  obtain ⟨R, _, hAll⟩ := exists_groundEnergy_lt_fragmentThreshold_on_dispersion_layouts m ν Z
    (relabelNuclearCluster_nuclei_pos x ξ false) (relabelNuclearCluster_nuclei_pos x ξ true)
    hStrict p q hOrder hLeft hRight
  have hThreshold : fragmentThreshold (nuclearFragment m ν) Z m.electrons ≤ c :=
    (fragmentThreshold_relabel m (nuclearClusterLabel x) ξ Q m.electrons).le.trans hLevel
  apply exists_twoClusterBoundaryPatch_of_uniform_exterior x Q hQ ξ
  exact ⟨R, fun Y centres hR hShape => (hAll Y centres hR hShape).le.trans hThreshold⟩

end Isomerization
