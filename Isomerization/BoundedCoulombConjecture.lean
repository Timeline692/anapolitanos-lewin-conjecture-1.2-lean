import Isomerization.BoundedMinimaxBoundaryCover
import Isomerization.Conjecture

open Set
open Filter

noncomputable section
namespace Isomerization

/-- The Coulomb boundary patch conditions give bounded minimizing paths
without a local connectedness hypothesis on the finite critical sublevel. -/
theorem coulomb_bounded_minmax_sequence_of_boundary_neighbourhoods
    (m : Molecule) (i : Fin m.nuclei) (a b : Configuration m) :
    let energy (q : AnchoredConfiguration m i) := groundEnergy m q.val
    let c := mountainPass energy (anchorConfiguration i a) (anchorConfiguration i b)
    (∀ x ∈ compactifiedSublevel nuclearEmbedding energy c, x ∉ range nuclearEmbedding →
      x ∈ closure (nuclearEmbedding '' {q | energy q ≤ c})) →
    (∀ x ∈ compactifiedSublevel nuclearEmbedding energy c, x ∉ range nuclearEmbedding →
      ∃ O : Set (NuclearCompactification m i), IsOpen O ∧ x ∈ O ∧
        ∀ y ∈ O ∩ (nuclearEmbedding '' {q | energy q ≤ c}),
          ∀ z ∈ O ∩ (nuclearEmbedding '' {q | energy q ≤ c}),
            JoinedIn (nuclearEmbedding '' {q | energy q ≤ c}) y z) →
    ∃ paths : ℕ → Path a b,
      Tendsto (fun n => pathHeight (groundEnergy m) (paths n))
        atTop (nhds (mountainPass (groundEnergy m) a b)) ∧
      ∃ R : ℝ, ∀ n t j, ‖(paths n t).val j‖ ≤ R := by
  intro energy c boundaryApprox boundaryPatch
  letI : CompactSpace (NuclearCompactification m i) :=
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have he : Continuous energy := (groundEnergy_continuous m).comp continuous_subtype_val
  obtain ⟨K, hCompact, hConnected, hLevel, haK, hbK⟩ :=
    compactConnectedIn_of_boundary_neighbourhoods_without_local_connectedness
      (nuclearEmbedding_isOpenEmbedding m i) he
      (anchoredConfiguration_joined i (anchorConfiguration i a) (anchorConfiguration i b))
      boundaryApprox boundaryPatch
  apply coulomb_bounded_minmax_sequence_of_anchored_compact_preconnected
    m i a b hCompact hConnected haK hbK
  simpa only [energy, mountainPass_anchorConfiguration] using hLevel

/-- Reducing the exact statement of Conjecture 1.2 to a compact connected
critical-level witness for molecules with at least one nuclear label. -/
theorem conjecture12_of_anchored_compact_critical_witnesses
    (witness : ∀ (m : Molecule) (i : Fin m.nuclei) (a b : Configuration m),
      IsLocalMin (groundEnergy m) a → IsLocalMin (groundEnergy m) b →
      max (groundEnergy m a) (groundEnergy m b) < mountainPass (groundEnergy m) a b →
      ∃ K : Set (AnchoredConfiguration m i), IsCompact K ∧ IsPreconnected K ∧
        anchorConfiguration i a ∈ K ∧ anchorConfiguration i b ∈ K ∧
        K ⊆ {q | groundEnergy m q.val ≤ mountainPass (groundEnergy m) a b}) :
    conjecture12 := by
  intro m a b ha hb hGap
  by_cases hN : 0 < m.nuclei
  · let i : Fin m.nuclei := ⟨0, hN⟩
    obtain ⟨K, hCompact, hConnected, haK, hbK, hLevel⟩ := witness m i a b ha hb hGap
    exact coulomb_bounded_minmax_sequence_of_anchored_compact_preconnected m i a b
      hCompact hConnected haK hbK hLevel
  · have hEq : a = b := by
      apply Subtype.ext
      funext i
      exact (hN (Nat.zero_lt_of_lt i.isLt)).elim
    subst b
    have hLevel : groundEnergy m a ≤ mountainPass (groundEnergy m) a a := by
      letI : Nonempty (Path a a) := ⟨Path.refl a⟩
      apply le_csInf (range_nonempty (f := fun p : Path a a => pathHeight (groundEnergy m) p))
      rintro _ ⟨p, rfl⟩
      exact pathHeight_ge_start (groundEnergy_continuous m) p
    exact sequence_of_coulomb_sublevel_connection m a a (JoinedIn.refl hLevel)

end Isomerization
