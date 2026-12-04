import Isomerization.CoulombFormContinuity
import Isomerization.NuclearPaths
import Mathlib.Topology.Order.LocalExtr

namespace Isomerization

open Set Filter

/-- Equations (8)–(10) for the Coulomb quadratic-form energy, with all
nuclear labels and the two endpoint configurations fixed. -/
def conjecture12 : Prop :=
  ∀ (m : Molecule) (a b : Configuration m),
    IsLocalMin (groundEnergy m) a →
    IsLocalMin (groundEnergy m) b →
    max (groundEnergy m a) (groundEnergy m b) <
      mountainPass (groundEnergy m) a b →
    ∃ paths : ℕ → Path a b,
      Tendsto (fun n => pathHeight (groundEnergy m) (paths n))
        atTop (nhds (mountainPass (groundEnergy m) a b)) ∧
      ∃ R : ℝ, ∀ n t j, ‖(paths n t).val j‖ ≤ R

/-- The passage from a connection in the critical sublevel to the position
bound in equation (10). -/
theorem sequence_of_coulomb_sublevel_connection (m : Molecule)
    (a b : Configuration m)
    (hjoin : JoinedIn
      {q | groundEnergy m q ≤ mountainPass (groundEnergy m) a b} a b) :
    ∃ paths : ℕ → Path a b,
      Tendsto (fun n => pathHeight (groundEnergy m) (paths n))
        atTop (nhds (mountainPass (groundEnergy m) a b)) ∧
      ∃ R : ℝ, ∀ n t j, ‖(paths n t).val j‖ ≤ R := by
  obtain ⟨paths, htend, R, hR⟩ := bounded_minmax_sequence (groundEnergy_continuous m)
    (continuous_norm.comp (continuous_subtype_val :
      Continuous (fun q : Configuration m => q.val))) hjoin
  refine ⟨paths, htend, R, fun n t j => ?_⟩
  exact (norm_le_pi_norm (paths n t).val j).trans (hR n t)

/-- Closing the topological argument for the concrete anchored Coulomb
configuration space. The analytical boundary conditions are explicit. -/
theorem anchored_coulomb_path_of_boundary_conditions
    {m : Molecule} {i : Fin m.nuclei} {a b : AnchoredConfiguration m i}
    {energy : AnchoredConfiguration m i → ℝ}
    (energy_eq : energy = fun q => groundEnergy m q.val)
    {S : Set (AnchoredConfiguration m i)}
    (hS : S = {q | energy q ≤ mountainPass energy a b})
    [LocPathConnectedSpace S]
    (boundaryApprox : ∀ x ∈ compactifiedSublevel nuclearEmbedding energy
        (mountainPass energy a b), x ∉ range nuclearEmbedding →
        x ∈ closure (nuclearEmbedding '' S))
    (boundaryPatch : ∀ x ∈ compactifiedSublevel nuclearEmbedding energy
        (mountainPass energy a b), x ∉ range nuclearEmbedding →
        ∃ U : Set (NuclearCompactification m i), IsOpen U ∧ x ∈ U ∧
          ∀ y ∈ U ∩ (nuclearEmbedding '' S), ∀ z ∈ U ∩ (nuclearEmbedding '' S),
            JoinedIn (nuclearEmbedding '' S) y z) :
    ∃ p : Path a b, pathHeight energy p = mountainPass energy a b := by
  subst S
  letI : CompactSpace (NuclearCompactification m i) :=
    isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  have he' : Continuous energy := by
    rw [energy_eq]
    exact (groundEnergy_continuous m).comp continuous_subtype_val
  have hj := joinedIn_of_boundary_neighbourhoods (nuclearEmbedding_isOpenEmbedding m i)
    he' (anchoredConfiguration_joined i a b) boundaryApprox boundaryPatch
  obtain ⟨p, hp, _⟩ := attains_mountainPass he' hj
  exact ⟨p, hp⟩

end Isomerization
