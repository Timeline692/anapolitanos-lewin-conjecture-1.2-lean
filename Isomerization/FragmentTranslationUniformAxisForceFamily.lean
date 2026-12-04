import Isomerization.FragmentTranslationAxisMixedForceUniform
import Isomerization.PhysicalVaryingOverlapClosedGraph
import Isomerization.FragmentTranslationRayleighDefect

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform graph and defect bounds for Cartesian witnesses in designated
form subspaces. Each subspace contains the supported cutoff graph and the
reference state. -/
theorem exists_uniform_cartesian_centered_polarized_force_of_labelled_radial_overlaps_in_submodule
    {I : Type*} (m : Molecule) {L G : ℝ} (hL : 0 < L) (hG₀ : 0 ≤ G)
    (Ω : I → Set (Positions m.electrons)) (T : I → Finset (Positions m.electrons))
    (hT : ∀ j, (T j).Nonempty) (N : ℕ) (hN : ∀ j, (T j).card ≤ N)
    (σ : I → Positions m.electrons → ℝ) (hσ : ∀ j x, |σ j x| ≤ 1)
    (ce : I → Positions m.electrons)
    (hSupp : ∀ j (q : Equiv.Perm (Fin m.electrons)) x,
      labelledPhysicalOverlapCutoff L (ce j) (x ∘ q) ≠ 0 → x ∈ Ω j)
    (u : I → sobolevGraphClosure m.electrons) (hG : ∀ j, ‖u j‖ ≤ G)
    (V : I → Submodule ℂ (sobolevGraphClosure m.electrons))
    (hV : ∀ j, closedDirichletFormDomain (Ω j) ≤ V j) (huV : ∀ j, u j ∈ V j) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ j, ∀ (Y : Configuration m) (r : ℝ), 0 < r →
      ∀ (c : ι → Spatial) (a : ι) (e : Spatial), ‖e‖ = 1 →
      IsClosed (Ω j) → closedMass (u j) = 1 →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      (∀ x ∈ Ω j, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8) →
      (∑ s ∈ T j, σ j s = 0) → ∀ β > 0,
      let b := spinMassAmplitude (fun s x => (u j).val (s, none) x)
      let d := finiteTranslateOverlap (T j) (hT j) (fun x => labelledPhysicalOverlapCutoff L (ce j) x * b x)
      β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) (T j) (σ j) d →
      ∃ k : Fin 3, ∃ w ∈ V j,
        ‖w‖ ≤ B ∧ (closedMassPair m.electrons (u j) w).re = 0 ∧
        closedFragmentTranslationEnergyExpectation m Y r c 0 w - closedMass w * groundEnergy m Y ≤ D ∧
        β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
          (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) (u j) w) 0| := by
  obtain ⟨B₀, hTrial⟩ := exists_varyingPhysicalOverlapAveragePower_closedDirichletFormDomain
    hL Ω T hT N hN σ hσ ce hSupp u hG 1 one_ne_zero
  let B := max 0 B₀ + (N : ℝ) * G
  have hB : 0 ≤ B := add_nonneg (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) hG₀)
  obtain ⟨D, hD, hDefect⟩ :=
    exists_closedFragmentTranslationEnergyExpectation_zero_defect_bound (ι := ι) m hB
  refine ⟨B, D, hB, hD, ?_⟩
  intro j Y r hr c a e he hΩ hu hSep hRigid hCancel β hβ b d hRadial
  let θ := labelledPhysicalOverlapCutoff L (ce j)
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∃ v : sobolevGraphClosure m.electrons, ‖v‖ ≤ B₀ ∧
        ∀ s : Spins m.electrons, (v.val (s, none) : Positions m.electrons → ℂ) =ᵐ[volume]
          fun x => permutationAverageMultiplier (labelledRegularizedOverlapMultiplier (T j) (σ j) b d ε) x •
            (u j).val (s, none) x := by
    obtain ⟨v, _, hV, hMass⟩ := hTrial j ε hε
    exact ⟨v, hV, fun s => by simpa only [pow_one] using hMass s⟩
  obtain ⟨k, w, hwV, hW, hOrth, hForce⟩ :=
    exists_bounded_cartesian_centered_polarized_force_ge_of_radial_overlap_in_submodule
      m Y r hr c a e he (Ω j) (u j) (T j) (hT j) (σ j) θ hΩ hu hSep hRigid
      (contDiff_labelledPhysicalOverlapCutoff L (ce j)) (hasCompactSupport_labelledPhysicalOverlapCutoff hL (ce j))
      (fun x => (labelledPhysicalOverlapCutoff_unit_interval L (ce j) x).1)
      (fun x => (labelledPhysicalOverlapCutoff_unit_interval L (ce j) x).2)
      (hSupp j) hCancel (V j) (hV j) (huV j) B₀ β hβ hUniform hRadial
  have hSigns : (∑ s ∈ T j, |σ j s|) ≤ (N : ℝ) := calc
    _ ≤ ∑ _s ∈ T j, (1 : ℝ) := Finset.sum_le_sum fun s _ => hσ j s
    _ = ((T j).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hN j
  have hwB : ‖w‖ ≤ B :=
    hW.trans (add_le_add (le_max_right _ _) (mul_le_mul hSigns (hG j) (norm_nonneg _) (Nat.cast_nonneg _)))
  exact ⟨k, w, hwV, hwB, hOrth, hDefect Y r c w hwB, hForce⟩

/-- A family of physical labelled overlaps with bounded reference graphs
and shift count has Cartesian force witnesses of bounded graph and energy defect. -/
theorem exists_uniform_cartesian_centered_polarized_force_of_labelled_radial_overlaps
    {I : Type*} (m : Molecule) {L G : ℝ} (hL : 0 < L) (hG₀ : 0 ≤ G)
    (Ω : I → Set (Positions m.electrons)) (T : I → Finset (Positions m.electrons))
    (hT : ∀ j, (T j).Nonempty) (N : ℕ) (hN : ∀ j, (T j).card ≤ N)
    (σ : I → Positions m.electrons → ℝ) (hσ : ∀ j x, |σ j x| ≤ 1)
    (ce : I → Positions m.electrons)
    (hSupp : ∀ j (q : Equiv.Perm (Fin m.electrons)) x,
      labelledPhysicalOverlapCutoff L (ce j) (x ∘ q) ≠ 0 → x ∈ Ω j)
    (u : I → sobolevGraphClosure m.electrons) (hG : ∀ j, ‖u j‖ ≤ G) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ j, ∀ (Y : Configuration m) (r : ℝ), 0 < r →
      ∀ (c : ι → Spatial) (a : ι) (e : Spatial), ‖e‖ = 1 →
      IsClosed (Ω j) → closedMass (u j) = 1 →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      (∀ x ∈ Ω j, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8) →
      (∑ s ∈ T j, σ j s = 0) → ∀ β > 0,
      let b := spinMassAmplitude (fun s x => (u j).val (s, none) x)
      let d := finiteTranslateOverlap (T j) (hT j) (fun x => labelledPhysicalOverlapCutoff L (ce j) x * b x)
      β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) (T j) (σ j) d →
      ∃ k : Fin 3, ∃ w : sobolevGraphClosure m.electrons,
        ‖w‖ ≤ B ∧ (closedMassPair m.electrons (u j) w).re = 0 ∧
        closedFragmentTranslationEnergyExpectation m Y r c 0 w - closedMass w * groundEnergy m Y ≤ D ∧
        β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
          (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) (u j) w) 0| := by
  obtain ⟨B, D, hB, hD, hAll⟩ :=
    exists_uniform_cartesian_centered_polarized_force_of_labelled_radial_overlaps_in_submodule
      (ι := ι) m hL hG₀ Ω T hT N hN σ hσ ce hSupp u hG (fun _ => ⊤) (fun _ => le_top)
      (fun _ => Submodule.mem_top)
  refine ⟨B, D, hB, hD, ?_⟩
  intro j Y r hr c a e he hΩ hu hSep hRigid hCancel β hβ b d hRadial
  obtain ⟨k, w, _, hw⟩ := hAll j Y r hr c a e he hΩ hu hSep hRigid hCancel β hβ hRadial
  exact ⟨k, w, hw⟩

end Isomerization
