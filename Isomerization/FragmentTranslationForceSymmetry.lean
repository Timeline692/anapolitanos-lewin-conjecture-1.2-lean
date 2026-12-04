import Isomerization.FragmentTranslationPhysicalCoulombForce

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- Simultaneous reindexing of the electronic coordinates preserves the
actual Coulomb force. We differentiate the permutation-invariant potential
on the same noncolliding neighborhood in both coordinate orderings. -/
theorem exists_fragmentTranslationPhysicalCoulombForce_permute :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial),
      (∑ a, ‖y a‖) < r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) (p : Equiv.Perm (Fin m.electrons))
        (x : Positions m.electrons),
        fragmentTranslationPhysicalCoulombForce m Y r c y h (x ∘ p) =
          fragmentTranslationPhysicalCoulombForce m Y r c y h x := by
  obtain ⟨C, hC, hBounds⟩ := exists_fragmentTranslationInvDistance_affineLine_kernel_bounds (A := ι)
  refine ⟨C, hC, ?_⟩
  intro r hr c y h hy m Y p x
  let U := fragmentTranslationAffineLineDomain r C y h
  have hU : IsOpen U := isOpen_fragmentTranslationAffineLineDomain r C y h
  have h₀ : (0 : ℝ) ∈ U := by
    simpa only [U, fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero] using hy
  let F (x : Positions m.electrons) (t : ℝ) := fragmentTranslationCoulombPotential m Y r c (y + t • h) x
  have hD (x : Positions m.electrons) :
      HasDerivAt (F x) (fragmentTranslationPhysicalCoulombForce m Y r c y h x) 0 := by
    have hEq : F x = fun t =>
        ∑ i : Fin m.nuclei ⊕ Fin m.electrons, ∑ j : Fin m.nuclei ⊕ Fin m.electrons,
          moleculeCoulombPairCharge m m.electrons i j *
            fragmentTranslationInvDistance r c (y + t • h) (moleculeCoulombPosition m Y i x)
              (moleculeCoulombPosition m Y j x) :=
      funext fun t => fragmentTranslationCoulombPotential_eq_labelled_sum m Y r c (y + t • h) x
    rw [hEq]
    apply HasDerivAt.fun_sum (u := Finset.univ)
    intro i _
    apply HasDerivAt.fun_sum (u := Finset.univ)
    intro j _
    let z := moleculeCoulombPosition m Y i x
    let w := moleculeCoulombPosition m Y j x
    have hSep := (hBounds r hr c y h hy.le z w).1
    have hNZ : z = w ∨ fragmentTranslationPairSeparation r c (y + (0 : ℝ) • h) z w ≠ 0 := by
      simpa only [zero_smul, add_zero] using hSep
    simpa only [zero_smul, add_zero] using
      (hasDerivAt_fragmentTranslationInvDistance_affineLine r c y h z w 0 hNZ).1.const_mul
        (moleculeCoulombPairCharge m m.electrons i j)
  have hEq : F (x ∘ p) =ᶠ[𝓝 0] F x := by
    have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ U := hU.mem_nhds h₀
    filter_upwards [hNear] with t ht
    let q := y + t • h
    have hq : (∑ a, ‖q a‖) < r / (2 * C) := ht
    have hF : Function.Injective (fragmentTranslationMap r c q) := by
      intro z w he
      rcases (hBounds r hr c q h hq.le z w).1 with h | h
      · exact h
      · change fragmentTranslationMap r c q z - fragmentTranslationMap r c q w ≠ 0 at h
        exact (h (sub_eq_zero.mpr he)).elim
    let Z := fragmentTranslationImageConfiguration r c q Y hF
    have hX : fragmentTranslationPositions r c q (x ∘ p) =
        fragmentTranslationPositions r c q x ∘ p := rfl
    have hPot (z : Positions m.electrons) :
        potential m Z z = repulsionSum (fun a => (m.charge a : ℝ)) Z.val +
          electronicPotential m Z z := by
      change repulsionSum (fun a => (m.charge a : ℝ)) Z.val + repulsionSum (fun _ => 1) z -
            (∑ i, ∑ a, (m.charge a : ℝ) * invDistance (z i) (Z.val a)) =
        repulsionSum (fun a => (m.charge a : ℝ)) Z.val +
          (repulsionSum (fun _ => 1) z - (∑ i, ∑ a, (m.charge a : ℝ) * invDistance (z i) (Z.val a)))
      ring
    change fragmentTranslationCoulombPotential m Y r c q (x ∘ p) =
      fragmentTranslationCoulombPotential m Y r c q x
    rw [← potential_fragmentTranslationImageConfiguration Y r c q hF,
      ← potential_fragmentTranslationImageConfiguration Y r c q hF, hX]
    change potential m Z (fragmentTranslationPositions r c q x ∘ p) =
      potential m Z (fragmentTranslationPositions r c q x)
    rw [hPot (fragmentTranslationPositions r c q x ∘ p), hPot (fragmentTranslationPositions r c q x),
      electronicPotential_permute]
  rw [← (hD (x ∘ p)).deriv, ← (hD x).deriv, hEq.deriv_eq]

end Isomerization
