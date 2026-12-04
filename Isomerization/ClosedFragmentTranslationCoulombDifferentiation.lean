import Isomerization.FragmentTranslationCoulombDifferentiation

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {A : Type*} [Fintype A]

/-- Actual labelled points of the combined nuclear and electronic list. -/
def moleculeCoulombPosition (m : Molecule) (Y : Configuration m) {n : ℕ}
    (i : Fin m.nuclei ⊕ Fin n) (x : Positions n) : Spatial :=
  i.elim Y.val x

/-- Each reference pair in the complete charge list has an integrable
inverse-distance weight on the closed fermionic form domain. -/
theorem closedCoulomb_pair_integrable (m : Molecule) (Y : Configuration m) {n : ℕ}
    (u : sobolevGraphClosure n) (s : Spins n) (i j : Fin m.nuclei ⊕ Fin n) :
    Integrable (fun x => invDistance (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x) *
      ‖u.val (s, none) x‖ ^ 2) := by
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      exact (spinorL2_integrable_norm_sq (u.val (s, none))).const_mul (invDistance (Y.val a) (Y.val b))
    | inr b =>
      simpa only [moleculeCoulombPosition, Sum.elim_inl, Sum.elim_inr, invDistance,
        dist_comm (Y.val a)] using closedCoulomb_electronNucleus_integrable u s b (Y.val a)
  | inr a =>
    cases j with
    | inl b => exact closedCoulomb_electronNucleus_integrable u s a (Y.val b)
    | inr b => exact closedCoulomb_electronElectron_integrable u s a b

/-- Exact first and second integral derivatives for every nuclear-nuclear,
electron-nuclear or electron-electron term of a closed form-domain state. -/
theorem exists_closedCoulomb_pair_integral_derivatives :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : A → Spatial),
      (∑ a, ‖y a‖) ≤ r / (2 * C) →
      ∀ (m : Molecule) (Y : Configuration m) {n : ℕ}
        (u : sobolevGraphClosure n) (s : Spins n) (i j : Fin m.nuclei ⊕ Fin n),
      let w (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
      let p := moleculeCoulombPosition m Y i
      let q := moleculeCoulombPosition m Y j
      let E (t : ℝ) := ∫ x, fragmentTranslationInvDistance r c (fun a => t • y a) (p x) (q x) * w x
      let E₁ (t : ℝ) := ∫ x, fragmentTranslationPairFirst r c y t (p x) (q x) * w x
      let E₂ (t : ℝ) := ∫ x, fragmentTranslationPairSecond r c y t (p x) (q x) * w x
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt E (E₁ t) t ∧ HasDerivAt E₁ (E₂ t) t ∧
        iteratedDeriv 2 E t = E₂ t := by
  obtain ⟨C, hC, hAll⟩ := exists_fragmentTranslationPair_integral_derivatives (A := A)
  refine ⟨C, hC, fun r hr c y hy m Y n u s i j => ?_⟩
  dsimp only
  have hPos (k : Fin m.nuclei ⊕ Fin n) : Measurable (moleculeCoulombPosition m Y k) := by
    cases k
    · exact measurable_const
    · exact measurable_pi_apply _
  let w (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  have hw : AEStronglyMeasurable w :=
    ((Lp.aestronglyMeasurable (u.val (s, none))).norm.pow 2)
  have hRef : Integrable (fun x => invDistance (moleculeCoulombPosition m Y i x)
      (moleculeCoulombPosition m Y j x) * ‖w x‖) := by
    refine (closedCoulomb_pair_integrable m Y u s i j).congr (Eventually.of_forall fun x => ?_)
    change invDistance _ _ * w x = invDistance _ _ * ‖w x‖
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hPair := hAll r hr c y hy (hPos i) (hPos j) hw hRef
  intro t ht
  refine ⟨(hPair t ht).1, (hPair t ht).2, ?_⟩
  have hEq : deriv (fun s' => ∫ x, fragmentTranslationInvDistance r c (fun a => s' • y a)
      (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x) * w x) =ᶠ[𝓝 t]
      fun s' => ∫ x, fragmentTranslationPairFirst r c y s'
        (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x) * w x := by
    have hNear : ∀ᶠ s' in 𝓝 t, s' ∈ Ioo (-1 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
    exact hNear.mono fun s' hs => (hPair s' hs).1.deriv
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hEq.deriv_eq]
  exact (hPair t ht).2.deriv

end Isomerization
