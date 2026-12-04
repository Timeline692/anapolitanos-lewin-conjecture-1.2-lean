import Isomerization.ExponentialExteriorTail
import Isomerization.FragmentTranslationKineticExterior

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section
namespace Isomerization

variable {ι : Type*} {n : ℕ}

/-- The summed electronic kinetic graph weight outside the rigid cores
is controlled by the exterior tail of the full weak first jet. -/
theorem closedFragmentTranslationKineticExteriorWeight_le_of_lintegral_bound
    (r : ℝ) (c : ι → Spatial) (u : sobolevGraphClosure n) {B : ℝ} (hB : 0 ≤ B)
    (hTail : (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion (r / 16) c,
      ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal B) :
    closedFragmentTranslationKineticExteriorWeight r c u ≤
      4 * (Fintype.card (Spins n) : ℝ) * (n : ℝ) * B := by
  have hEach (i : Fin n) (j : JetIndex n) :
      (∫ x in fragmentTranslationCoreExterior r c i, ‖u.val j x‖ ^ 2) ≤ B := by
    have hSub : fragmentTranslationCoreExterior r c i ⊆ multiClusterExteriorRegion (r / 16) c := by
      intro x hx
      exact ⟨i, fun a => by simpa only [show 2 * (r / 16) = r / 8 by ring] using hx a⟩
    apply (ENNReal.ofReal_le_ofReal_iff hB).1
    rw [ofReal_integral_eq_lintegral_ofReal (spinorL2_integrable_norm_sq (u.val j)).integrableOn
      (ae_of_all _ fun _ => sq_nonneg _)]
    exact (lintegral_mono_set hSub).trans
      ((Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ j)).trans hTail)
  have hPoint (s : Spins n) (i : Fin n) :
      (∫ x in fragmentTranslationCoreExterior r c i, fragmentTranslationKineticGraphWeight u s i x) ≤ 4 * B := by
    let S := fragmentTranslationCoreExterior r c i
    have hD (j : Fin 3) : IntegrableOn (fun x => ‖u.val (s, some (i, j)) x‖ ^ 2) S :=
      (spinorL2_integrable_norm_sq (u.val (s, some (i, j)))).integrableOn
    have hM : IntegrableOn (fun x => ‖u.val (s, none) x‖ ^ 2) S :=
      (spinorL2_integrable_norm_sq (u.val (s, none))).integrableOn
    unfold fragmentTranslationKineticGraphWeight
    rw [integral_add (integrable_finset_sum _ fun j _ => hD j) (hM.div_const 4),
      integral_finset_sum _ (fun j _ => hD j), integral_div]
    have hDsum : (∑ j : Fin 3, ∫ x in S, ‖u.val (s, some (i, j)) x‖ ^ 2) ≤ 3 * B := by
      calc
        _ ≤ ∑ _ : Fin 3, B := Finset.sum_le_sum fun j _ => hEach i (s, some (i, j))
        _ = 3 * B := by simp [nsmul_eq_mul]
    linarith [hEach i (s, none)]
  calc
    closedFragmentTranslationKineticExteriorWeight r c u ≤ ∑ _ : Spins n, ∑ _ : Fin n, 4 * B :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => hPoint s i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The normalized full molecular ground state's kinetic exterior graph
weight is exponentially small, uniformly on compact shapes and sufficiently
separated centres. -/
theorem uniform_ground_fragmentTranslationKineticExteriorWeight_le_exp_on_compact
    [Fintype ι] [Nonempty ι] (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L C : ℝ, 0 < a ∧ 0 < L ∧ 0 ≤ C ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ u : sobolevGraphClosure n,
      IsClosedFragmentGroundMinimizer m Y n u → ∀ r : ℝ,
      closedFragmentTranslationKineticExteriorWeight r c u ≤ C * Real.exp (-a * r) := by
  obtain ⟨a, L, M, ha, hL, hM, hTail⟩ :=
    uniform_ground_exponential_exterior_tail_on_compact m ν hn hnZ hK hne
  refine ⟨a / 4, L, 4 * (Fintype.card (Spins n) : ℝ) * (n : ℝ) * M,
    by positivity, hL, by positivity, fun Q hQ Y c hY hsep u hu r => ?_⟩
  have h := hTail Q hQ Y c hY hsep u hu (r / 16)
  rw [show -4 * a * (r / 16) = -(a / 4) * r by ring] at h
  exact (closedFragmentTranslationKineticExteriorWeight_le_of_lintegral_bound r c u
    (mul_nonneg (Real.exp_nonneg _) hM) h).trans_eq (by ring)

end Isomerization
