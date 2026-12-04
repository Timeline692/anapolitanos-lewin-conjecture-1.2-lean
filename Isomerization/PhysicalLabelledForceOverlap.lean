import Isomerization.PhysicalLabelledOccupationMass
import Isomerization.PolynomialJetMoments

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace Isomerization

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The one-label interval and the two-label rectangle in configuration space. -/
def physicalSingleForceShifts (i : Fin n) (ℓ : ℝ) (e : Spatial) : Finset (Positions n) :=
  open Classical in {0, Pi.single i (ℓ • e)}

def physicalMixedForceShifts (i j : Fin n) (ℓ : ℝ) (e : Spatial) : Finset (Positions n) :=
  open Classical in {0, Pi.single i (ℓ • e), Pi.single j (ℓ • e),
    Pi.single i (ℓ • e) + Pi.single j (ℓ • e)}

theorem zero_mem_physicalSingleForceShifts (i : Fin n) (ℓ : ℝ) (e : Spatial) :
    0 ∈ physicalSingleForceShifts i ℓ e := by
  classical
  simp [physicalSingleForceShifts]

theorem zero_mem_physicalMixedForceShifts (i j : Fin n) (ℓ : ℝ) (e : Spatial) :
    0 ∈ physicalMixedForceShifts i j ℓ e := by
  classical
  simp [physicalMixedForceShifts]

private theorem sum_norm_insert_le (x : Positions n) (S : Finset (Positions n)) :
    open Classical in ∑ s ∈ insert x S, ‖s‖ ≤ ‖x‖ + ∑ s ∈ S, ‖s‖ := by
  classical
  by_cases hx : x ∈ S
  · rw [Finset.insert_eq_of_mem hx]
    exact le_add_of_nonneg_left (norm_nonneg _)
  · rw [Finset.sum_insert hx]

theorem physicalSingleForceShifts_sum_norm_le (i : Fin n) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (e : Spatial) (he : ‖e‖ = 1) : ∑ s ∈ physicalSingleForceShifts i ℓ e, ‖s‖ ≤ ℓ := by
  classical
  unfold physicalSingleForceShifts
  exact (sum_norm_insert_le _ _).trans (by simp [Pi.norm_single, norm_smul, abs_of_nonneg hℓ, he])

theorem physicalMixedForceShifts_sum_norm_le (i j : Fin n) (hij : i ≠ j) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (e : Spatial) (he : ‖e‖ = 1) : ∑ s ∈ physicalMixedForceShifts i j ℓ e, ‖s‖ ≤ 3 * ℓ := by
  classical
  let A : Positions n := Pi.single i (ℓ • e)
  let B : Positions n := Pi.single j (ℓ • e)
  have hA : ‖A‖ = ℓ := by simp [A, Pi.norm_single, norm_smul, abs_of_nonneg hℓ, he]
  have hB : ‖B‖ = ℓ := by simp [B, Pi.norm_single, norm_smul, abs_of_nonneg hℓ, he]
  have hAB : ‖A + B‖ ≤ ℓ := by
    apply (pi_norm_le_iff_of_nonneg hℓ).2
    intro k
    by_cases hi : k = i
    · subst k
      simp [A, B, Pi.single_eq_of_ne hij, norm_smul, abs_of_nonneg hℓ, he]
    by_cases hj : k = j
    · subst k
      simp [A, B, Pi.single_eq_of_ne hij.symm, norm_smul, abs_of_nonneg hℓ, he]
    simp [A, B, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, hℓ]
  change ∑ s ∈ insert 0 (insert A (insert B {A + B})), ‖s‖ ≤ _
  calc
    _ ≤ ‖(0 : Positions n)‖ + ∑ s ∈ insert A (insert B {A + B}), ‖s‖ := sum_norm_insert_le _ _
    _ ≤ ‖(0 : Positions n)‖ + (‖A‖ + ∑ s ∈ insert B {A + B}, ‖s‖) :=
      add_le_add_left (sum_norm_insert_le _ _) _
    _ ≤ ‖(0 : Positions n)‖ + (‖A‖ + (‖B‖ + ∑ s ∈ ({A + B} : Finset (Positions n)), ‖s‖)) :=
      add_le_add_left (add_le_add_left (sum_norm_insert_le _ _) _) _
    _ ≤ 3 * ℓ := by simp only [norm_zero, zero_add, hA, hB, Finset.sum_singleton]; linarith

/-- The common shift length in the two force cases, with the manuscript's constant. -/
def physicalForceShiftLength (p K : ℝ) : ℝ :=
  min 1 (p / (4 * (2 + Real.sqrt 2) * (K + 1)))

theorem physicalForceShiftLength_pos {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K) :
    0 < physicalForceShiftLength p K :=
  lt_min (by norm_num) (div_pos hp (by positivity))

private theorem physicalForceShiftLength_budget {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K) {s : ℝ}
    (hs : s ≤ 3 * physicalForceShiftLength p K) : 4 * (K + 1) * s ≤ p := by
  let C := 2 + Real.sqrt 2
  have hC : 3 ≤ C := by
    dsimp only [C]
    have h := Real.sqrt_sq_eq_abs (1 : ℝ)
    have hm := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ 2 by norm_num)
    rw [h, abs_one] at hm
    linarith
  have hD : 0 < 4 * C * (K + 1) := by dsimp only [C]; positivity
  have hℓ : 0 ≤ physicalForceShiftLength p K := (physicalForceShiftLength_pos hp hK).le
  have hFirst := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * (K + 1))
  have hSecond := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hℓ)
    (by positivity : 0 ≤ 4 * (K + 1))
  have hLast : physicalForceShiftLength p K * (4 * C * (K + 1)) ≤ p :=
    (le_div_iff₀ hD).mp (min_le_right _ _)
  calc
    4 * (K + 1) * s ≤ 4 * (K + 1) * (3 * physicalForceShiftLength p K) := hFirst
    _ ≤ 4 * (K + 1) * (C * physicalForceShiftLength p K) := hSecond
    _ = physicalForceShiftLength p K * (4 * C * (K + 1)) := by ring
    _ ≤ p := hLast

/-- From the actual ground-jet tail and a bound `G` on the graph norm, a
fixed shift length retains at least half the selected box mass in either case. -/
theorem exists_occupied_physical_force_overlap_of_jetTail [Nonempty ι] {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) :
    ∃ B : ℝ≥0, ∀ (G : ℝ) (c : ι → Spatial) (a b : ι) (u : sobolevGraphClosure n),
      closedMass u ≤ 1 → ‖u‖ ≤ G → δ ≤ closedMassOn (labelledOccupiedRegion L c a b) u →
      (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion (L / 2) c,
        ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal (δ / 2) →
      let p := δ / (2 * (Fintype.card ι : ℝ) ^ n)
      let K := Real.sqrt (2 * ((n : ℝ) + (B : ℝ) ^ 2)) * G
      let t := physicalForceShiftLength p K
      ∃ ℓ : Fin n → ι, (∃ i, ℓ i = a ∨ ℓ i = b) ∧ 0 < t ∧
        let f := fun x => labelledPhysicalOverlapCutoff L (c ∘ ℓ) x *
          spinMassAmplitude (fun s z => u.val (s, none) z) x
        (∀ (i : Fin n) (e : Spatial), ‖e‖ = 1 →
          p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalSingleForceShifts i t e)
            ⟨0, zero_mem_physicalSingleForceShifts i t e⟩ f x ^ 2) ∧
        (∀ (i j : Fin n), i ≠ j → ∀ e : Spatial, ‖e‖ = 1 →
          p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalMixedForceShifts i j t e)
            ⟨0, zero_mem_physicalMixedForceShifts i j t e⟩ f x ^ 2) := by
  obtain ⟨B, hB⟩ := exists_labelledPhysicalOverlap_sq_integral_ge_half (n := n) hL
  refine ⟨B, fun G c a b u hNorm hG hOcc hTail => ?_⟩
  intro p K t
  obtain ⟨ℓ, hOccℓ, hMass⟩ := exists_occupied_assignment_box_mass_of_jetTail hL.le hδ c a b u hOcc hTail
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hp : 0 < p := div_pos hδ (by positivity)
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans hG
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hG₀
  have ht : 0 < t := physicalForceShiftLength_pos hp hK
  refine ⟨ℓ, hOccℓ, ht, ?_⟩
  intro f
  have hBound (T : Finset (Positions n)) (hT : 0 ∈ T) (hShift : ∑ s ∈ T, ‖s‖ ≤ 3 * t) :
      p / 2 ≤ ∫ x, finiteTranslateOverlap T ⟨0, hT⟩ f x ^ 2 := by
    apply hB u (c ∘ ℓ) T hT p hNorm hMass
    have hComp : Real.sqrt (2 * ((n : ℝ) + (B : ℝ) ^ 2)) * ‖u‖ ≤ K :=
      mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hComp 1) (by norm_num))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
    exact physicalForceShiftLength_budget hp hK hShift
  exact ⟨fun i e he => hBound _ (zero_mem_physicalSingleForceShifts i t e)
    ((physicalSingleForceShifts_sum_norm_le i ht.le e he).trans (by linarith)),
    fun i j hij e he => hBound _ (zero_mem_physicalMixedForceShifts i j t e)
      (physicalMixedForceShifts_sum_norm_le i j hij ht.le e he)⟩

end Isomerization
