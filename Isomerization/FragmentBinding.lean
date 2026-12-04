import Isomerization.BallLocalization
import Isomerization.LocalizationGap

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

/-- The lower bound on the localized form in a ball partition sector. -/
def FragmentBallSectorLowerBound (m : Molecule) (Y : Configuration m) (n : ℕ) (B : ℝ) : Prop :=
  ∀ {R : ℝ}, 0 < R → B < R → (∀ a, ‖Y.val a‖ ≤ B) →
    ∀ (ψ : FermionFormCore n) (label : Fin n → Bool),
      let S := Finset.univ.filter (fun i => label i = false)
      let v := localizeSpinor (electronProductPartition (ballPartition R 0) label) ψ.val
      (fragmentGroundEnergy m Y S.card - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) * mass v ≤
        unnormalizedFragmentEnergyForm m Y n v

/-- Attachment of a supported exterior electron improves the variational
energy by an amount bounded below by a positive inverse-radius term. -/
def FragmentExteriorAttachment (m : Molecule) (Y : Configuration m) (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {L : ℝ}, 0 ≤ L → (∀ a, ‖Y.val a‖ ≤ L) →
    ∀ (ψ : Spinor n), testState ψ →
      (∀ s x, ψ s x ≠ 0 → ∀ i, ‖x i‖ ≤ L) →
      fragmentGroundEnergy m Y (n + 1) ≤ fragmentEnergyForm m Y n ψ - c / (L + 1)

private theorem finite_binding_gap (E : ℝ) (F : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, E < F j) : ∃ g : ℝ, 0 < g ∧ ∀ j < n, E + 2 * g ≤ F j := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ n ih =>
    obtain ⟨g, hg, hgap⟩ := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hn := h n (Nat.lt_succ_self n)
    let g' := min g ((F n - E) / 2)
    refine ⟨g', lt_min hg (by linarith), fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn | hEq
    · have hle : g' ≤ g := min_le_left _ _
      linarith only [hle, hgap j hjn]
    · subst j
      have hle : g' ≤ (F n - E) / 2 := min_le_right _ _
      linarith only [hle]

private theorem card_inside_lt_of_ne {n : ℕ} {label : Fin n → Bool}
    (h : label ≠ fun _ => false) :
    (Finset.univ.filter (fun i => label i = false)).card < n := by
  have hs : Finset.univ.filter (fun i => label i = false) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro he
    apply h
    funext i
    have hi : i ∈ Finset.univ.filter (fun j => label j = false) := he.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hs

/-- A gap to every lower occupation gives compactly localized near-minimizers
with a quadratic inverse-radius energy error. -/
theorem exists_ball_supported_fragment_trial_of_gap (m : Molecule) (Y : Configuration m)
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hY : ∀ a, ‖Y.val a‖ ≤ B)
    (hlower : ∀ j < n, fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y j)
    (hsector : FragmentBallSectorLowerBound m Y n B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ {R : ℝ}, R₀ ≤ R →
      ∃ v : Spinor n, testState v ∧ (∀ s x, v s x ≠ 0 → ∀ i, ‖x i‖ ≤ 2 * R) ∧
        fragmentEnergyForm m Y n v ≤ fragmentGroundEnergy m Y n + K / R ^ 2 := by
  obtain ⟨g, hg, hgap⟩ := finite_binding_gap (fragmentGroundEnergy m Y n)
    (fragmentGroundEnergy m Y) n hlower
  obtain ⟨C, hC, hCerr⟩ := ballProductLocalization_error_le (n := n)
  let A : ℝ := (n : ℝ) * (m.electrons : ℝ)
  let H : ℝ := 1 + (n : ℝ) * C
  let R₀ := B + A / g + 2 * H / g + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hAg : 0 ≤ A / g := div_nonneg hA hg.le
  have hHg : 0 ≤ 2 * H / g := div_nonneg (mul_nonneg zero_le_two hH) hg.le
  have hR₀ : 1 ≤ R₀ := by dsimp [R₀]; linarith only [hB, hAg, hHg]
  refine ⟨2 * H, by positivity, R₀, hR₀, fun {R} hRlarge => ?_⟩
  have hR1 : 1 ≤ R := hR₀.trans hRlarge
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hBR : B < R := by dsimp [R₀] at hRlarge; linarith only [hAg, hHg, hRlarge]
  have hRadial : A / (R - B) ≤ g := by
    apply (div_le_iff₀ (sub_pos.mpr hBR)).mpr
    have hratio : A / g ≤ R - B := by dsimp [R₀] at hRlarge; linarith only [hHg, hRlarge]
    simpa only [mul_comm] using (div_le_iff₀ hg).mp hratio
  have hSq : R ≤ R ^ 2 := by
    nlinarith only [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have hsmall : H / R ^ 2 < g / 2 := by
    have hr : 2 * H / g < R := by dsimp [R₀] at hRlarge; linarith only [hB, hAg, hRlarge]
    have hh := (div_lt_iff₀ hg).mp (hr.trans_le hSq)
    exact (div_lt_iff₀ (sq_pos_of_pos hR)).mpr (by linarith only [hh])
  obtain ⟨ψ, hψ, htrial⟩ := exists_trial_near_fragmentGroundEnergy m Y n
    (div_pos zero_lt_one (sq_pos_of_pos hR))
  let u : FermionFormCore n := ⟨ψ, hψ.1, hψ.2.1⟩
  let χ : (Fin n → Bool) → Positions n → ℝ := electronProductPartition (ballPartition R 0)
  let inside : Fin n → Bool := fun _ => false
  have hχ (a : Fin n → Bool) : ContDiff ℝ ∞ (χ a) :=
    electronProductPartition_smooth _ (ballPartition_smooth R 0) a
  have hpart (x : Positions n) : ∑ a, χ a x ^ 2 = 1 :=
    electronProductPartition_square_sum _ (ballPartition_square_sum R 0) x
  have herr : localizationKineticError χ ψ ≤ ((n : ℝ) * C) / R ^ 2 := by
    have h := hCerr hR (0 : Spatial) ψ hψ.2.1
    rwa [hψ.2.2, mul_one, ← mul_div_assoc] at h
  have hout (a : Fin n → Bool) (ha : a ≠ inside) :
      (fragmentGroundEnergy m Y n + g) * mass (localizeSpinor (χ a) ψ) ≤
        unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ a) ψ) := by
    let S := Finset.univ.filter (fun i => a i = false)
    let v := localizeSpinor (χ a) ψ
    have hs : S.card < n := card_inside_lt_of_ne ha
    have hmass : 0 ≤ mass v := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    have hh := hsector hR hBR hY u a
    change (fragmentGroundEnergy m Y S.card - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) *
      mass v ≤ unnormalizedFragmentEnergyForm m Y n v at hh
    refine (mul_le_mul_of_nonneg_right ?_ hmass).trans hh
    have hcost : (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) ≤ g := by
      simpa only [A, div_eq_mul_inv, mul_assoc] using hRadial
    linarith only [hgap S.card hs, hcost]
  have hsum : 1 / R ^ 2 + ((n : ℝ) * C) / R ^ 2 < g / 2 := by
    rw [← add_div]
    exact hsmall
  obtain ⟨_, v, hv, hzero, henergy⟩ := exists_normalized_inside_localization m Y χ inside
    hχ hpart ψ hψ htrial.le herr hsum (ballProductLocalization_all_inside_antisymmetric 0 hψ.1)
    hout
  refine ⟨v, hv, ?_, ?_⟩
  · intro s x hvx i
    have hx : localizeSpinor (χ inside) ψ s x ≠ 0 := fun hz => hvx (hzero s x hz)
    simpa using ((ballProductLocalization_support hR 0 inside ψ s x hx i).1 rfl).le
  · convert henergy using 1
    rw [← add_div]
    dsimp [H]
    ring

/-- The inverse-radius attachment gain beats the quadratic localization
error at a sufficiently large radius. -/
theorem fragmentGroundEnergy_succ_lt_of_sector_and_attachment (m : Molecule)
    (Y : Configuration m) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hY : ∀ a, ‖Y.val a‖ ≤ B)
    (hlower : ∀ j < n, fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y j)
    (hsector : FragmentBallSectorLowerBound m Y n B) (hattach : FragmentExteriorAttachment m Y n) :
    fragmentGroundEnergy m Y (n + 1) < fragmentGroundEnergy m Y n := by
  obtain ⟨K, hK, R₀, hR₀, htrial⟩ := exists_ball_supported_fragment_trial_of_gap m Y n hB hY
    hlower hsector
  obtain ⟨c, hc, hAttach⟩ := hattach
  let R := max (max R₀ B) (3 * K / c + 1)
  have hRlarge : R₀ ≤ R := (le_max_left R₀ B).trans (le_max_left _ _)
  have hBR : B ≤ R := (le_max_right R₀ B).trans (le_max_left _ _)
  have hR1 : 1 ≤ R := hR₀.trans hRlarge
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hRsmall : 3 * K / c < R :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
  have hwin : K / R ^ 2 < c / (2 * R + 1) := by
    have hden : 0 < 2 * R + 1 := by positivity
    apply (div_lt_div_iff₀ (sq_pos_of_pos hR) hden).mpr
    have hmul : 3 * K < c * R := by
      simpa only [mul_comm] using (div_lt_iff₀ hc).mp hRsmall
    calc
      _ ≤ K * (3 * R) := mul_le_mul_of_nonneg_left (by linarith only [hR1]) hK
      _ = (3 * K) * R := by ring
      _ < (c * R) * R := mul_lt_mul_of_pos_right hmul hR
      _ = _ := by ring
  obtain ⟨v, hv, hsupp, hvE⟩ := htrial hRlarge
  have hYn (a : Fin m.nuclei) : ‖Y.val a‖ ≤ 2 * R := (hY a).trans (by linarith only [hBR, hR])
  have h := hAttach (show 0 ≤ 2 * R by positivity) hYn v hv hsupp
  linarith only [h, hvE, hwin]

/-- Successive attachments give strict binding below any lower
occupation, up to neutral occupation. -/
theorem fragmentGroundEnergy_strictAntiMono_of_sector_and_attachment (m : Molecule)
    (Y : Configuration m) {B : ℝ} (hB : 0 ≤ B) (hY : ∀ a, ‖Y.val a‖ ≤ B)
    (hsector : ∀ n < m.electrons, FragmentBallSectorLowerBound m Y n B)
    (hattach : ∀ n < m.electrons, FragmentExteriorAttachment m Y n) :
    ∀ k l, k < l → l ≤ m.electrons → fragmentGroundEnergy m Y l < fragmentGroundEnergy m Y k := by
  intro k l
  induction l using Nat.strong_induction_on generalizing k with
  | h l ih =>
    cases l with
    | zero => exact fun h => (Nat.not_lt_zero k h).elim
    | succ n =>
      intro hkl hl
      have hn : n < m.electrons := lt_of_lt_of_le (Nat.lt_succ_self n) hl
      have hlower (j : ℕ) (hj : j < n) :
          fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y j :=
        ih n (Nat.lt_succ_self n) j hj hn.le
      have hstep := fragmentGroundEnergy_succ_lt_of_sector_and_attachment m Y n hB hY
        hlower (hsector n hn) (hattach n hn)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkl) with hkn | rfl
      · exact hstep.trans (hlower k hkn)
      · exact hstep

end Isomerization
