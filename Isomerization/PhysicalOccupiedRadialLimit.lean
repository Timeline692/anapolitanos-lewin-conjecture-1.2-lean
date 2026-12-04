import Isomerization.FragmentTranslationLabelledAxisForce

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a genuinely occupied labelled box, choose one physical finite
difference with uniformly bounded coefficients and the inverse-fourth
signed radial lower bound. This retains the shifts for the uniform
form-domain estimate. -/
theorem exists_physical_occupied_radial_limit
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (η : Fin m.electrons → ι)
    {r L ℓ H p : ℝ} (hr : 1 ≤ r) (hL : 0 < L) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hH : 0 ≤ H) (hp : 0 < p) (c : ι → Spatial)
    (a b : ι) (hab : a ≠ b) (e : Spatial) (he : ‖e‖ = 1) (hcentres : c a - c b = r • e)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hScaleMixed : 4 * L + 3 * ℓ ≤ r / 100) (hScaleEmpty : H + 2 * L + 2 * ℓ ≤ r / 100)
    (hNucA : ∃ j, ν j = a) (hNucB : ∃ j, ν j = b)
    (hNucBound : ∀ j, dist (Y.val j) (c (ν j)) ≤ H)
    (hOccupied : ∃ i, η i = a ∨ η i = b)
    (u : sobolevGraphClosure m.electrons) :
    let f := fun x => labelledPhysicalOverlapCutoff L (c ∘ η) x *
      spinMassAmplitude (fun s z => u.val (s, none) z) x
    (∀ (i : Fin m.electrons) (v : Spatial), ‖v‖ = 1 →
      p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalSingleForceShifts i ℓ v)
        ⟨0, zero_mem_physicalSingleForceShifts i ℓ v⟩ f x ^ 2) →
    (∀ (i j : Fin m.electrons), i ≠ j → ∀ (v : Spatial), ‖v‖ = 1 →
      p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalMixedForceShifts i j ℓ v)
        ⟨0, zero_mem_physicalMixedForceShifts i j ℓ v⟩ f x ^ 2) →
    ∃ (q : ι) (v : Spatial) (T : Finset (Positions m.electrons)) (hT : T.Nonempty)
      (σ : Positions m.electrons → ℝ),
      ‖v‖ = 1 ∧ T.card ≤ 4 ∧ (∀ z, |σ z| ≤ 1) ∧ (∑ s ∈ T, σ s = 0) ∧
      (p / 2 * ℓ ^ 2) / r ^ 4 ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c
        (Pi.single q v) T σ (finiteTranslateOverlap T hT f) := by
  intro f hSingle hMixed
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hInv : (r ^ (4 : ℕ))⁻¹ = r ^ (-4 : ℤ) := by simp only [zpow_neg, zpow_ofNat]
  have hNuc (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ r / 8 := by
    have h := hNucBound j
    linarith only [h, hScaleEmpty, hL, hℓ, hr₀]
  have hWeights (Z : ℝ) (hZ : 1 ≤ Z) :
      (p / 2 * ℓ ^ 2) / r ^ 4 ≤ (p / 2) * Z * ℓ * r ^ (-3 : ℤ) := by
    rw [div_eq_mul_inv, hInv]
    have hℓZ : ℓ ^ 2 ≤ Z * ℓ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hℓ₁.trans hZ) hℓ.le
    have hExp : r ^ (-4 : ℤ) ≤ r ^ (-3 : ℤ) := zpow_le_zpow_right₀ hr (by norm_num)
    calc
      _ ≤ (p / 2) * (Z * ℓ) * r ^ (-3 : ℤ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hℓZ (by positivity)) hExp (by positivity) (by positivity)
      _ = _ := by ring
  have hEmptyCase (s t : ι) (v : Spatial) (hv : ‖v‖ = 1) (hct : c s - c t = r • v)
      (i : Fin m.electrons) (hi : η i = t) (hEmpty : ∀ j, η j ≠ s) (hExists : ∃ j, ν j = s) :
      ∃ (q : ι) (v : Spatial) (T : Finset (Positions m.electrons)) (hT : T.Nonempty)
        (σ : Positions m.electrons → ℝ),
        ‖v‖ = 1 ∧ T.card ≤ 4 ∧ (∀ z, |σ z| ≤ 1) ∧ (∑ u ∈ T, σ u = 0) ∧
        (p / 2 * ℓ ^ 2) / r ^ 4 ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c
          (Pi.single q v) T σ (finiteTranslateOverlap T hT f) := by
    let A : Positions m.electrons := Pi.single i (ℓ • v)
    let T := electronFirstForceShifts A
    have hT : T.Nonempty := ⟨0, zero_mem_physicalSingleForceShifts i ℓ v⟩
    have hCard : T.card ≤ 4 := (Finset.card_le_two (a := (0 : Positions m.electrons)) (b := A)).trans (by decide)
    have hAbs (z : Positions m.electrons) : |electronFirstForceSigns z| ≤ 1 := by
      unfold electronFirstForceSigns
      split_ifs <;> norm_num
    have hvℓ : ℓ • v ≠ 0 := smul_ne_zero hℓ.ne' (fun h => by simp [h] at hv)
    have hA : A ≠ 0 := fun h => hvℓ (by simpa only [A, Pi.single_eq_same, Pi.zero_apply] using congrFun h i)
    have hDir : (fun j : ι => if j = s then v else 0) = Pi.single s v := by
      funext j
      by_cases hj : j = s
      · subst j
        simp
      · simp [hj]
    have hForce := fragmentTranslationPhysicalCoulombForce_empty_overlap_integral_lower m Y ν η
      hr₀ hℓ hL hH c hSep s t v hv hct i hi hEmpty hNuc
      (fun j hj => by simpa only [hj] using hNucBound j) hScaleEmpty u (hSingle i v hv)
    rw [hDir] at hForce
    refine ⟨s, v, T, hT, electronFirstForceSigns, hv, hCard, hAbs,
      electronFirstForceSigns_sum_zero A hA, ?_⟩
    exact (hWeights _ (one_le_moving_nuclear_charge m ν s hExists)).trans hForce
  by_cases hOccA : ∃ i, η i = a
  · obtain ⟨i, hi⟩ := hOccA
    by_cases hOccB : ∃ j, η j = b
    · obtain ⟨j, hj⟩ := hOccB
      have hij : i ≠ j := fun eq => hab (hi.symm.trans ((congrArg η eq).trans hj))
      let A : Positions m.electrons := Pi.single i (ℓ • e)
      let B : Positions m.electrons := Pi.single j (ℓ • e)
      let T := electronMixedForceShifts A B
      have hT : T.Nonempty := ⟨0, zero_mem_physicalMixedForceShifts i j ℓ e⟩
      have hCard : T.card ≤ 4 := Finset.card_le_four
      have hAbs (z : Positions m.electrons) : |electronMixedForceSigns A B z| ≤ 1 := by
        unfold electronMixedForceSigns
        split_ifs <;> norm_num
      have heℓ : ℓ • e ≠ 0 := smul_ne_zero hℓ.ne' (fun h => by simp [h] at he)
      have hA : A ≠ 0 := fun h => heℓ (by simpa only [A, Pi.single_eq_same, Pi.zero_apply] using congrFun h i)
      have hB : B ≠ 0 := fun h => heℓ (by simpa only [B, Pi.single_eq_same, Pi.zero_apply] using congrFun h j)
      have hAB : A ≠ B := fun h => heℓ (by simpa only [A, B, Pi.single_eq_same, Pi.single_eq_of_ne hij] using congrFun h i)
      have hSum : A + B ≠ 0 := fun h => heℓ
        (by simpa only [A, B, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero,
          Pi.zero_apply] using congrFun h i)
      have hPa : (Pi.single a e : ι → Spatial) a = e := by simp
      have hPb : (Pi.single a e : ι → Spatial) b = 0 := by simp [hab.symm]
      have hForce := fragmentTranslationPhysicalCoulombForce_mixed_overlap_integral_lower
        m Y hr₀ hℓ hL c (Pi.single a e) hSep e he a b hcentres hPa hPb
        (c ∘ η) i j hij (congrArg c hi) (congrArg c hj) hScaleMixed u (hMixed i j hij e he)
      refine ⟨a, e, T, hT, electronMixedForceSigns A B, he, hCard, hAbs,
        electronMixedForceSigns_sum_zero A B hA hB hAB hSum, ?_⟩
      refine (show (p / 2 * ℓ ^ 2) / r ^ 4 ≤ (3 * p / 2) * ℓ ^ 2 * r ^ (-4 : ℤ) from ?_).trans hForce
      rw [div_eq_mul_inv, hInv]
      gcongr
      linarith only [hp]
    · have hCentreRev : c b - c a = r • (-e) := by rw [smul_neg, ← hcentres]; abel
      exact hEmptyCase b a (-e) ((norm_neg e).trans he) hCentreRev i hi
        (fun j hj => hOccB ⟨j, hj⟩) hNucB
  · obtain ⟨i, hi⟩ := hOccupied
    exact hEmptyCase a b e he hcentres i (hi.resolve_left (fun h => hOccA ⟨i, h⟩))
      (fun j hj => hOccA ⟨j, hj⟩) hNucA

end Isomerization
