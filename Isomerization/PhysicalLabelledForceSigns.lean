import Isomerization.PhysicalLabelledForceOverlap

open scoped BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The signed difference on a one-label interval. -/
def physicalSingleForceSigns (s : Positions n) : ℝ :=
  open Classical in if s = 0 then -1 else 1

/-- The signed difference on a two-label rectangle. -/
def physicalMixedForceSigns (i j : Fin n) (ℓ : ℝ) (e : Spatial) (s : Positions n) : ℝ :=
  open Classical in if s = 0 ∨ s = Pi.single i (ℓ • e) + Pi.single j (ℓ • e) then 1 else -1

theorem sum_physicalSingleForceSigns_mul (i : Fin n) {ℓ : ℝ} (hℓ : 0 < ℓ) (e : Spatial)
    (he : ‖e‖ = 1) (F : Positions n → ℝ) :
    (∑ s ∈ physicalSingleForceShifts i ℓ e, physicalSingleForceSigns s * F s) =
      F (Pi.single i (ℓ • e)) - F 0 := by
  classical
  let A : Positions n := Pi.single i (ℓ • e)
  have hA : A ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp [A, Pi.norm_single, norm_smul, abs_of_pos hℓ, he, hℓ.ne']
  change (∑ s ∈ insert 0 {A}, physicalSingleForceSigns s * F s) = F A - F 0
  have hNot : (0 : Positions n) ∉ ({A} : Finset (Positions n)) := by simpa using hA.symm
  rw [Finset.sum_insert hNot, Finset.sum_singleton]
  simp [physicalSingleForceSigns, hA]
  ring

theorem sum_physicalMixedForceSigns_mul (i j : Fin n) (hij : i ≠ j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : Spatial) (he : ‖e‖ = 1) (F : Positions n → ℝ) :
    (∑ s ∈ physicalMixedForceShifts i j ℓ e, physicalMixedForceSigns i j ℓ e s * F s) =
      F (Pi.single i (ℓ • e) + Pi.single j (ℓ • e)) - F (Pi.single i (ℓ • e)) -
        F (Pi.single j (ℓ • e)) + F 0 := by
  classical
  let v : Spatial := ℓ • e
  let A : Positions n := Pi.single i v
  let B : Positions n := Pi.single j v
  have hv : v ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simp [v, norm_smul, abs_of_pos hℓ, he, hℓ.ne']
  have hA : A ≠ 0 := by
    intro h
    exact hv (by simpa [A] using congr_fun h i)
  have hB : B ≠ 0 := by
    intro h
    exact hv (by simpa [B] using congr_fun h j)
  have hAB : A ≠ B := by
    intro h
    exact hv (by simpa [A, B, hij] using congr_fun h i)
  have hNonzero : A + B ≠ 0 := by
    intro h
    exact hv (by simpa [A, B, hij] using congr_fun h i)
  have hLeft : A ≠ A + B := by
    intro h
    apply hB
    exact add_left_cancel (show A + B = A + 0 by simpa using h.symm)
  have hRight : B ≠ A + B := by
    intro h
    apply hA
    exact add_right_cancel (show A + B = 0 + B by simpa using h.symm)
  have hZeroNot : (0 : Positions n) ∉ (insert A (insert B {A + B}) : Finset (Positions n)) := by
    simp [hA.symm, hB.symm, hNonzero.symm]
  have hANot : A ∉ (insert B {A + B} : Finset (Positions n)) := by simp [hAB, hLeft]
  have hBNot : B ∉ ({A + B} : Finset (Positions n)) := by simp [hRight]
  change (∑ s ∈ insert 0 (insert A (insert B {A + B})),
    (if s = 0 ∨ s = A + B then 1 else -1) * F s) = F (A + B) - F A - F B + F 0
  rw [Finset.sum_insert hZeroNot, Finset.sum_insert hANot, Finset.sum_insert hBNot, Finset.sum_singleton]
  simp [hA, hB, hLeft, hRight]
  ring

theorem sum_physicalSingleForceSigns_eq_zero (i : Fin n) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : Spatial) (he : ‖e‖ = 1) :
    (∑ s ∈ physicalSingleForceShifts i ℓ e, physicalSingleForceSigns s) = 0 := by
  simpa using sum_physicalSingleForceSigns_mul i hℓ e he (fun _ => 1)

theorem sum_physicalMixedForceSigns_eq_zero (i j : Fin n) (hij : i ≠ j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (e : Spatial) (he : ‖e‖ = 1) :
    (∑ s ∈ physicalMixedForceShifts i j ℓ e, physicalMixedForceSigns i j ℓ e s) = 0 := by
  simpa using sum_physicalMixedForceSigns_mul i j hij hℓ e he (fun _ => 1)

end Isomerization
