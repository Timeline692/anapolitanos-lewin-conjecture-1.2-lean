import Isomerization.AssignmentBodyMultipole
import Isomerization.RadialCoulombForceDifferences

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Each cross-fragment pair is counted once. The right-hand positions
translate by the centre displacement `c`, and the derivative moves that
centre in direction `e`. -/
def labelledCoulombCrossForce (e c : Spatial) (q : ι → ℝ) (p : κ → ℝ)
    (x : ι → Spatial) (y : κ → Spatial) : ℝ :=
  signedChargeCrossSum q p x y (fun w => radialCoulombForce e (c + w))

/-- The pair sum is the true derivative of the cross Coulomb potential
under a rigid translation of the right-hand fragment. -/
theorem hasDerivAt_labelledCoulombCrossPotential (e c : Spatial)
    (q : ι → ℝ) (p : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (h : ∀ i j, c + (y j - x i) ≠ 0) :
    HasDerivAt (fun t : ℝ =>
      signedChargeCrossSum q p x y (fun w => ‖c + w + t • e‖⁻¹))
      (labelledCoulombCrossForce e c q p x y) 0 := by
  have hPair (i : ι) (j : κ) :
      HasDerivAt (fun t : ℝ => q i * p j * ‖c + (y j - x i) + t • e‖⁻¹)
        (q i * p j * radialCoulombForce e (c + (y j - x i))) 0 := by
    simpa only [zero_smul, add_zero] using
      (hasDerivAt_inverseNorm_radialLine e (c + (y j - x i))
        (t := 0) (by simpa only [zero_smul, add_zero] using h i j)).const_mul (q i * p j)
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hPair i j

section Shifts

variable [DecidableEq ι] [DecidableEq κ]

/-- Move one labelled charge and leave every other coordinate fixed. -/
def shiftLabelledCharge {α : Type*} [DecidableEq α]
    (x : α → Spatial) (i : α) (u : Spatial) : α → Spatial :=
  Function.update x i (x i + u)

@[simp] theorem shiftLabelledCharge_same {α : Type*} [DecidableEq α]
    (x : α → Spatial) (i : α) (u : Spatial) :
    shiftLabelledCharge x i u i = x i + u := by simp [shiftLabelledCharge]

theorem shiftLabelledCharge_other {α : Type*} [DecidableEq α]
    (x : α → Spatial) (i j : α) (u : Spatial) (h : j ≠ i) :
    shiftLabelledCharge x i u j = x j := by simp [shiftLabelledCharge, h]

omit [DecidableEq κ] in
/-- The first difference cancels every pair avoiding the shifted label. -/
theorem labelledCoulombCrossForce_first_left_difference (e c : Spatial)
    (q : ι → ℝ) (p : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (i : ι) (u : Spatial) :
    labelledCoulombCrossForce e c q p (shiftLabelledCharge x i u) y -
      labelledCoulombCrossForce e c q p x y =
        ∑ j, q i * p j * (radialCoulombForce e (c + (y j - (x i + u))) -
          radialCoulombForce e (c + (y j - x i))) := by
  simp only [labelledCoulombCrossForce, signedChargeCrossSum, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_eq_single i]
  · simp only [shiftLabelledCharge_same]
  · intro a _ ha
    simp only [shiftLabelledCharge_other x i a u ha, sub_self, mul_zero, Finset.sum_const_zero]
  · simp

set_option maxHeartbeats 1000000 in
/-- In a mixed difference of labels in opposite fragments, their mutual
pair is the only one depending on both shifts. -/
theorem labelledCoulombCrossForce_mixed_difference (e c : Spatial)
    (q : ι → ℝ) (p : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial)
    (i : ι) (j : κ) (u v : Spatial) :
    labelledCoulombCrossForce e c q p (shiftLabelledCharge x i u) (shiftLabelledCharge y j v) -
      labelledCoulombCrossForce e c q p x (shiftLabelledCharge y j v) -
      labelledCoulombCrossForce e c q p (shiftLabelledCharge x i u) y +
      labelledCoulombCrossForce e c q p x y =
    q i * p j * (
      radialCoulombForce e (c + (y j + v - (x i + u))) -
      radialCoulombForce e (c + (y j + v - x i)) -
      radialCoulombForce e (c + (y j - (x i + u))) +
      radialCoulombForce e (c + (y j - x i))) := by
  have hRearrange (A B C D : ℝ) : A - B - C + D = (A - B) - (C - D) := by ring
  rw [hRearrange, labelledCoulombCrossForce_first_left_difference, labelledCoulombCrossForce_first_left_difference]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp only [shiftLabelledCharge_same]
    ring
  · intro b _ hb
    rw [shiftLabelledCharge_other y j b v hb, sub_self]
  · simp

end Shifts

section BodyFrame

variable (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))

/-- The actual force of translating the right fragment, with the physical
nuclear and electronic charges and positions in their fixed body frames. -/
def bodyFrameCoulombCrossForce (e c : Spatial) {a b : ℕ}
    (x : Positions a) (y : Positions b) : ℝ :=
  labelledCoulombCrossForce e c (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
    (bodyFrameChargePosition m ν false Z₁ x) (bodyFrameChargePosition m ν true Z₂ y)

theorem hasDerivAt_bodyFrameCoulombCrossPotential (e c : Spatial) {a b : ℕ}
    (x : Positions a) (y : Positions b)
    (h : ∀ i j, c + (bodyFrameChargePosition m ν true Z₂ y j -
      bodyFrameChargePosition m ν false Z₁ x i) ≠ 0) :
    HasDerivAt (fun t : ℝ => bodyFrameCrossKernelSum m ν Z₁ Z₂
      (fun w => ‖c + w + t • e‖⁻¹) (x, y)) (bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c x y) 0 :=
  hasDerivAt_labelledCoulombCrossPotential e c _ _ _ _ h

private theorem bodyFrameChargePosition_shiftElectron (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) {a : ℕ} (x : Positions a) (i : Fin a) (u : Spatial) :
    bodyFrameChargePosition m ν side Z (shiftLabelledCharge x i u) =
      shiftLabelledCharge (bodyFrameChargePosition m ν side Z x) (Sum.inr i) u := by
  ext j
  cases j with
  | inl j => simp [shiftLabelledCharge, bodyFrameChargePosition]
  | inr j => by_cases h : j = i <;> simp [shiftLabelledCharge, bodyFrameChargePosition, h]

/-- Shifting a chosen electron in each fragment cancels all nuclear terms
and all electron terms except the mutual repulsion of the two labels. -/
theorem bodyFrameCoulombCrossForce_electron_mixed_eq (e c : Spatial) {a b : ℕ}
    (x : Positions a) (y : Positions b) (i : Fin a) (j : Fin b) (u v : Spatial) :
    bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c (shiftLabelledCharge x i u) (shiftLabelledCharge y j v) -
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c x (shiftLabelledCharge y j v) -
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c (shiftLabelledCharge x i u) y +
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c x y =
    radialCoulombForce e (c + (y j + v - (x i + u))) -
      radialCoulombForce e (c + (y j + v - x i)) -
      radialCoulombForce e (c + (y j - (x i + u))) +
      radialCoulombForce e (c + (y j - x i)) := by
  simpa only [bodyFrameCoulombCrossForce, bodyFrameChargePosition_shiftElectron,
    fragmentPointCharge, bodyFrameChargePosition, neg_mul_neg, one_mul] using
    labelledCoulombCrossForce_mixed_difference e c
      (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
      (bodyFrameChargePosition m ν false Z₁ x) (bodyFrameChargePosition m ν true Z₂ y)
      (Sum.inr i) (Sum.inr j) u v

/-- The selected pair contributes the signed second force difference,
bounded below uniformly in its displacement from the centre ray. -/
theorem bodyFrameCoulombCrossForce_electron_mixed_lower (e : Spatial) (he : ‖e‖ = 1) {a b : ℕ}
    (x : Positions a) (y : Positions b) (i : Fin a) (j : Fin b)
    {r ℓ₁ ℓ₂ : ℝ} (hr : 0 < r) (h₁ : 0 ≤ ℓ₁) (h₂ : 0 ≤ ℓ₂)
    (h : ‖y j - x i‖ + ℓ₂ + 2 * ℓ₁ ≤ r / 100) :
    3 * ℓ₂ * ℓ₁ * r ^ (-4 : ℤ) ≤
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e (r • e)
        (shiftLabelledCharge x i (ℓ₁ • e)) (shiftLabelledCharge y j (ℓ₂ • e)) -
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e (r • e) x (shiftLabelledCharge y j (ℓ₂ • e)) -
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e (r • e) (shiftLabelledCharge x i (ℓ₁ • e)) y +
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e (r • e) x y := by
  rw [bodyFrameCoulombCrossForce_electron_mixed_eq]
  rw [show r • e + (y j + ℓ₂ • e - (x i + ℓ₁ • e)) =
      r • e + (y j - x i) + ℓ₂ • e - ℓ₁ • e by abel,
    show r • e + (y j + ℓ₂ • e - x i) = r • e + (y j - x i) + ℓ₂ • e by abel,
    show r • e + (y j - (x i + ℓ₁ • e)) = r • e + (y j - x i) - ℓ₁ • e by abel]
  exact radialCoulombForce_mixed_particle_difference_lower e (y j - x i) he hr h₂ h₁ h

/-- With no electrons in the translated fragment, shifting one fixed-side
electron leaves exactly its attraction to the translated nuclei. -/
theorem bodyFrameCoulombCrossForce_empty_right_first_eq (e c : Spatial) {a : ℕ}
    (x : Positions a) (y : Positions 0) (i : Fin a) (u : Spatial) :
    bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c (shiftLabelledCharge x i u) y -
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e c x y =
    ∑ j : Fin (nuclearFragment m ν true).nuclei, ((nuclearFragment m ν true).charge j : ℝ) *
      (radialCoulombForce e (c + (Z₂.val j - x i)) -
        radialCoulombForce e (c + (Z₂.val j - (x i + u)))) := by
  unfold bodyFrameCoulombCrossForce
  rw [bodyFrameChargePosition_shiftElectron,
    labelledCoulombCrossForce_first_left_difference, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_zero, add_zero, fragmentPointCharge, bodyFrameChargePosition]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Summing the individual attractive terms yields the total positive
nuclear charge times the order-three first-difference bound. -/
theorem bodyFrameCoulombCrossForce_empty_right_first_lower (e : Spatial) (he : ‖e‖ = 1) {a : ℕ}
    (x : Positions a) (y : Positions 0) (i : Fin a)
    {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ)
    (h : ∀ j, ‖Z₂.val j - x i‖ + 2 * ℓ ≤ r / 100) :
    (∑ j : Fin (nuclearFragment m ν true).nuclei, ((nuclearFragment m ν true).charge j : ℝ)) *
      ℓ * r ^ (-3 : ℤ) ≤
    bodyFrameCoulombCrossForce m ν Z₁ Z₂ e (r • e) (shiftLabelledCharge x i (ℓ • e)) y -
      bodyFrameCoulombCrossForce m ν Z₁ Z₂ e (r • e) x y := by
  rw [bodyFrameCoulombCrossForce_empty_right_first_eq]
  let q (j : Fin (nuclearFragment m ν true).nuclei) := ((nuclearFragment m ν true).charge j : ℝ)
  let w (j : Fin (nuclearFragment m ν true).nuclei) := Z₂.val j - x i - ℓ • e
  have hw (j : Fin (nuclearFragment m ν true).nuclei) : ‖w j‖ + ℓ ≤ r / 100 := by
    have h₀ := norm_sub_le (Z₂.val j - x i) (ℓ • e)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ, he, mul_one] at h₀
    change ‖Z₂.val j - x i - ℓ • e‖ + ℓ ≤ _
    linarith [h j]
  calc
    _ ≤ ∑ j, q j * (radialCoulombForce e (r • e + w j + ℓ • e) - radialCoulombForce e (r • e + w j)) :=
      radialCoulombForce_nuclear_difference_lower Finset.univ q w e he hr hℓ
        (fun j _ => Nat.cast_nonneg _) (fun j _ => hw j)
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show r • e + w j + ℓ • e = r • e + (Z₂.val j - x i) by dsimp only [w]; abel,
        show r • e + w j = r • e + (Z₂.val j - (x i + ℓ • e)) by dsimp only [w]; abel]

end BodyFrame

end Isomerization
