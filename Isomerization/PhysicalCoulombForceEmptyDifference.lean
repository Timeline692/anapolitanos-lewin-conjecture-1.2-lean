import Isomerization.PhysicalCoulombForceLabelledDifferences

open Metric
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- When the moving fragment is empty, only its nuclei interact in the
first difference of the full physical force with respect to one
electron label. All geometry is in the original labelled coordinates. -/
theorem fragmentTranslationPhysicalCoulombForce_empty_first_difference_eq
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin m.electrons → ι)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (a : ι) (e u : Spatial) (x : Positions m.electrons) (i : Fin m.electrons)
    (hEmpty : ∀ j, σ j ≠ a)
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8)
    (hElectron : ∀ j, dist (x j) (c (σ j)) ≤ r / 8)
    (hElectronShift : ∀ j, dist (shiftLabelledCharge x i u j) (c (σ j)) ≤ r / 8) :
    let h (b : ι) := if b = a then e else 0
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let I := Finset.univ.filter (fun j : Fin m.nuclei => ν j = a)
    K (shiftLabelledCharge x i u) - K x =
      ∑ j ∈ I, (m.charge j : ℝ) *
        (radialCoulombForce e (Y.val j - x i) - radialCoulombForce e (Y.val j - (x i + u))) := by
  classical
  intro h K I
  let S := fragmentTranslationCoulombPairSlope r c 0 h
  let N := ∑ j : Fin m.nuclei, ∑ k : Fin m.nuclei,
    moleculeCoulombPairCharge m m.electrons (Sum.inl j) (Sum.inl k) * S (Y.val j) (Y.val k)
  let f (z : Spatial) := ∑ j ∈ I, (m.charge j : ℝ) * radialCoulombForce e (Y.val j - z)
  have hK (w : Positions m.electrons) (hW : ∀ j, dist (w j) (c (σ j)) ≤ r / 8) :
      K w = N - ∑ k : Fin m.electrons, f (w k) := by
    have hEE (j k : Fin m.electrons) : S (w j) (w k) = 0 := by
      dsimp only [S]
      rw [fragmentTranslationCoulombPairSlope_at_zero_on_cores r hr c h hsep
        (σ j) (σ k) _ _ (hW j) (hW k)]
      simp [h, hEmpty j, hEmpty k, radialCoulombForce]
    have hEN (k : Fin m.electrons) (j : Fin m.nuclei) :
        S (w k) (Y.val j) = if ν j = a then radialCoulombForce e (Y.val j - w k) else 0 := by
      dsimp only [S]
      rw [fragmentTranslationCoulombPairSlope_swap r c 0 h (Y.val j) (w k),
        fragmentTranslationCoulombPairSlope_at_zero_on_cores r hr c h hsep
          (ν j) (σ k) _ _ (hNuc j) (hW k)]
      by_cases hj : ν j = a <;> simp [h, hEmpty k, hj, radialCoulombForce]
    have hENsum (k : Fin m.electrons) :
        (∑ j : Fin m.nuclei, -(m.charge j : ℝ) * S (w k) (Y.val j)) = -f (w k) := by
      simp only [hEN, f, I, Finset.sum_filter, ← Finset.sum_neg_distrib, mul_ite, mul_zero, neg_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp
    simp only [K, fragmentTranslationPhysicalCoulombForce, Fintype.sum_sum_type,
      moleculeCoulombPosition, Sum.elim_inl, Sum.elim_inr, moleculeCoulombPairCharge,
      hEE, hENsum, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      Finset.sum_neg_distrib, N, S, sub_eq_add_neg]
  rw [hK _ hElectronShift, hK x hElectron]
  have hsum : (∑ k : Fin m.electrons, f (x k)) -
      (∑ k : Fin m.electrons, f (shiftLabelledCharge x i u k)) =
      ∑ k ∈ I, (m.charge k : ℝ) *
        (radialCoulombForce e (Y.val k - x i) - radialCoulombForce e (Y.val k - (x i + u))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [shiftLabelledCharge_same]
      simp only [f, ← Finset.sum_sub_distrib, ← mul_sub]
    · intro k _ hk
      rw [shiftLabelledCharge_other x i k u hk, sub_self]
    · simp
  linarith only [hsum]

/-- On a labelled box in which the moving fragment is empty, the first
difference of the actual force has the total-charge lower bound. -/
theorem fragmentTranslationPhysicalCoulombForce_empty_first_difference_lower
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin m.electrons → ι)
    {r ℓ L H : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ) (hH : 0 ≤ H) (c : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (a b : ι) (e : Spatial) (he : ‖e‖ = 1) (hcentres : c a - c b = r • e)
    (x : Positions m.electrons) (i : Fin m.electrons) (hi : σ i = b) (hEmpty : ∀ j, σ j ≠ a)
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8)
    (hNucMoved : ∀ j, ν j = a → dist (Y.val j) (c a) ≤ H)
    (hElectron : ∀ j, dist (x j) (c (σ j)) ≤ 2 * L)
    (hScale : H + 2 * L + 2 * ℓ ≤ r / 100) :
    let h (b : ι) := if b = a then e else 0
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let I := Finset.univ.filter (fun j : Fin m.nuclei => ν j = a)
    (∑ j ∈ I, (m.charge j : ℝ)) * ℓ * r ^ (-3 : ℤ) ≤
      K (shiftLabelledCharge x i (ℓ • e)) - K x := by
  intro h K I
  have hℓnorm : ‖ℓ • e‖ = ℓ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ, he, mul_one]
  have hCore (j : Fin m.electrons) : dist (x j) (c (σ j)) ≤ r / 8 := by
    linarith [hElectron j]
  have hShift (j : Fin m.electrons) :
      dist (shiftLabelledCharge x i (ℓ • e) j) (c (σ j)) ≤ r / 8 := by
    by_cases hj : j = i
    · subst j
      rw [shiftLabelledCharge_same]
      have hD : dist (x i + ℓ • e) (x i) = ℓ := by
        rw [dist_eq_norm, add_sub_cancel_left, hℓnorm]
      have h := dist_triangle (x i + ℓ • e) (x i) (c (σ i))
      rw [hD] at h
      linarith [hElectron i]
    · rw [shiftLabelledCharge_other x i j (ℓ • e) hj]
      exact hCore j
  rw [fragmentTranslationPhysicalCoulombForce_empty_first_difference_eq m Y ν σ hr c hsep
    a e (ℓ • e) x i hEmpty hNuc hCore hShift]
  let w (j : Fin m.nuclei) := (Y.val j - c a) - (x i - c b) - ℓ • e
  have hW (j : Fin m.nuclei) (hj : j ∈ I) : ‖w j‖ + ℓ ≤ r / 100 := by
    have hν : ν j = a := (Finset.mem_filter.mp hj).2
    have hOne := norm_sub_le ((Y.val j - c a) - (x i - c b)) (ℓ • e)
    have hTwo := norm_sub_le (Y.val j - c a) (x i - c b)
    change ‖w j‖ ≤ _ at hOne
    rw [hℓnorm] at hOne
    rw [← dist_eq_norm (Y.val j) (c a), ← dist_eq_norm (x i) (c b)] at hTwo
    have hXi := hElectron i
    rw [hi] at hXi
    linarith [hNucMoved j hν]
  calc
    _ ≤ ∑ j ∈ I, (m.charge j : ℝ) *
        (radialCoulombForce e (r • e + w j + ℓ • e) - radialCoulombForce e (r • e + w j)) :=
      radialCoulombForce_nuclear_difference_lower I (fun j => (m.charge j : ℝ)) w e he hr hℓ
        (fun j _ => Nat.cast_nonneg _) hW
    _ = _ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have h₀ : r • e + w j + ℓ • e = Y.val j - x i := by
        rw [← hcentres]
        dsimp only [w]
        abel
      have h₁ : r • e + w j = Y.val j - (x i + ℓ • e) := by
        rw [← hcentres]
        dsimp only [w]
        abel
      rw [h₀, h₁]

end Isomerization
