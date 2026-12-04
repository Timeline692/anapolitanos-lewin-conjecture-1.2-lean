import Isomerization.FragmentTranslationPhysicalCoulombForce
import Isomerization.SelectedCoulombForceIntegral

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

private theorem shiftLabelledCharge_commute {α : Type*} [DecidableEq α]
    (x : α → Spatial) {i j : α} (h : i ≠ j) (u v : Spatial) :
    shiftLabelledCharge (shiftLabelledCharge x j v) i u =
      shiftLabelledCharge (shiftLabelledCharge x i u) j v := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [shiftLabelledCharge_other, h]
  · by_cases hj : k = j
    · subst k
      simp [shiftLabelledCharge_other, hi]
    · simp [shiftLabelledCharge_other, hi, hj]

private theorem moleculeCoulombPosition_shiftElectron_other (m : Molecule) (Y : Configuration m)
    {n : ℕ} (x : Positions n) (a : Fin n) (u : Spatial) (j : Fin m.nuclei ⊕ Fin n)
    (hj : j ≠ Sum.inr a) :
    moleculeCoulombPosition m Y j (shiftLabelledCharge x a u) = moleculeCoulombPosition m Y j x := by
  cases j with
  | inl j => rfl
  | inr j =>
    exact shiftLabelledCharge_other x a j u (fun h => hj (congrArg Sum.inr h))

/-- Exchanging the two particles reverses both the separation and
velocity, so it leaves the pair slope unchanged. -/
theorem fragmentTranslationCoulombPairSlope_swap (r : ℝ) (c y h : ι → Spatial) (z w : Spatial) :
    fragmentTranslationCoulombPairSlope r c y h w z = fragmentTranslationCoulombPairSlope r c y h z w := by
  unfold fragmentTranslationCoulombPairSlope fragmentTranslationPairVelocity fragmentTranslationPairSeparation
  rw [show fragmentTranslationOffset r c h w - fragmentTranslationOffset r c h z =
      -(fragmentTranslationOffset r c h z - fragmentTranslationOffset r c h w) by abel,
    show fragmentTranslationMap r c y w - fragmentTranslationMap r c y z =
      -(fragmentTranslationMap r c y z - fragmentTranslationMap r c y w) by abel]
  simp only [radialCoulombForce, inner_neg_left, inner_neg_right, neg_neg, norm_neg]

/-- The full physical force's mixed difference in two distinct electron
coordinates retains their mutual pair, with the upper-triangular
electron convention counting it once. -/
theorem fragmentTranslationPhysicalCoulombForce_electron_mixed_difference_eq
    (m : Molecule) (Y : Configuration m) (r : ℝ) (c y h : ι → Spatial)
    (x : Positions m.electrons) (a b : Fin m.electrons) (hab : a ≠ b) (u v : Spatial) :
    let K := fragmentTranslationPhysicalCoulombForce m Y r c y h
    let S := fragmentTranslationCoulombPairSlope r c y h
    K (shiftLabelledCharge (shiftLabelledCharge x b v) a u) -
      K (shiftLabelledCharge x b v) - K (shiftLabelledCharge x a u) + K x =
      S (x a + u) (x b + v) - S (x a) (x b + v) - S (x a + u) (x b) + S (x a) (x b) := by
  classical
  intro K S
  let J := Fin m.nuclei ⊕ Fin m.electrons
  let A : J := Sum.inr a
  let B : J := Sum.inr b
  let Q := moleculeCoulombPairCharge m m.electrons
  let P (i : J) := moleculeCoulombPosition (n := m.electrons) m Y i
  let xa := shiftLabelledCharge x a u
  let xb := shiftLabelledCharge x b v
  let xab := shiftLabelledCharge xb a u
  let δ (i j : J) := Q i j * (S (P i xab) (P j xab) - S (P i xb) (P j xb) -
    S (P i xa) (P j xa) + S (P i x) (P j x))
  have hAB : A ≠ B := fun h => hab (Sum.inr.inj h)
  have hComm : xab = shiftLabelledCharge xa b v := shiftLabelledCharge_commute x hab u v
  have hA (i j : J) (hi : i ≠ A) (hj : j ≠ A) : δ i j = 0 := by
    dsimp only [δ, P, xab, xa]
    rw [moleculeCoulombPosition_shiftElectron_other m Y xb a u i hi,
      moleculeCoulombPosition_shiftElectron_other m Y xb a u j hj,
      moleculeCoulombPosition_shiftElectron_other m Y x a u i hi,
      moleculeCoulombPosition_shiftElectron_other m Y x a u j hj]
    ring
  have hB (i j : J) (hi : i ≠ B) (hj : j ≠ B) : δ i j = 0 := by
    dsimp only [δ, P]
    rw [hComm, moleculeCoulombPosition_shiftElectron_other m Y xa b v i hi,
      moleculeCoulombPosition_shiftElectron_other m Y xa b v j hj]
    dsimp only [xb]
    rw [moleculeCoulombPosition_shiftElectron_other m Y x b v i hi,
      moleculeCoulombPosition_shiftElectron_other m Y x b v j hj]
    ring
  have hRows (i : J) : (∑ j : J, δ i j) =
      (if i = A then δ A B else 0) + (if i = B then δ B A else 0) := by
    by_cases hiA : i = A
    · subst i
      rw [if_pos rfl, if_neg hAB, add_zero, Finset.sum_eq_single B]
      · intro j _ hj
        exact hB A j hAB hj
      · simp
    · by_cases hiB : i = B
      · subst i
        rw [if_neg hAB.symm, if_pos rfl, zero_add, Finset.sum_eq_single A]
        · intro j _ hj
          exact hA B j hAB.symm hj
        · simp
      · rw [if_neg hiA, if_neg hiB, add_zero]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjA : j = A
        · subst j
          exact hB i A hiB hAB
        · exact hA i j hiA hjA
  have hExpand : K xab - K xb - K xa + K x = ∑ i : J, ∑ j : J, δ i j := by
    simp only [K, fragmentTranslationPhysicalCoulombForce, δ, Q, P, S, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rfl
  let D := S (x a + u) (x b + v) - S (x a) (x b + v) - S (x a + u) (x b) + S (x a) (x b)
  have hTermAB : δ A B = (if a < b then 1 else 0) * D := by
    simp only [δ, Q, A, B, moleculeCoulombPairCharge, P, moleculeCoulombPosition, Sum.elim_inr,
      xab, xa, xb, shiftLabelledCharge_same, shiftLabelledCharge_other _ _ _ _ hab,
      shiftLabelledCharge_other _ _ _ _ hab.symm, D]
  have hTermBA : δ B A = (if b < a then 1 else 0) * D := by
    simp only [δ, Q, A, B, moleculeCoulombPairCharge, P, moleculeCoulombPosition, Sum.elim_inr,
      xab, xa, xb, S, shiftLabelledCharge_same, shiftLabelledCharge_other _ _ _ _ hab,
      shiftLabelledCharge_other _ _ _ _ hab.symm, D]
    rw [fragmentTranslationCoulombPairSlope_swap r c y h (x b + v) (x a + u),
      fragmentTranslationCoulombPairSlope_swap r c y h (x b + v) (x a),
      fragmentTranslationCoulombPairSlope_swap r c y h (x b) (x a + u),
      fragmentTranslationCoulombPairSlope_swap r c y h (x b) (x a)]
  change K xab - K xb - K xa + K x = D
  rw [hExpand]
  simp_rw [hRows]
  have hPick (i : J) (z : ℝ) : (∑ j : J, if j = i then z else 0) = z := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [Finset.sum_add_distrib, hPick A, hPick B, hTermAB, hTermBA]
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · simp only [hlt, hlt.not_gt, if_true, if_false, one_mul, zero_mul, add_zero]
  · simp only [hlt, hlt.not_gt, if_true, if_false, one_mul, zero_mul, zero_add]

/-- At the zero displacement, a pair in two rigid cores has the radial
slope associated with the difference of their translation velocities. -/
theorem fragmentTranslationCoulombPairSlope_at_zero_on_cores
    (r : ℝ) (hr : 0 < r) (c h : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (a b : ι) (z w : Spatial) (hz : dist z (c a) ≤ r / 8) (hw : dist w (c b) ≤ r / 8) :
    fragmentTranslationCoulombPairSlope r c 0 h z w =
      radialCoulombForce (h a - h b) (z - w) := by
  have hOffset (i : ι) (p : Spatial) (hp : dist p (c i) ≤ r / 8) :
      fragmentTranslationOffset r c h p = h i := by
    have H := fragmentTranslationMap_eq_on_core r hr c h hsep i p hp
    change p + fragmentTranslationOffset r c h p = p + h i at H
    exact add_left_cancel H
  have hMap (p : Spatial) : fragmentTranslationMap r c 0 p = p := by simp [fragmentTranslationMap]
  simp only [fragmentTranslationCoulombPairSlope, fragmentTranslationPairVelocity,
    fragmentTranslationPairSeparation, hOffset a z hz, hOffset b w hw, hMap]

/-- On the selected rigid cores a mixed difference of the actual full
physical force has the repulsive selected-pair lower bound. -/
theorem fragmentTranslationPhysicalCoulombForce_electron_mixed_difference_lower
    (m : Molecule) (Y : Configuration m) {r ℓ L : ℝ} (hr : 0 < r) (hℓ : 0 ≤ ℓ)
    (c h : ι → Spatial) (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (e : Spatial) (he : ‖e‖ = 1) (a b : ι)
    (hcentres : c a - c b = r • e) (ha : h a = e) (hb : h b = 0)
    (x : Positions m.electrons) (i j : Fin m.electrons) (hij : i ≠ j)
    (hi : dist (x i) (c a) ≤ 2 * L) (hj : dist (x j) (c b) ≤ 2 * L)
    (hScale : 4 * L + 3 * ℓ ≤ r / 100) :
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let u := ℓ • e
    3 * ℓ ^ 2 * r ^ (-4 : ℤ) ≤
      K (shiftLabelledCharge (shiftLabelledCharge x j u) i u) -
        K (shiftLabelledCharge x j u) - K (shiftLabelledCharge x i u) + K x := by
  intro K u
  let w := x i - c a - (x j - c b)
  have hL₀ : 0 ≤ L := by linarith [show 0 ≤ dist (x i) (c a) from dist_nonneg]
  have hu : ‖u‖ = ℓ := by rw [show u = ℓ • e from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hℓ, he, mul_one]
  have hCore (z C : Spatial) (hz : dist z C ≤ 2 * L) :
      dist z C ≤ r / 8 ∧ dist (z + u) C ≤ r / 8 := by
    have hd : dist (z + u) z = ℓ := by rw [dist_eq_norm, add_sub_cancel_left, hu]
    have h := dist_triangle (z + u) z C
    rw [hd] at h
    constructor <;> linarith
  obtain ⟨hi₀, hi₁⟩ := hCore _ _ hi
  obtain ⟨hj₀, hj₁⟩ := hCore _ _ hj
  have hMagnitude : ‖w‖ + ℓ + 2 * ℓ ≤ r / 100 := by
    have h := norm_sub_le (x i - c a) (x j - c b)
    rw [← dist_eq_norm (x i) (c a), ← dist_eq_norm (x j) (c b)] at h
    change ‖w‖ ≤ _ at h
    linarith
  rw [fragmentTranslationPhysicalCoulombForce_electron_mixed_difference_eq m Y r c 0 h x i j hij u u,
    fragmentTranslationCoulombPairSlope_at_zero_on_cores r hr c h hsep a b _ _ hi₁ hj₁,
    fragmentTranslationCoulombPairSlope_at_zero_on_cores r hr c h hsep a b _ _ hi₀ hj₁,
    fragmentTranslationCoulombPairSlope_at_zero_on_cores r hr c h hsep a b _ _ hi₁ hj₀,
    fragmentTranslationCoulombPairSlope_at_zero_on_cores r hr c h hsep a b _ _ hi₀ hj₀, ha, hb, sub_zero]
  have hBase : x i - x j = r • e + w := by rw [← hcentres]; dsimp only [w]; abel
  have hIJ : x i + u - (x j + u) = r • e + w + u - u := by rw [← hBase]; abel
  have hJ : x i - (x j + u) = r • e + w - u := by rw [← hBase]; abel
  have hI : x i + u - x j = r • e + w + u := by rw [← hBase]; abel
  rw [hIJ, hJ, hI, hBase]
  linarith only [radialCoulombForce_mixed_particle_difference_lower e w he hr hℓ hℓ hMagnitude]

end Isomerization
