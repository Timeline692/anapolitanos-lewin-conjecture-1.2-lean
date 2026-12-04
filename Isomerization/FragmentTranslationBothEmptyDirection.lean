import Isomerization.FragmentTranslationCoulombRotatedTrace
import Isomerization.FragmentTranslationCoulombParallelogram

open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [Nonempty ι] in
private theorem sum_norm_pi_single_direction (a : ι) (e : Spatial) :
    (∑ j, ‖(Pi.single a e : ι → Spatial) j‖) = ‖e‖ := by
  rw [Finset.sum_eq_single a, Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, norm_zero]
  · simp

/-- A signed mixed entry and exact zero Coulomb trace give a negative
direction among the rotated Cartesian axes and one sum of two axes. -/
theorem exists_closedFragmentTranslationCoulomb_curvature_le_of_radial_polarization
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r)
    (c : ι → Spatial) {a b : ι} (hab : a ≠ b)
    (e : Spatial) (he : ‖e‖ = 1) (u : sobolevGraphClosure m.electrons)
    (d : ℝ) (hd : 0 < d)
    (hMixed :
      let E (h : ι → Spatial) (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (t • h) u
      iteratedDeriv 2 (E (Pi.single a e + Pi.single b e)) 0 -
        iteratedDeriv 2 (E (Pi.single a e - Pi.single b e)) 0 ≤ -d) :
    ∃ h : ι → Spatial, (∑ j, ‖h j‖) ≤ 2 ∧
      iteratedDeriv 2 (fun t : ℝ => closedFragmentTranslationCoulombExpectation m Y r c (t • h) u) 0 ≤
        -(d / (4 * (Fintype.card (ι × Fin 3) : ℝ))) := by
  classical
  let I := ι × Fin 3
  let N := (Fintype.card I : ℝ)
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast Fintype.card_pos (α := I)
  let μ := d / (4 * N)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμN : N * μ = d / 4 := by
    dsimp only [μ]
    field_simp [show N ≠ 0 by positivity]
  let E (h : ι → Spatial) (t : ℝ) := closedFragmentTranslationCoulombExpectation m Y r c (t • h) u
  let P (h : ι → Spatial) := iteratedDeriv 2 (E h) 0
  obtain ⟨B, hB⟩ := exists_spatial_orthonormalBasis_apply_eq e he (0 : Fin 3)
  let v (j : I) : ι → Spatial := Pi.single j.1 (B j.2)
  let i : I := (a, 0)
  let j : I := (b, 0)
  have hij : i ≠ j := fun h => hab (congrArg Prod.fst h)
  have hi : v i = Pi.single a e := by simp only [v, i, hB]
  have hj : v j = Pi.single b e := by simp only [v, j, hB]
  have hTrace : ∑ k : I, P (v k) = 0 :=
    sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_orthonormalTrace m Y r hr c u B
  have hAxis (k : I) : (∑ l, ‖v k l‖) = 1 :=
    (sum_norm_pi_single_direction k.1 (B k.2)).trans (B.orthonormal.norm_eq_one k.2)
  have hSum : (∑ l, ‖(v i + v j) l‖) ≤ 2 := by
    calc
      _ ≤ ∑ l, (‖v i l‖ + ‖v j l‖) := Finset.sum_le_sum fun l _ => norm_add_le _ _
      _ = _ := by rw [Finset.sum_add_distrib, hAxis i, hAxis j]; norm_num
  have hPara : P (v i + v j) + P (v i - v j) = 2 * (P (v i) + P (v j)) :=
    closedFragmentTranslationCoulombExpectation_parallelogram m Y hr c (v i) (v j) u
  have hDiff : P (v i + v j) - P (v i - v j) ≤ -d := by rwa [hi, hj]
  by_contra! hNone
  change ∀ h : ι → Spatial, (∑ l, ‖h l‖) ≤ 2 → -μ < P h at hNone
  have hNonneg (k : I) : 0 ≤ P (v k) + μ := by
    have h := hNone (v k) ((hAxis k).trans_le (by norm_num))
    linarith only [h]
  have hPair : (∑ k ∈ ({i, j} : Finset I), (P (v k) + μ)) ≤ ∑ k : I, (P (v k) + μ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hNonneg k
  rw [Finset.sum_pair hij, Finset.sum_add_distrib, hTrace, zero_add, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hPair
  change (P (v i) + μ) + (P (v j) + μ) ≤ N * μ at hPair
  have hNoSum := hNone (v i + v j) hSum
  linarith only [hPair, hμN, hPara, hDiff, hNoSum, hμ, hd]

end Isomerization
