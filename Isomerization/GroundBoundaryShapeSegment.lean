import Isomerization.CoulombFormContinuity
import Isomerization.CoulombCutoff
import Isomerization.NuclearPaths

open scoped BigOperators unitInterval

noncomputable section
namespace Isomerization

private theorem pair_distance_le_add_nuclear_displacement {n : ℕ}
    (Y Z : Positions n) (i j : Fin n) :
    dist (Y i) (Y j) ≤ dist (Z i) (Z j) + 2 * dist Y Z := by
  have h₁ := dist_triangle (Y i) (Z i) (Y j)
  have h₂ := dist_triangle (Z i) (Z j) (Y j)
  have hi := dist_le_pi_dist Y Z i
  have hj := dist_le_pi_dist Y Z j
  rw [dist_comm (Z j) (Y j)] at h₂
  linarith only [h₁, h₂, hi, hj]

open private abs_inv_sub_inv from Isomerization.CoulombCutoff in
private theorem abs_invDistance_pair_sub_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (Y Z : Positions n) (i j : Fin n)
    (hY : s ≤ dist (Y i) (Y j)) (hZ : s ≤ dist (Z i) (Z j)) :
    |invDistance (Y i) (Y j) - invDistance (Z i) (Z j)| ≤ 2 * dist Y Z / s ^ 2 := by
  have hDiff : |dist (Y i) (Y j) - dist (Z i) (Z j)| ≤ 2 * dist Y Z := by
    have h₁ := pair_distance_le_add_nuclear_displacement Y Z i j
    have h₂ := pair_distance_le_add_nuclear_displacement Z Y i j
    rw [dist_comm Z Y] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
  have hDen : s ^ 2 ≤ dist (Y i) (Y j) * dist (Z i) (Z j) := by
    rw [pow_two]
    exact mul_le_mul hY hZ hs.le dist_nonneg
  rw [invDistance, invDistance, abs_inv_sub_inv (hs.trans_le hY) (hs.trans_le hZ)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hs _) hDen).trans
    (div_le_div_of_nonneg_right hDiff (pow_nonneg hs.le _))

/-- With a common positive lower internuclear distance, the explicit nuclear
repulsion has a Lipschitz bound uniform in the positions of all the nuclei. -/
theorem exists_nuclearRepulsion_lipschitz_of_pair_separated (m : Molecule) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ Y Z : Configuration m,
      (∀ i j, i ≠ j → s ≤ dist (Y.val i) (Y.val j)) →
      (∀ i j, i ≠ j → s ≤ dist (Z.val i) (Z.val j)) →
      |nuclearRepulsion m Y - nuclearRepulsion m Z| ≤ B * dist Y.val Z.val := by
  let C (i j : Fin m.nuclei) : ℝ := (m.charge i : ℝ) * m.charge j * (2 / s ^ 2)
  refine ⟨∑ i, ∑ j, C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity, ?_⟩
  intro Y Z hY hZ
  unfold nuclearRepulsion repulsionSum
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i < j
  · simp only [hij, if_true, ← mul_sub, abs_mul]
    have hCharge : 0 ≤ (m.charge i : ℝ) * m.charge j := by positivity
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    calc
      _ ≤ ((m.charge i : ℝ) * m.charge j) * (2 * dist Y.val Z.val / s ^ 2) :=
        mul_le_mul_of_nonneg_left
          (abs_invDistance_pair_sub_le hs Y.val Z.val i j (hY i j hij.ne) (hZ i j hij.ne)) hCharge
      _ = C i j * dist Y.val Z.val := by dsimp only [C]; ring
  · simp only [hij, if_false, sub_self, abs_zero]
    exact mul_nonneg (by positivity) dist_nonneg

/-- A strict energy margin survives exact straight nuclear interpolation
under a diameter-independent closeness bound. Nuclei with identical
endpoint positions stay fixed, and every pair remains separated. -/
theorem exists_uniform_groundEnergy_close_shape_segment (m : Molecule)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (Y Z : Configuration m) (c : ℝ),
      (∀ i j, i ≠ j → s ≤ dist (Y.val i) (Y.val j)) →
      groundEnergy m Y ≤ c - δ → dist Y.val Z.val < ε →
      ∃ p : Path Y Z, (∀ t, groundEnergy m (p t) < c - δ / 2) ∧
        (∀ t i j, i ≠ j → s / 2 ≤ dist ((p t).val i) ((p t).val j)) ∧
        (∀ t : I, (p t).val = AffineMap.lineMap Y.val Z.val (t : ℝ)) ∧
        ∀ t i, Y.val i = Z.val i → (p t).val i = Y.val i := by
  obtain ⟨B, hB, hNuclear⟩ := exists_nuclearRepulsion_lipschitz_of_pair_separated m (s := s / 2) (by positivity)
  obtain ⟨K, hK, hForm⟩ := groundEnergy_uniform_form_modulus m (ε := δ / 4) (by positivity)
  let ε := min (s / 4) (δ / (4 * (K + B + 1)))
  have hDen : 0 < 4 * (K + B + 1) := by positivity
  have hε : 0 < ε := lt_min (by positivity) (div_pos hδ hDen)
  refine ⟨ε, hε, ?_⟩
  intro Y Z c hSep hE hClose
  let q := Path.segment Y.val Z.val
  have hDistance (t : I) : dist (q t) Y.val ≤ dist Y.val Z.val := by
    change dist (AffineMap.lineMap Y.val Z.val (t : ℝ)) Y.val ≤ dist Y.val Z.val
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_left dist_nonneg t.property.2
  have hDist (t : I) : dist (q t) Y.val < ε := (hDistance t).trans_lt hClose
  have hSepQ (t : I) (i j : Fin m.nuclei) (hij : i ≠ j) :
      s / 2 ≤ dist (q t i) (q t j) := by
    have hPair := pair_distance_le_add_nuclear_displacement Y.val (q t) i j
    rw [dist_comm Y.val (q t)] at hPair
    have hSmall : dist (q t) Y.val < s / 4 := (hDist t).trans_le (min_le_left _ _)
    linarith only [hPair, hSmall, hSep i j hij]
  have hInj (t : I) : Function.Injective (q t) := by
    intro i j he
    by_contra hij
    have h := hSepQ t i j hij
    rw [he, dist_self] at h
    linarith only [h, hs]
  let p : Path Y Z := ⟨⟨fun t => ⟨q t, hInj t⟩, q.continuous.subtype_mk _⟩,
    Subtype.ext q.source, Subtype.ext q.target⟩
  refine ⟨p, ?_, hSepQ, fun _ => rfl, ?_⟩
  · intro t
    have hSepY (i j : Fin m.nuclei) (hij : i ≠ j) :
        s / 2 ≤ dist (Y.val i) (Y.val j) := (by linarith only [hs] : s / 2 ≤ s).trans (hSep i j hij)
    have hN := hNuclear (p t) Y (hSepQ t) hSepY
    have hF := hForm (p t) Y
    have hD : dist (p t).val Y.val < δ / (4 * (K + B + 1)) :=
      (hDist t).trans_le (min_le_right _ _)
    have hCost : (K + B) * dist (p t).val Y.val < δ / 4 := by
      have hBound := (lt_div_iff₀ hDen).mp hD
      have hNonneg : 0 ≤ dist (p t).val Y.val := dist_nonneg
      nlinarith only [hBound, hNonneg]
    linarith only [hE, hF, hN, hCost, le_abs_self (groundEnergy m (p t) - groundEnergy m Y)]
  · intro t i hi
    change AffineMap.lineMap Y.val Z.val (t : ℝ) i = Y.val i
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, ← hi, ← add_smul]
    simp

end Isomerization
