import Isomerization.FragmentTrialSeparating
import Isomerization.SeparatedEnergy
import Isomerization.SeparatedProductEnergy

open Set Metric MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

theorem exists_core_support_radius {k : ℕ} {ψ : Spinor k} (hψ : testState ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s x, ψ s x ≠ 0 → ∀ i, ‖x i‖ ≤ B := by
  let K := ⋃ s : Spins k, tsupport (ψ s)
  have hK : IsCompact K := isCompact_iUnion (fun s => (hψ.2.1 s).2.isCompact)
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  refine ⟨max 0 B, le_max_left _ _, fun s x hx i => ?_⟩
  have hnorm := mem_closedBall_zero_iff.mp (hB (mem_iUnion.mpr ⟨s, subset_tsupport (ψ s) hx⟩))
  exact (norm_le_pi_norm x i).trans (hnorm.trans (le_max_right _ _))

private theorem exteriorInteraction_le {k : ℕ} (m : Molecule) (Y : Configuration m)
    {x : Positions k} {y : Positions 1} {R B : ℝ} (hRB : B < R)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : R ≤ ‖y 0‖) :
    separatedExteriorInteraction m Y x y ≤ (k : ℝ) / (R - B) := by
  have hnonneg : 0 ≤ ∑ a, (m.charge a : ℝ) * invDistance (y 0) (Y.val a) :=
    Finset.sum_nonneg (fun a _ => mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr dist_nonneg))
  calc
    _ ≤ ∑ i, invDistance (y 0) (x i) := sub_le_self _ hnonneg
    _ ≤ ∑ _i : Fin k, (R - B)⁻¹ := by
      refine Finset.sum_le_sum (fun i _ => inv_anti₀ (sub_pos.mpr hRB) ?_)
      have ht := dist_triangle (y 0) (x i) (0 : Spatial)
      rw [dist_zero_right, dist_zero_right] at ht
      linarith only [ht, hy, hx i]
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem integral_exteriorInteraction_le {k : ℕ} (m : Molecule) (Y : Configuration m)
    {x : Positions k} {u : Spinor 1} (hu : testState u) {R B : ℝ} (hRB : B < R)
    (hx : ∀ i, ‖x i‖ ≤ B) (hsupp : ∀ t y, u t y ≠ 0 → R ≤ ‖y 0‖) :
    (∑ t, ∫ y, separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2) ≤ (k : ℝ) / (R - B) := by
  let C := (k : ℝ) / (R - B)
  calc
    _ ≤ ∑ t : Spins 1, C * ∫ y, ‖u t y‖ ^ 2 := by
      refine Finset.sum_le_sum (fun t _ => ?_)
      rw [← integral_const_mul]
      have hcompact : HasCompactSupport (fun y => ‖u t y‖ ^ 2) := (hu.2.1 t).2.norm.mono (by simp)
      have hpair (a : Spatial) := integrable_weighted_electron_nucleus (0 : Fin 1) a
        ((hu.2.1 t).1.continuous.norm.pow 2) hcompact
      have hintegrable : Integrable (fun y => separatedExteriorInteraction m Y x y * ‖u t y‖ ^ 2) := by
        simp only [separatedExteriorInteraction, sub_mul, Finset.sum_mul, mul_assoc]
        exact (integrable_finset_sum _ (fun i _ => hpair (x i))).sub
          (integrable_finset_sum _ (fun a _ => (hpair (Y.val a)).const_mul (m.charge a : ℝ)))
      refine integral_mono hintegrable ((continuous_compact_mass_integrable (hu.2.1 t).1.continuous
        (hu.2.1 t).2).const_mul _) (fun y => ?_)
      by_cases hy : u t y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_right (exteriorInteraction_le m Y hRB hx (hsupp t y hy)) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mass, hu.2.2, mul_one]

/-- An electron can be sent to infinity at arbitrarily small energy cost. -/
theorem fragmentGroundEnergy_succ_le (m : Molecule) (Y : Configuration m) (k : ℕ) :
    fragmentGroundEnergy m Y (k + 1) ≤ fragmentGroundEnergy m Y k := by
  suffices happrox : ∀ ε : ℝ, 0 < ε → fragmentGroundEnergy m Y (k + 1) < fragmentGroundEnergy m Y k + ε by
    by_contra! h
    have h' := happrox _ (sub_pos.mpr h)
    linarith only [h']
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨ψ, hψ, hE⟩ := exists_trial_near_fragmentGroundEnergy m Y k hδ
  obtain ⟨B, hB, hinside⟩ := exists_core_support_radius hψ
  obtain ⟨K, _, hK, _, hex⟩ := exists_annular_oneElectron_trial
  let R := B + 1 + (K + (k : ℝ)) / δ
  have hratio : 0 ≤ (K + (k : ℝ)) / δ := div_nonneg (add_nonneg hK (Nat.cast_nonneg _)) hδ.le
  have hR1 : 1 ≤ R := by dsimp [R]; linarith only [hB, hratio]
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hRB : B < R := by dsimp [R]; linarith only [hratio]
  have hR2 : R - B ≤ R ^ 2 := by
    nlinarith only [hB, mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have hkin : (R⁻¹) ^ 2 * K ≤ K / (R - B) := by
    rw [inv_pow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left hK (sub_pos.mpr hRB) hR2
  have hcost : (K + (k : ℝ)) / (R - B) < δ := by
    apply (div_lt_iff₀ (sub_pos.mpr hRB)).mpr
    have hcancel : ((K + (k : ℝ)) / δ) * δ = K + (k : ℝ) := div_mul_cancel₀ _ hδ.ne'
    dsimp only [R]
    nlinarith only [hcancel, hδ]
  obtain ⟨u, hu, hKu, hsupp⟩ := hex hR
  have hAnnular (t : Spins 1) (y : Positions 1) (hy : u t y ≠ 0) : R ≤ ‖y 0‖ := (hsupp t y hy).1
  have houtside (t : Spins 1) (y : Positions 1) (hy : u t y ≠ 0) : B < ‖y 0‖ :=
    hRB.trans_le (hAnnular t y hy)
  let f : FermionFormCore k := ⟨ψ, hψ.1, hψ.2.1⟩
  have hraw : mass (separatedProduct f.val u) = 1 := by
    change mass (separatedProduct ψ u) = 1
    rw [mass_separatedProduct, hψ.2.2, hu.2.2, mul_one]
  obtain ⟨v, hv, hve⟩ := exists_separated_trial_energy_eq m Y f hu hψ.2.2 hinside houtside hraw
  have hform := fragmentEnergyForm_separatedProduct_le m Y ψ u hψ.2.1 hu.2.1 hψ.2.2 hu.2.2
    (C := (K + (k : ℝ)) / (R - B)) (fun s x hx => by
      rw [hKu, add_div]
      exact add_le_add hkin (integral_exteriorInteraction_le m Y hu hRB (hinside s x hx) hAnnular))
  calc
    _ ≤ fragmentEnergyForm m Y (k + 1) v := fragmentGroundEnergy_le_trial m Y hv
    _ = fragmentEnergyForm m Y (k + 1) (separatedProduct ψ u) := hve
    _ ≤ fragmentEnergyForm m Y k ψ + (K + (k : ℝ)) / (R - B) := hform
    _ < _ := by dsimp only [δ] at hE hcost; linarith only [hE, hcost]

/-- The clamped fragment ground energy is nonincreasing at every occupation. -/
theorem fragmentGroundEnergy_antitone (m : Molecule) (Y : Configuration m) :
    Antitone (fragmentGroundEnergy m Y) :=
  antitone_nat_of_succ_le (fragmentGroundEnergy_succ_le m Y)

end Isomerization
