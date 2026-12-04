import Isomerization.PointChargeTwoApproachEnergy

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

set_option warningAsError true

/-- Two disjoint attractive pairs, or two attractive pairs at a shared
maximum-magnitude anchor, have a common strictly negative two-radius region. -/
theorem exists_pointChargeTwoApproaches_rect_negative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Spatial) (hx : Function.Injective x) {i j k l : ι}
    (hki : k ≠ i) (hji : j ≠ i) (hjk : j ≠ k) (hli : l ≠ i) (hlk : l ≠ k)
    (hQ₁ : q i * q j < 0) (hQ₂ : q k * q l < 0) (hUpper : j = l → |q k| ≤ |q j|) :
    ∃ h > 0, ∀ r s : ℝ, 0 < r → r ≤ h → 0 < s → s ≤ h →
      pointChargeTwoApproaches x i j k l r s ∈ negativePointChargeSector q := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨δ, hδ, hSep⟩ := exists_uniform_path_layout_separation (Path.refl x)
    (fun _ => by simpa using hx)
  have hX : Pairwise fun a b => δ ≤ dist (x a) (x b) := by
    simpa using hSep 0
  let C := (∑ p : ι × ι, |q p.1 * q p.2| / (δ / 2)) / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let h := min (δ / 4) (-(q k * q l) / (C + 1)) / 2
  have hPos : 0 < h := half_pos (lt_min (by positivity) (div_pos (neg_pos.mpr hQ₂) (by positivity)))
  have hHalfLt : h < min (δ / 4) (-(q k * q l) / (C + 1)) :=
    half_lt_self (lt_min (by positivity) (div_pos (neg_pos.mpr hQ₂) (by positivity)))
  have hSmall : h ≤ δ / 4 := hHalfLt.le.trans (min_le_left _ _)
  have hBase : δ / 2 ≤ δ - 2 * h := by linarith only [hSmall]
  have hLast : q k * q l / h < -(C + 1) := by
    have hlt : h < -(q k * q l) / (C + 1) := hHalfLt.trans_le (min_le_right _ _)
    have hmul := (lt_div_iff₀ (by positivity : 0 < C + 1)).mp hlt
    apply (div_lt_iff₀ hPos).mpr
    linarith only [hmul, mul_comm h (C + 1)]
  refine ⟨h, hPos, ?_⟩
  intro r s hr hrh hs hsh
  have hδ' : 0 < δ - 2 * h := (half_pos hδ).trans_le hBase
  refine ⟨injective_pointChargeTwoApproaches x hki hji hjk hli hlk hr hs hrh hsh hδ' hX, ?_⟩
  have hE := pointChargeEnergy_twoApproaches_le q x hki hji hjk hli hlk hr hs hrh hsh hδ' hX
  have hLeft : q i * q j / r + (if j = l then q i * q k / (r + s) else 0) ≤ 0 := by
    by_cases hjl : j = l
    · rw [if_pos hjl]
      have hProd : q i * q k ≤ -(q i * q j) := calc
        _ ≤ |q i * q k| := le_abs_self _
        _ = |q i| * |q k| := abs_mul _ _
        _ ≤ |q i| * |q j| := mul_le_mul_of_nonneg_left (hUpper hjl) (abs_nonneg _)
        _ = _ := by rw [← abs_mul, abs_of_neg hQ₁]
      have hRepulsion : q i * q k / (r + s) ≤ -(q i * q j / r) := calc
        _ ≤ -(q i * q j) / (r + s) :=
          div_le_div_of_nonneg_right hProd (add_nonneg hr.le hs.le)
        _ ≤ -(q i * q j) / r :=
          div_le_div_of_nonneg_left (neg_nonneg.mpr hQ₁.le) hr (by linarith only [hs])
        _ = _ := neg_div _ _
      linarith only [hRepulsion]
    · simp only [if_neg hjl, add_zero]
      exact div_nonpos_of_nonpos_of_nonneg hQ₁.le hr.le
  have hRight : q k * q l / s ≤ q k * q l / h := by
    have hDiv := div_le_div_of_nonneg_left (neg_nonneg.mpr hQ₂.le) hs hsh
    simpa only [neg_div, neg_neg] using neg_le_neg hDiv
  have hRest : (∑ p : ι × ι, |q p.1 * q p.2| / (δ - 2 * h)) / 2 ≤ C := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hδ) hBase
  change pointChargeEnergy q (pointChargeTwoApproaches x i j k l r s) < 0
  linarith only [hE, hLeft, hRight, hRest, hLast]

end Isomerization
