import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Isomerization

set_option warningAsError true

/-- A square-root cutoff allows insertion of a new opposite pair at
distance proportional to the square root of the old pair distance.
The remaining centres can stay at the inherited far separation, and
the total transport cost is below half of the old sixth-order margin. -/
theorem exists_chargedInsertion_scales (P n G L γ : ℝ)
    (hP : 0 ≤ P) (hG : 1 ≤ G) (hγ : 0 < γ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ s ≥ S,
      let radius := 4 * Real.sqrt s
      let distance := (17 + 64 * P) * Real.sqrt s
      let far := s ^ (24 : ℕ) / 16
      0 < radius ∧ 4 * radius < distance ∧ 4 * radius < far ∧ distance ≤ 3 * far ∧
      16 * radius * P ≤ distance ∧ 2 * s ≤ far ∧ L ≤ distance ∧ G * distance ≤ s / 2 ∧
      (n + 1) * (4 / far) * P < γ / (2 * s ^ (6 : ℕ)) := by
  let K := 17 + 64 * P
  let C := 128 * (n + 1) * P / γ
  let M := max 8 (max (2 * G * K) (max L (C + 1)))
  have hK : 17 ≤ K := by dsimp only [K]; linarith only [hP]
  have hM : 8 ≤ M := le_max_left _ _
  have hML : L ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMC : C + 1 ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMK : 2 * G * K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨M ^ (2 : ℕ), by nlinarith only [hM, sq_nonneg (M - 8)], ?_⟩
  intro s hs radius distance far
  let v := Real.sqrt s
  have hv : M ≤ v := Real.le_sqrt_of_sq_le hs
  have hPosV : 0 < v := by linarith only [hM, hv]
  have hPosS : 0 < s := (pow_pos (by linarith only [hM]) _).trans_le hs
  have hSq : v ^ (2 : ℕ) = s := Real.sq_sqrt hPosS.le
  have hsBig : 32 ≤ s := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) (hM.trans hv) 2
    rw [hSq] at h
    norm_num at h
    linarith only [h]
  have hs₁ : 1 ≤ s := by linarith only [hsBig]
  have hvS : v ≤ s := by nlinarith only [hSq, hM, hv, sq_nonneg (v - 8)]
  have hDist : G * distance ≤ s / 2 := by
    change G * (K * v) ≤ s / 2
    have h := mul_le_mul_of_nonneg_right (hMK.trans hv) hPosV.le
    rw [← pow_two, hSq] at h
    linarith only [h]
  have hFar : 2 * s ≤ far := by
    change 2 * s ≤ s ^ (24 : ℕ) / 16
    have h := (mul_le_mul_of_nonneg_right hsBig hPosS.le).trans
      (show s * s ≤ s ^ (24 : ℕ) by rw [← pow_two]; exact pow_le_pow_right₀ hs₁ (by decide))
    linarith only [h]
  have hDistPos : 0 < distance := mul_pos (by linarith only [hK]) hPosV
  have hDistSmall : distance ≤ s / 2 := (le_mul_of_one_le_left hDistPos.le hG).trans hDist
  have hRadDist : 4 * radius < distance := by
    change 4 * (4 * v) < K * v
    nlinarith only [mul_lt_mul_of_pos_right (show 16 < K by linarith only [hK]) hPosV]
  refine ⟨mul_pos (by norm_num) hPosV, hRadDist, ?_, ?_, ?_, hFar, ?_, hDist, ?_⟩
  · linarith only [hRadDist, hDistSmall, hFar, hPosS]
  · linarith only [hDistSmall, hFar, hPosS]
  · change 16 * (4 * v) * P ≤ K * v
    have h := mul_le_mul_of_nonneg_right (show 64 * P ≤ K by dsimp only [K]; linarith) hPosV.le
    linarith only [h]
  · exact (hML.trans hv).trans (le_mul_of_one_le_left hPosV.le (by linarith only [hK]))
  · have hLarge : C < s ^ (18 : ℕ) :=
      ((lt_add_one C).trans_le (hMC.trans (hv.trans hvS))).trans_le
        (by simpa only [pow_one] using pow_le_pow_right₀ hs₁ (by decide : 1 ≤ (18 : ℕ)))
    have hSmall := (div_lt_iff₀ hγ).1 hLarge
    change (n + 1) * (4 / (s ^ (24 : ℕ) / 16)) * P < γ / (2 * s ^ (6 : ℕ))
    have hPow : s ^ (24 : ℕ) = s ^ (18 : ℕ) * s ^ (6 : ℕ) := by rw [← pow_add]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * s ^ (6 : ℕ))).2
    have hMul : (n + 1) * (4 / (s ^ (24 : ℕ) / 16)) * P * (2 * s ^ (6 : ℕ)) =
        128 * (n + 1) * P / s ^ (18 : ℕ) := by
      rw [hPow]
      field_simp [hPosS.ne']
      ring
    rw [hMul]
    exact (div_lt_iff₀ (pow_pos hPosS _)).2 (by simpa only [mul_comm (s ^ (18 : ℕ)) γ] using hSmall)

end Isomerization
