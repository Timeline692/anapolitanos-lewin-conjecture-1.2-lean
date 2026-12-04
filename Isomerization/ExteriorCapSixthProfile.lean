import Isomerization.Bridge

noncomputable section
namespace Isomerization

/-- A uniform inverse-sixth margin on an exterior cap passes to the
normalized leading profile with the same margin. -/
theorem sixthOrderProfile_le_neg_margin_on_exterior_cap
    {A : Type*} {V : Set A} (J : ℝ → A → ℝ) (F : A → ℝ) (R C δ : ℝ)
    (hApprox : ∀ r > R, ∀ e ∈ V, |r ^ (6 : ℕ) * J r e - F e| ≤ C / r)
    (hCap : ∀ r > R, ∀ e ∈ V, J r e ≤ -(δ / r ^ (6 : ℕ))) :
    ∀ e ∈ V, F e ≤ -δ := by
  intro e he
  have h := leadingCoefficientNonpositive (F e + δ) (max (R + 1) 1) C
    (fun r => r ^ (6 : ℕ) * J r e + δ) (fun r hr => ?_) (fun r hr => ?_)
  · linarith only [h]
  · rw [add_sub_add_right_eq_sub]
    exact hApprox r ((lt_add_one R).trans_le ((le_max_left _ _).trans hr)) e he
  · have hrR : R < r := (lt_add_one R).trans_le ((le_max_left _ _).trans hr)
    have hrPos : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans hr)
    calc
      _ ≤ r ^ (6 : ℕ) * (-(δ / r ^ (6 : ℕ))) + δ :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hCap r hrR e he) (pow_nonneg hrPos.le _)) _
      _ = 0 := by field_simp [hrPos.ne']; ring

end Isomerization
