import Isomerization.ExteriorCapCylinder

open Set

namespace Isomerization

/-- When the lower permanent coefficients vanish, a sixth-order shell
margin yields an exterior cylinder through the limiting angular profile. -/
theorem exists_exteriorCapCylinder_of_sixthOrder_margin
    {A X : Type*} [TopologicalSpace A] [FirstCountableTopology A] [CompactSpace A]
    [LocPathConnectedSpace A] [TopologicalSpace X] {R₀ κ : ℝ}
    (hR₀ : 0 < R₀) (hκ : 0 < κ) (realize : Ici R₀ × A → X) (hRealize : Continuous realize)
    (E : X → ℝ) (D : ℝ) (anchor : X) (J : ℝ → A → ℝ) {H : A → ℝ} (hH : Continuous H) (C : ℝ)
    (hApprox : ∀ r : Ici R₀, ∀ e, |r.val ^ 6 * J r.val e - H e| ≤ C / r.val)
    (hEnergy : ∀ (r : Ici R₀) e, 1 ≤ r.val → E (realize (r, e)) - D ≤ J r.val e)
    (hShell : ∀ r : Ici R₀, ∃ e, r.val ^ 6 * J r.val e ≤ -κ ∧
      JoinedIn {x | E x < D} anchor (realize (r, e))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, max R₀ 1 ≤ R ∧ ∃ V : Set A,
      IsOpen V ∧ IsPathConnected V ∧
      ∀ r : Ici R₀, R < r.val → ∀ e ∈ V,
        J r.val e ≤ -(δ / r.val ^ 6) ∧ JoinedIn {z | E z < D} anchor (realize (r, e)) := by
  let η := κ / 2
  have hη : 0 < η := half_pos hκ
  have hκEq : 2 * η = κ := by dsimp [η]; ring
  have hDistant (T : ℝ) : ∃ q : Ici R₀ × A,
      T < q.1.val ∧ H q.2 ≤ -η ∧ JoinedIn {z | E z < D} anchor (realize q) := by
    let r : Ici R₀ := ⟨max (max R₀ (T + 1)) (C / η), by
      change R₀ ≤ max (max R₀ (T + 1)) (C / η)
      exact (le_max_left _ _).trans (le_max_left _ _)⟩
    have hRpos := hR₀.trans_le r.property
    have hFar : T < r.val := (lt_add_one T).trans_le ((le_max_right _ _).trans (le_max_left _ _))
    have hErr : C / r.val ≤ η := by
      have hc : C ≤ r.val * η := (div_le_iff₀ hη).mp (le_max_right _ _)
      exact (div_le_iff₀ hRpos).mpr (by simpa only [mul_comm] using hc)
    obtain ⟨e, hJ, hPath⟩ := hShell r
    have he : H e ≤ -η := by linarith only [hJ, hErr, hκEq, (abs_le.mp (hApprox r e)).1]
    exact ⟨(r, e), hFar, he, hPath⟩
  obtain ⟨e₀, he₀, hHit⟩ :=
    exists_negative_accumulation_of_distant_directions realize E D hH hη anchor hDistant
  have hUpper (r : Ici R₀) (_ : 1 ≤ r.val) (e : A) : r.val ^ 6 * J r.val e ≤ H e + C / r.val :=
    by linarith only [(abs_le.mp (hApprox r e)).2]
  obtain ⟨δ, hδ, R, hR, V, hV, _, hConnected, hCylinder⟩ :=
    exists_exterior_capCylinder_of_negative_leading realize hRealize E D C
      (fun p => J p.1.val p.2) hH he₀ 6 le_rfl hUpper hEnergy anchor hHit
  exact ⟨δ, hδ, R, hR, V, hV, hConnected, hCylinder⟩

end Isomerization
