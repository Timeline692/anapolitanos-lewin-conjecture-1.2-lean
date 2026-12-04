import Isomerization.PhysicalMassInverseDifference

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

/-- Construct the interacting reduced inverse on the same graph as a given
decoupled inverse. A perturbation bounded in physical mass preserves graph
coercivity as soon as its size is smaller than the decoupled mass gap. -/
theorem exists_physicalPerturbedWeakInverse
    {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : D →L[ℂ] H) (B B₀ : D →L⋆[ℂ] D →L[ℂ] ℂ) (U₀ : H →L[ℂ] D)
    {g κ δ : ℝ} (hg : 0 < g) (hκ : 0 < κ) (hδ : 0 ≤ δ) (hδg : δ < g)
    (hAdj : ∀ x y, conj (B x y) = B y x)
    (hMass : ∀ v, g * ‖J v‖ ^ 2 ≤ (B₀ v v).re)
    (hGraph : ∀ v, κ * ‖v‖ ^ 2 ≤ (B₀ v v).re)
    (hSolve₀ : ∀ f v, B₀ v (U₀ f) = inner ℂ (J v) f)
    (hDiff : ∀ x y, ‖B x y - B₀ x y‖ ≤ δ * ‖J x‖ * ‖J y‖) :
    ∃ U : H →L[ℂ] D, (∀ f v, B v (U f) = inner ℂ (J v) f) ∧
      ‖J.comp U‖ ≤ (g - δ)⁻¹ ∧ ‖J.comp U - J.comp U₀‖ ≤ δ / ((g - δ) * g) := by
  let γ := g - δ
  let a := 1 - δ / g
  have hγ : 0 < γ := sub_pos.mpr hδg
  have ha : 0 < a := sub_pos.mpr ((div_lt_one hg).mpr hδg)
  have hLower (v : D) : (B₀ v v).re - δ * ‖J v‖ ^ 2 ≤ (B v v).re := by
    have hAbs : ‖B₀ v v - B v v‖ ≤ δ * ‖J v‖ ^ 2 := by
      rw [norm_sub_rev, pow_two, ← mul_assoc]
      exact hDiff v v
    have h := (Complex.re_le_norm (B₀ v v - B v v)).trans hAbs
    rw [Complex.sub_re] at h
    linarith only [h]
  have hM (v : D) : γ * ‖J v‖ ^ 2 ≤ (B v v).re := calc
    _ ≤ (B₀ v v).re - δ * ‖J v‖ ^ 2 := by
      dsimp only [γ]
      rw [sub_mul]
      exact sub_le_sub_right (hMass v) _
    _ ≤ _ := hLower v
  have hG (v : D) : a * κ * ‖v‖ ^ 2 ≤ (B v v).re := by
    have h := mul_le_mul_of_nonneg_left (hMass v) (div_nonneg hδ hg.le)
    have he : δ / g * (g * ‖J v‖ ^ 2) = δ * ‖J v‖ ^ 2 := by field_simp [hg.ne']
    rw [he] at h
    calc
      _ ≤ a * (B₀ v v).re := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hGraph v) ha.le
      _ ≤ (B₀ v v).re - δ * ‖J v‖ ^ 2 := by dsimp only [a]; rw [sub_mul, one_mul]; exact sub_le_sub_left h _
      _ ≤ _ := hLower v
  have haκ := mul_pos ha hκ
  let U := coerciveWeakSolution J B haκ hG
  have hU (f : H) (v : D) : B v (U f) = inner ℂ (J v) f :=
    coerciveWeakSolution_spec J B haκ hG hAdj f v
  exact ⟨U, hU, norm_physicalWeakInverse_le_of_massGap J B U hγ hM hU,
    norm_physicalWeakInverse_sub_le_of_mass_formBound J B B₀ U U₀ hγ hg hδ hM hMass hU hSolve₀ hDiff⟩

end Isomerization
