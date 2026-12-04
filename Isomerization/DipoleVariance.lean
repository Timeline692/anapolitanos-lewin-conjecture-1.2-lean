import Isomerization.Coulomb
import Isomerization.NeutralChargeMultipoles
import Isomerization.Spectral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Nullity of dipole level sets and its consequence for weighted dipole variance. -/

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

private theorem ae_linearMap_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0) (a : ℝ) :
    ∀ᵐ x ∂μ, L x ≠ a := by
  let A := (affineSpan ℝ ({a} : Set ℝ)).comap L.toAffineMap
  have hA : A ≠ ⊤ := by
    intro h
    have hzero : L 0 = a := by
      have hmem : (0 : E) ∈ A := by rw [h]; trivial
      exact (AffineSubspace.mem_affineSpan_singleton ..).mp hmem
    have hall (x : E) : L x = a := by
      have hmem : x ∈ A := by rw [h]; trivial
      exact (AffineSubspace.mem_affineSpan_singleton ..).mp hmem
    apply hL
    ext x
    simpa using (hall x).trans hzero.symm
  rw [ae_iff]
  convert Measure.addHaar_affineSubspace μ A hA using 1
  congr 1
  ext x
  change (¬ L x ≠ a) ↔ L x ∈ affineSpan ℝ ({a} : Set ℝ)
  rw [not_ne_iff, AffineSubspace.mem_affineSpan_singleton]

private def electronSumPairing (n : ℕ) (z : Spatial) : Positions n →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (innerSL ℝ z).toLinearMap.comp (LinearMap.proj i)

private theorem electronSumPairing_apply {n : ℕ} (z : Spatial) (x : Positions n) :
    electronSumPairing n z x = ⟪z, ∑ i, x i⟫_ℝ := by
  simp [electronSumPairing, LinearMap.sum_apply, inner_sum]

private theorem electronSumPairing_ne_zero {n : ℕ} (hn : 0 < n) {z : Spatial} (hz : z ≠ 0) :
    electronSumPairing n z ≠ 0 := by
  classical
  let i : Fin n := ⟨0, hn⟩
  let x : Positions n := Pi.single i z
  have hx : ∑ j, x j = z := by simp [x]
  intro h
  have hval : electronSumPairing n z x = 0 := by rw [h]; rfl
  rw [electronSumPairing_apply, hx, real_inner_self_eq_norm_sq] at hval
  exact hz (norm_eq_zero.mp (pow_eq_zero hval))

/-- Dipole interaction coefficient between two fragments with fixed nuclear dipoles
and electronic coordinates in their respective frames. -/
def electronicDipoleInteraction {n k : ℕ} (e d₁ d₂ : Spatial)
    (p : Positions n × Positions k) : ℝ :=
  dipoleDipoleCoefficient e (d₁ - ∑ i, p.1 i) (d₂ - ∑ j, p.2 j)

theorem continuous_electronicDipoleInteraction {n k : ℕ} (e d₁ d₂ : Spatial) :
    Continuous (electronicDipoleInteraction (n := n) (k := k) e d₁ d₂) := by
  have hx (i : Fin n) : Continuous (fun p : Positions n × Positions k => p.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hy (j : Fin k) : Continuous (fun p : Positions n × Positions k => p.2 j) :=
    (continuous_apply j).comp continuous_snd
  have hd₁ : Continuous (fun p : Positions n × Positions k => d₁ - ∑ i, p.1 i) :=
    continuous_const.sub (continuous_finset_sum _ (fun i _ => hx i))
  have hd₂ : Continuous (fun p : Positions n × Positions k => d₂ - ∑ j, p.2 j) :=
    continuous_const.sub (continuous_finset_sum _ (fun j _ => hy j))
  unfold electronicDipoleInteraction dipoleDipoleCoefficient
  exact (hd₁.inner hd₂).sub
    ((continuous_const.mul (continuous_const.inner hd₁)).mul (continuous_const.inner hd₂))

/-- Every real level of the dipole interaction is a null set when both fragments
contain an electron and the separation direction is a unit vector. -/
theorem ae_electronicDipoleInteraction_ne {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (e d₁ d₂ : Spatial) (he : ‖e‖ = 1) (a : ℝ) :
    ∀ᵐ p : Positions n × Positions k, electronicDipoleInteraction e d₁ d₂ p ≠ a := by
  classical
  have he₀ : e ≠ 0 := by
    intro h
    simp [h] at he
  have he₁ : (innerSL ℝ e).toLinearMap e = 1 := by
    simp [real_inner_self_eq_norm_sq, he]
  have hm : MeasurableSet {p : Positions n × Positions k |
      electronicDipoleInteraction e d₁ d₂ p ≠ a} :=
    (measurableSet_eq_fun (continuous_electronicDipoleInteraction e d₁ d₂).measurable
      measurable_const).compl
  change ∀ᵐ p ∂(volume : Measure (Positions n)).prod (volume : Measure (Positions k)), _
  apply (Measure.ae_prod_iff_ae_ae hm).2
  apply (Measure.ae_ae_comm hm).2
  filter_upwards [ae_linearMap_ne volume _ (electronSumPairing_ne_zero hk he₀) ⟪e, d₂⟫_ℝ] with y hy
  let v : Spatial := d₂ - ∑ j, y j
  have hv : v ≠ 0 := by
    intro h
    have hd : d₂ = ∑ j, y j := sub_eq_zero.mp h
    exact hy (by rw [electronSumPairing_apply, ← hd])
  let w : Spatial := v - (3 * ⟪e, v⟫_ℝ) • e
  have hw : w ≠ 0 := by
    intro h
    have hinv := Spectral.dipole_inverse_left (innerSL ℝ e).toLinearMap e he₁ v
    change w - ((3 / 2 : ℝ) * (innerSL ℝ e).toLinearMap w) • e = v at hinv
    exact hv (by simpa [h] using hinv.symm)
  filter_upwards [ae_linearMap_ne volume _ (electronSumPairing_ne_zero hn hw)
    (⟪w, d₁⟫_ℝ - a)] with x hx
  intro h
  change dipoleDipoleCoefficient e (d₁ - ∑ i, x i) v = a at h
  have hrewrite (u : Spatial) : dipoleDipoleCoefficient e u v = ⟪w, u⟫_ℝ := by
    unfold dipoleDipoleCoefficient w
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm v u]
    ring
  rw [hrewrite, inner_sub_right] at h
  apply hx
  rw [electronSumPairing_apply]
  linarith

/-- Every nontrivial nonnegative density has a positive integral against the
integrable squared deviation from any fixed dipole level. -/
theorem electronicDipoleInteraction_centered_sq_integral_pos {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (e d₁ d₂ : Spatial) (he : ‖e‖ = 1) (a : ℝ)
    (ρ : Positions n × Positions k → ℝ) (hρ : 0 ≤ᵐ[volume] ρ)
    (hρ_ne : ¬ (ρ =ᵐ[volume] 0))
    (hi : Integrable (fun p => (electronicDipoleInteraction e d₁ d₂ p - a) ^ 2 * ρ p)) :
    0 < ∫ p, (electronicDipoleInteraction e d₁ d₂ p - a) ^ 2 * ρ p := by
  let f : Positions n × Positions k → ℝ :=
    fun p => (electronicDipoleInteraction e d₁ d₂ p - a) ^ 2 * ρ p
  have hf : 0 ≤ᵐ[volume] f := by
    filter_upwards [hρ] with p hp
    exact mul_nonneg (sq_nonneg _) hp
  refine lt_of_le_of_ne (integral_nonneg_of_ae hf) (Ne.symm ?_)
  intro h
  apply hρ_ne
  have hzero : f =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae hf hi).mp h
  filter_upwards [hzero, ae_electronicDipoleInteraction_ne hn hk e d₁ d₂ he a] with p hp hne
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne))

/-- Squared-modulus density form of strict positivity for a nonzero wavefunction. -/
theorem electronicDipoleInteraction_centered_sq_integral_norm_pos {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (e d₁ d₂ : Spatial) (he : ‖e‖ = 1) (a : ℝ)
    (ψ : Positions n × Positions k → ℂ) (hψ : ¬ (ψ =ᵐ[volume] 0))
    (hi : Integrable (fun p => (electronicDipoleInteraction e d₁ d₂ p - a) ^ 2 * ‖ψ p‖ ^ 2)) :
    0 < ∫ p, (electronicDipoleInteraction e d₁ d₂ p - a) ^ 2 * ‖ψ p‖ ^ 2 := by
  refine electronicDipoleInteraction_centered_sq_integral_pos hn hk e d₁ d₂ he a
    (fun p => ‖ψ p‖ ^ 2) (Filter.Eventually.of_forall fun p => sq_nonneg _) ?_ hi
  intro heq
  apply hψ
  filter_upwards [heq] with p hp
  exact norm_eq_zero.mp (pow_eq_zero hp)

end Isomerization
