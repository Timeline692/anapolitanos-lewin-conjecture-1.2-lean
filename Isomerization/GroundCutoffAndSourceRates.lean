import Isomerization.FullProductGroundCutoffTail
import Isomerization.GroundDipoleSourceTail

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 1800000 in
/-- The actual translated product ground span has one inverse-radius cutoff
bound over arbitrary centers and cutoff radii. -/
theorem exists_fullProductAmbientGroundSpan_scaledCutoff_invRadius
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card) (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c₁ c₂ : Spatial) {R : ℝ}, 0 < R →
      ∀ (hb₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
        (hb₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card))
        (p : fullProductAmbientGroundSpan m₁ (translate m₁ c₁ Z₁) m₂ (translate m₂ c₂ Z₂) S hb₁ hb₂),
        ‖ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R p.val - p.val‖ ≤
          (B / R) * ‖p‖ := by
  obtain ⟨a, K, ha, hK, hCut⟩ :=
    exists_fullProductAmbientGroundSpan_scaledCutoff_error m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  refine ⟨K / a, div_nonneg hK ha.le, ?_⟩
  intro c₁ c₂ R hR hb₁ hb₂ p
  have hExp : Real.exp (-a * R) ≤ (1 / a) / R := by
    have h := scaledProductBallCutoff_exp_le_inv_radius hR (show 0 < 16 * a by positivity)
    have he : -(16 * a) * (R / 16) = -a * R := by ring
    have hc : 16 / (16 * a) = 1 / a := by field_simp
    simpa only [he, hc] using h
  refine (hCut c₁ c₂ hR hb₁ hb₂ p).trans ?_
  calc
    _ ≤ (K * ((1 / a) / R)) * ‖p‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hK) (norm_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, one_mul, mul_assoc]

set_option maxHeartbeats 1800000 in
/-- Inverse-radius tail and physical norm bounds for the exact uncut double
dipole sources of a fixed finite family. The same sources work at every cutoff radius. -/
theorem exists_uniform_groundDipoleSource_scaledCutoff_invRadius
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (v i)) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧
      ∀ (c : Positions n) (e : Spatial), ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ),
        ∃ w : FermionAmbientL2 n,
          (∀ s, (w s : Positions n → ℂ) =ᵐ[MeasureTheory.volume]
            groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
          ‖w‖ ≤ M * ‖z‖ ∧ ∀ {R : ℝ}, 0 < R →
            ‖w - ambientScaledProductBallCutoff c R w‖ ≤ (A / R) * ‖z‖ := by
  obtain ⟨a, M, ha, hM, hSource⟩ := exists_uniform_groundDipoleSource_scaledProductPhysicalCutoff_tail
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂ d₁ d₂ u v hu hv
  refine ⟨M * (16 / a), M, by positivity, hM, ?_⟩
  intro c e he z
  obtain ⟨w, hw, hNorm, hTail⟩ := hSource c e he z
  refine ⟨w, hw, hNorm, ?_⟩
  intro R hR
  refine (hTail hR).trans ?_
  calc
    _ ≤ (M * ((16 / a) / R)) * ‖z‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (scaledProductBallCutoff_exp_le_inv_radius hR ha) hM) (norm_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_assoc]

set_option maxHeartbeats 450000 in
/-- Uniform physical dipole source and tail bounds on unit coefficient vectors. -/
theorem exists_uniform_groundDipoleSource_scaledCutoff_unit_invRadius
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ (n - S.card) (v i)) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧
      ∀ (c : Positions n) (e : Spatial), ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
        ∃ w : FermionAmbientL2 n,
          (∀ s, (w s : Positions n → ℂ) =ᵐ[MeasureTheory.volume]
            groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
          ‖w‖ ≤ M ∧ ∀ {R : ℝ}, 0 < R →
            ‖w - ambientScaledProductBallCutoff c R w‖ ≤ A / R := by
  obtain ⟨A, M, hA, hM, hFamily⟩ :=
    @exists_uniform_groundDipoleSource_scaledCutoff_invRadius n ι _ m₁ Z₁ m₂ Z₂ S
      hn₁ hn₂ hZ₁ hZ₂ d₁ d₂ u v hu hv
  refine ⟨A, M, hA, hM, ?_⟩
  intro c e he z hz
  refine (hFamily c e he z).imp ?_
  intro w hw
  refine ⟨hw.1, hw.2.1.trans_eq ((congrArg (fun x : ℝ => M * x) hz).trans (mul_one M)), ?_⟩
  intro R hR
  exact (hw.2.2 hR).trans_eq ((congrArg (fun x : ℝ => (A / R) * x) hz).trans (mul_one (A / R)))

end Isomerization
