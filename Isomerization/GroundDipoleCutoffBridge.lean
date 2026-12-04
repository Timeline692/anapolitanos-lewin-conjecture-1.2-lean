import Isomerization.DispersionStrictPositivity
import Isomerization.RigidDecoupledCutoffEnergy
import Isomerization.GroundKineticSpan

open MeasureTheory Filter
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 3800000 in
/-- The cutoff decoupled excess of each fixed vector in the actual product ground
span has inverse-seventh decay, with the coefficient norm absorbed in the constant. -/
theorem exists_fullProductGroundSpan_cutoff_energy_le_inv_seventh
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons)
    (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons)
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (u : fullProductFormDomain S)
    (hu : fullProductAmbientEmbedding S u ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ} (hR : 0 < R),
      let T := fullProductScaledGroundBallFormCutoff S 0 0 hR
      ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (T u) (T u)‖ ≤ C * R⁻¹ ^ 7 := by
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))
  obtain ⟨a, ha⟩ := exists_fullProductGroundBasisFamilyLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  obtain ⟨z, hz, _⟩ := exists_fullProductGroundSpan_coefficients m₁ Y₁ m₂ Y₂ S hb₁ hb₂ ⟨_, hu⟩
  have huSum : u = ∑ i, z i • a i := by
    apply fullProductAmbientEmbedding_injective S
    rw [map_sum]
    simp_rw [map_smul, ha]
    exact hz.symm
  let t : ℝ := max 1 ‖z‖
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let z₀ : PiLp 2 (fun _ : I × J => ℂ) := (↑t⁻¹ : ℂ) • z
  have hz₀ : ‖z₀‖ ≤ 1 := by
    change ‖(↑t⁻¹ : ℂ) • z‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      inv_mul_eq_div]
    exact (div_le_one ht).mpr (le_max_right _ _)
  have huScale : u = (t : ℂ) • ∑ i, z₀ i • a i := by
    rw [huSum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hti : (t : ℂ) * (↑t⁻¹ : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ ht.ne'
    simp only [z₀, PiLp.smul_apply, smul_eq_mul, smul_smul, ← mul_assoc, hti, one_mul]
  obtain ⟨C, hC, hBound⟩ :=
    exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_sum_le_inv_seventh_rigid_uniform
      (ι := I × J) m₁ Y₁ m₂ Y₂ S hn₁ hZ₁ hn₂ hZ₂ (τ := 1) zero_lt_one
  have hId (m : Molecule) (Y : Configuration m) :
      translate m 0 (rotateConfiguration m (LinearIsometryEquiv.refl ℝ Spatial) Y) = Y := by
    apply Subtype.ext
    funext i
    change (rotateConfiguration m (LinearIsometryEquiv.refl ℝ Spatial) Y).val i + 0 = Y.val i
    simp
  let v (i : I × J) := coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i.1
  let w (i : I × J) := coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ i.2
  refine ⟨t ^ 2 * C, mul_nonneg (sq_nonneg _) hC, ?_⟩
  intro R hR
  let T := fullProductScaledGroundBallFormCutoff S 0 0 hR
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
  let u₀ : fullProductFormDomain S := ∑ i, z₀ i • a i
  have hb := hBound (LinearIsometryEquiv.refl ℝ Spatial) (LinearIsometryEquiv.refl ℝ Spatial)
    0 0 (r := R) (R := R) hR (by rw [one_mul]) hR v w a z₀ z₀
  dsimp only at hb
  rw [hId m₁ Y₁, hId m₂ Y₂] at hb
  have h₀ : ‖F (T u₀) (T u₀)‖ ≤ C * R⁻¹ ^ 7 := hb hz₀ hz₀
    (fun i => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i.1)
    (fun i => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ i.2)
    (fun i => by simpa only [v, w, formEmbedding_coulombGroundBasisFormOfBinding] using ha i)
  change ‖F (T u) (T u)‖ ≤ _
  calc
    _ = t ^ 2 * ‖F (T u₀) (T u₀)‖ := by
      rw [show u = (t : ℂ) • u₀ from huScale]
      simp only [map_smul, map_smulₛₗ, ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul,
        starRingEnd_apply, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₀ (sq_nonneg t)

/-- Cutoff times a smooth multiplier has bounded value,
first coordinate derivatives, and second coordinate derivatives. -/
theorem exists_scaledProductBallCutoff_mul_bounds
    (φ : Positions n → ℝ) (hφ : ContDiff ℝ ∞ φ) {R : ℝ} (hR : 0 < R) :
    let g (x : Positions n) := scaledProductBallCutoff 0 R x * φ x
    ContDiff ℝ ∞ g ∧ ∃ A D L : ℝ,
      (∀ x, ‖g x‖ ≤ A) ∧
      (∀ x i j, ‖cutoffSlope g i j x‖ ≤ D) ∧
      (∀ x i j, ‖cutoffCurvature g i j x‖ ≤ L) := by
  let g (x : Positions n) := scaledProductBallCutoff 0 R x * φ x
  have hg : ContDiff ℝ ∞ g := (scaledProductBallCutoff_contDiff 0 R).mul hφ
  have hc : HasCompactSupport g := (scaledProductBallCutoff_compact 0 hR).mul_right
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hg.continuous
  have hSlope (p : Fin n × Fin 3) : ∃ C : ℝ, ∀ x, ‖cutoffSlope g p.1 p.2 x‖ ≤ C :=
    (hc.fderiv_apply ℝ (coordinateDirection p.1 p.2)).exists_bound_of_continuous
      (cutoffSlope_contDiff hg p.1 p.2).continuous
  have hCurvature (p : Fin n × Fin 3) : ∃ C : ℝ, ∀ x, ‖cutoffCurvature g p.1 p.2 x‖ ≤ C :=
    ((hc.fderiv_apply ℝ (coordinateDirection p.1 p.2)).fderiv_apply ℝ
      (coordinateDirection p.1 p.2)).exists_bound_of_continuous
      (cutoffSlope_contDiff (cutoffSlope_contDiff hg p.1 p.2) p.1 p.2).continuous
  choose C hC using hSlope
  choose B hB using hCurvature
  refine ⟨hg, A, ∑ p, ‖C p‖, ∑ p, ‖B p‖, hA, ?_, ?_⟩
  · intro x i j
    exact (hC (i, j) x).trans ((le_abs_self (C (i, j))).trans
      (Finset.single_le_sum (fun p _ => norm_nonneg (C p)) (Finset.mem_univ (i, j))))
  · intro x i j
    exact (hB (i, j) x).trans ((le_abs_self (B (i, j))).trans
      (Finset.single_le_sum (fun p _ => norm_nonneg (B p)) (Finset.mem_univ (i, j))))

set_option maxHeartbeats 1800000 in
/-- Cutting off a form-domain representative of a multiplier source agrees
with applying the bounded cutoff times the multiplier to the original state. -/
theorem fullProductScaledGroundBallFormCutoff_of_multiplier_rep
    (S : Finset (Fin n)) (φ : Positions n → ℝ) (u w : fullProductFormDomain S)
    (hRep : ∀ s, (fullProductAmbientEmbedding S w s : Positions n → ℂ) =ᵐ[volume]
      fun x => φ x • fullProductAmbientEmbedding S u s x)
    {R : ℝ} (hR : 0 < R) :
    let g (x : Positions n) := scaledProductBallCutoff 0 R x * φ x
    ∀ (hg : ContDiff ℝ ∞ g)
      (hPerm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, g (x ∘ p) = g x)
      {A D : ℝ} (hA : ∀ x, ‖g x‖ ≤ A) (hD : ∀ x i j, ‖cutoffSlope g i j x‖ ≤ D),
      fullProductScaledGroundBallFormCutoff S 0 0 hR w =
        fullProductScalarMultiplier S g hg hPerm hA hD u := by
  intro g hg hPerm A D hA hD
  apply fullProductAmbientEmbedding_injective S
  rw [fullProductScaledGroundBallFormCutoff_ambient]
  have hc : (fun i : Fin n => if i ∈ S then (0 : Spatial) else 0) = (0 : Positions n) := by
    funext i
    simp
  rw [hc]
  apply PiLp.ext
  intro s
  apply Lp.ext
  filter_upwards [ambientScaledProductBallCutoff_ae 0 R (fullProductAmbientEmbedding S w) s,
    hRep s, fullProductScalarMultiplier_ambientEmbedding_ae S g hg hPerm hA hD u s] with x hCut hx hGraph
  rw [hCut, hx, hGraph]
  exact (mul_smul _ _ _).symm

end Isomerization
