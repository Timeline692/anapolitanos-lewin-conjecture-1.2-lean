import Isomerization.GroundMixedQuadrupoleReferenceReturn
import Isomerization.GroundQuadrupoleZeroEnergyReturn
import Isomerization.GroundNeutralFrozenQuinticEnergyReturn
import Isomerization.GroundMixedQuadrupoleProductConnectivity

open MeasureTheory Metric Set
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
/-- A frozen cap ray reaches a prescribed mixed quadrupole reference from
a negative quartic angle or from a zero with a buffered sixth-order exit. -/
theorem joinedIn_groundFrozenMixedQuadrupoleReference_of_positive_tests
    {n : ℕ} {a b i j c d : Type*} [Fintype a] [Fintype b] [Fintype i] [Fintype j] [Fintype c] [Fintype d]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z : ∀ a, Configuration (nuclearFragment m ν a))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (ψ : a × b → ℂ) (hψ : ψ ≠ 0) (Ltest Rtest : M →ₗ[ℝ] ℝ)
    (f : i → sobolevGraphClosure S.card) (g : j → sobolevGraphClosure (n - S.card))
    (z : c → i → ℂ) (w : d → j → ℂ) (α : c → ℝ) (β : d → ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Z false) _ (u l))
    (hv : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Z true) _ (v l))
    (hf : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) (Z false) _ (f l))
    (hg : ∀ l, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) (Z true) _ (g l))
    (hA : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false (Z false)) Ltest u).PosDef)
    (hB : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true (Z true)) Rtest v).PosDef)
    (hDipole₁ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false (Z false))
      (fun l : a × b => u l.1) ψ ψ)
    (hDipole₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true (Z true))
      (fun l : a × b => v l.2) 1 1)
    (hMeanDipole₁ : (∫ x, (∑ l, α l * fragmentCoefficientDensity f (z l) x) •
      bodyFrameChargeDipole m ν false (Z false) x) = 0)
    (hMeanDipole₂ : (∫ x, (∑ l, β l * fragmentCoefficientDensity g (w l) x) •
      bodyFrameChargeDipole m ν true (Z true) x) = 0)
    (hMean₁ : 0 < Ltest (∫ x, (∑ l, α l * fragmentCoefficientDensity f (z l) x) •
      bodyFrameChargeQuadrupole m ν false (Z false) x))
    (hMean₂ : 0 < Rtest (∫ x, (∑ l, β l * fragmentCoefficientDensity g (w l) x) •
      bodyFrameChargeQuadrupole m ν true (Z true) x))
    {L₀ L : ℝ} (Y : Spatial → Configuration m)
    (hShape : ∀ y, L₀ < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (Y y) ν a =
      translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Z a))
    (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m) (hF : Continuous F)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (F p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Z a)))
    (D C₁ C₂ T : ℝ) (a₀ : Configuration m) (e₀ : UnitSpatialSphere)
    (V : SpatialSO3) (hV : axis e₀ V = thirdAxis) (U₁ : Frames)
    (hAnchor : ∀ r > T, JoinedIn {W | groundEnergy m W < D} a₀ (Y (r • e₀.val)))
    (rRef : Ici L) (hrRef : 1 ≤ rRef.val) :
    let H (U : Frames) := (bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry (Z false))
      (rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry (Z true)) S
      (fun l : a × b => rotateClosedForm S.card U.1.toIsometry (u l.1))
      (fun l : a × b => rotateClosedForm (n - S.card) U.2.toIsometry (v l.2))
      ψ ψ thirdAxis.val 4).re
    let P := mixedProductBodyFrameCoefficient m ν (Z false) (Z true) S f g z w α β 4 thirdAxis
    P U₁ < 0 → P U₁ + C₂ / rRef.val < 0 →
    (∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ (5 : ℕ) * (groundEnergy m (F (r, (thirdAxis, U))) - D) ≤ H U + C₁ / r.val) →
    (∀ r : Ici L, 1 ≤ r.val → ∀ U,
      r.val ^ (5 : ℕ) * (groundEnergy m (F (r, (thirdAxis, U))) - D) ≤ P U + C₂ / r.val) →
    (H (V, V) < 0 ∨
      ∃ (margin : Frames → ℝ) (C₆ : ℝ), Continuous margin ∧ H (V, V) = 0 ∧ margin (V, V) < 0 ∧
        ∀ r : Ici L, 1 ≤ r.val → ∀ U,
          r.val ^ (6 : ℕ) * (groundEnergy m (F (r, (thirdAxis, U))) - D) ≤ r.val * H U + margin U + C₆ / r.val) →
    JoinedIn {W | groundEnergy m W < D} a₀ (F (rRef, (thirdAxis, U₁))) := by
  intro H P hRef hEndRef hBound₁ hBound₂ hCase
  let G (p : Ici L × Frames) := F (p.1, (thirdAxis, p.2))
  have hG : Continuous G := hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hEntry (r : Ici L) (hr : 1 ≤ r.val) (hFar : max L₀ T < r.val) :
      JoinedIn {W | groundEnergy m W < D} a₀ (G (r, (V, V))) := by
    have hNorm : ‖r.val • e₀.val‖ = r.val := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp e₀.property, mul_one,
        Real.norm_of_nonneg (zero_le_one.trans hr)]
    have hIdentity := twoClusterDirectionalRigidLayout_eq_relative_at_identity m ν Z Y hShape F hLayout
      r e₀ (hNorm.symm ▸ ((le_max_left L₀ T).trans_lt hFar))
    have hRotate := twoClusterDirectionalRigidLayout_commonRotation m ν Z F hLayout r e₀ (1, 1) V
    simp only [hV, mul_one, hIdentity] at hRotate
    have hStart := hAnchor r.val ((le_max_right L₀ T).trans_lt hFar)
    change JoinedIn {W | groundEnergy m W < D} a₀ (F (r, (thirdAxis, (V, V))))
    rw [hRotate]
    exact hStart.trans (joinedIn_groundEnergy_of_commonSpatialRotation m _ V hStart.target_mem)
  have hChoose (b C : ℝ) (hb : b < 0) :
      ∃ r : Ici L, 1 ≤ r.val ∧ max L₀ T < r.val ∧ b + C / r.val < 0 := by
    obtain ⟨s, hs⟩ := exists_gt (max (max L (max L₀ T)) (max 1 (C / -b)))
    have hLs : L ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs.le)
    have hFar : max L₀ T < s := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hs)
    have hOne : 1 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hs.le)
    have hC : C / -b < s := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs)
    have hError : C / s < -b := (div_lt_iff₀ (zero_lt_one.trans_le hOne)).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ (neg_pos.mpr hb)).mp hC)
    exact ⟨⟨s, hLs⟩, hOne, hFar, by linarith only [hError]⟩
  rcases hCase with hNeg | ⟨margin, C₆, hMargin, hZero, hMarginNeg, hBound₆⟩
  · obtain ⟨r, hr, hFar, hEnd⟩ := hChoose (H (V, V)) C₁ hNeg
    have hReturn := joinedIn_groundMixedQuadrupoleReference_of_positive_tests
      m ν (Z false) (Z true) S u v ψ hψ Ltest Rtest f g z w α β h₁ h₂ hN₁ hN₂ hu hv hf hg
      hA hB hDipole₁ hDipole₂ hMeanDipole₁ hMeanDipole₂ hMean₁ hMean₂
      G hG D C₁ C₂ r rRef hr hrRef (V, V) U₁ hNeg hRef hEnd hEndRef hBound₁ hBound₂
    exact (hEntry r hr hFar).trans hReturn
  · obtain ⟨r, hr, hFar, hEnd⟩ := hChoose (margin (V, V)) C₆ hMarginNeg
    let A := ∫ x, (∑ l, α l * fragmentCoefficientDensity f (z l) x) • bodyFrameChargeQuadrupole m ν false (Z false) x
    let B := ∫ x, (∑ l, β l * fragmentCoefficientDensity g (w l) x) • bodyFrameChargeQuadrupole m ν true (Z true) x
    have hAt := mixedBodyFrameChargeQuadrupole_transpose_trace m ν false (Z false) h₁ hN₁.le f hf z α
    have hBt := mixedBodyFrameChargeQuadrupole_transpose_trace m ν true (Z true) h₂ hN₂.le g hg w β
    have hPhysical (U : Frames) :
        P U = coulombQuadrupoleBilinear thirdAxis.val (rotateQuadrupole U.1 A) (rotateQuadrupole U.2 B) :=
      mixedProductBodyFrameCoefficient_four_eq_quadrupolePair m ν (Z false) (Z true) S f g z w α β thirdAxis
        h₁ h₂ hN₁ hN₂ hf hg hMeanDipole₁ hMeanDipole₂ U
    have hReturn := joinedIn_groundQuadrupole_zero_productReference_at_fixed_endpoints
      m ν (Z false) (Z true) S u v ψ hψ Ltest Rtest h₁ h₂ hN₁ hN₂ hu hv hA hB hDipole₁ hDipole₂
      A B hAt.1 hAt.2 hBt.1 hBt.2 hMean₁ hMean₂ G hG D C₁ C₂ C₆ r rRef hr hrRef (V, V) U₁ margin hMargin
      hZero hMarginNeg hEnd ((hPhysical U₁).symm.trans_lt hRef)
      (by simpa only [hPhysical U₁] using hEndRef) hBound₆ hBound₁
      (fun r hr U => by simpa only [← hPhysical U] using hBound₂ r hr U)
    exact (hEntry r hr hFar).trans hReturn

end Isomerization
