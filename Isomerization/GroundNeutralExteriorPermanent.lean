import Isomerization.AssignmentNeutralFixedRayleigh
import Isomerization.GroundExteriorCoulombHarmonic

open scoped Matrix

noncomputable section
namespace Isomerization

variable {n : ℕ} {ι : Type*} [Fintype ι]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
  (z : PiLp 2 (fun _ : ι => ℂ))

/-- The four permanent terms of the actual neutral exterior trial. -/
def bodyFrameGroundExteriorPermanent (x : Spatial) : ℝ :=
  ∑ j : Fin 4, bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S A B u v
    (fun i => z i) (fun i => z i) j.succ.succ x

theorem contDiffOn_bodyFrameGroundExteriorPermanent :
    ContDiffOn ℝ 2 (bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S A B u v z) {x | x ≠ 0} :=
  ContDiffOn.sum fun j _ => contDiffOn_bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S A B u v
    (fun i => z i) (fun i => z i) j.succ.succ

variable (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
  (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (h₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

include hn₁ hn₂ h₁ h₂ hu hv in
/-- The physical permanent Coulomb upper envelope is harmonic on the
punctured separation space. -/
theorem trace_bodyFrameGroundExteriorPermanent_zero {x : Spatial} (hx : x ≠ 0) :
    (spatialHessianMatrix (bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S A B u v z) x).trace = 0 := by
  let f (j : Fin 4) := bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S A B u v
    (fun i => z i) (fun i => z i) j.succ.succ
  have hSmooth (j : Fin 4) : ContDiffAt ℝ 2 (f j) x :=
    (contDiffOn_bodyFrameGroundExteriorCoulombMultipole m ν Z₁ Z₂ S A B u v
      (fun i => z i) (fun i => z i) j.succ.succ).contDiffAt (isOpen_ne.mem_nhds hx)
  have hTerm (j : Fin 4) : (spatialHessianMatrix (f j) x).trace = 0 :=
    trace_bodyFrameGroundExteriorCoulombMultipole_zero m ν Z₁ Z₂ S A B u v
      (fun i => z i) (fun i => z i) hn₁ hn₂ h₁ h₂ hu hv j.succ.succ hx
  have hSum (s : Finset (Fin 4)) : (spatialHessianMatrix (fun y => ∑ j ∈ s, f j y) x).trace = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [spatialHessianMatrix, Matrix.trace]
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [trace_spatialHessianMatrix_add (hSmooth j) (ContDiffAt.sum (fun i _ => hSmooth i)),
        hTerm, ih, add_zero]
  exact hSum Finset.univ

include hn₁ hn₂ h₁ h₂ hu hv in
set_option maxHeartbeats 2400000 in
/-- The exact Rayleigh trial on a positive ray is the harmonic permanent
field, the physical dispersion coefficient, and the seventh-order error. -/
theorem assignmentNeutralRayleigh_with_error_eq_exteriorPermanent
    {e : Spatial} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) (C : ℝ) (dispersion : ℂ) :
    let ZA := rotateConfiguration (nuclearFragment m ν false) A Z₁
    let ZB := rotateConfiguration (nuclearFragment m ν true) B Z₂
    let uA (i : ι) := rotateClosedForm S.card A (u i)
    let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
    assignmentNeutralRayleighValue m ν ZA ZB S uA vB e r (fun _ => dispersion) z + C * r⁻¹ ^ 7 =
      bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S A B u v z (r • e) -
        dispersion.re / r ^ (6 : ℕ) + C / r ^ (7 : ℕ) := by
  intro ZA ZB uA vB
  let a (j : Fin 4) := (bodyFrameMultipoleMatrixCoefficient m ν ZA ZB S uA vB
    (fun i => z i) (fun i => z i) e j.succ.succ).re
  have hR : ‖r • e‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
  have hx : r • e ≠ 0 := norm_pos_iff.mp (hR.symm ▸ hr)
  have hUnit : ‖r • e‖⁻¹ • (r • e) = e := by
    rw [hR, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hPermanent : bodyFrameGroundExteriorPermanent m ν Z₁ Z₂ S A B u v z (r • e) =
      ∑ j : Fin 4, a j / r ^ (j.val + 3) := by
    unfold bodyFrameGroundExteriorPermanent
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bodyFrameGroundExteriorCoulombMultipole_eq_physical m ν Z₁ Z₂ S A B u v
      (fun i => z i) (fun i => z i) hn₁ hn₂ h₁ h₂ hu hv j.succ.succ hx, hUnit, hR]
    have hPow : (j.succ.succ.val : ℤ) + 1 = ((j.val + 3 : ℕ) : ℤ) := by
      simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    rw [hPow, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
  rw [assignmentNeutralRayleighValue, assignmentNeutralRayleigh_with_error_eq_inverse_power_series,
    hPermanent]
  change (∑ j : Fin 4, (a j - if j = 3 then dispersion.re else 0) / r ^ (j.val + 3)) +
    C / r ^ (7 : ℕ) = _
  simp_rw [sub_div, Finset.sum_sub_distrib]
  congr 2
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · simp only [if_true]
    rfl
  · intro j _ hj
    rw [if_neg hj, zero_div]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Isomerization
