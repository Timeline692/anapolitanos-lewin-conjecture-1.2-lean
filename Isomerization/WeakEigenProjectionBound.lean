import Isomerization.CoulombGroundProjection

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section WeakProjection

variable (J : D →L[ℂ] H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
  (L : H →L[ℂ] D) (hL : ∀ f, J (L f) = K.starProjection f)
  (B : D →L⋆[ℂ] D →L[ℂ] ℂ) (hAnn : ∀ v f, B v (L f) = 0) {g : ℝ}
  (hGap : ∀ v, J v ∈ Kᗮ → g * ‖J v‖ ^ 2 ≤ (B v v).re) (V : H →L[ℂ] H)

include hL hAnn hGap

/-- Testing a weakly perturbed form equation on the fixed reference
complement bounds the distance linearly in the perturbation and residual. -/
theorem weakResidual_groundProjection_distance_le {energy : ℝ} (he : energy < g) (u : D) (r : H)
    (hEq : ∀ v, B v u + inner ℂ (J v) (V (J u)) =
      (energy : ℂ) * inner ℂ (J v) (J u) + inner ℂ (J v) r) :
    ‖J u - K.starProjection (J u)‖ ≤ (‖r‖ + ‖V‖ * ‖J u‖) / (g - energy) := by
  let f := J u
  let w := u - L f
  let q := J w
  have hq : q = f - K.starProjection f := by
    change J (u - L f) = _
    rw [map_sub, hL]
  have hOrth : q ∈ Kᗮ := hq.symm ▸ K.sub_starProjection_mem_orthogonal f
  have hp : inner ℂ q (K.starProjection f) = 0 := by
    rw [hq]
    exact K.starProjection_inner_eq_zero f _ (K.starProjection_apply_mem f)
  have hpair : inner ℂ q f = inner ℂ q q := by
    have hs : f = q + K.starProjection f := by rw [hq, sub_add_cancel]
    calc
      _ = inner ℂ q (q + K.starProjection f) := congrArg (inner ℂ q) hs
      _ = _ := by rw [inner_add_right, hp, add_zero]
  have hB : B w u = B w w := by
    symm
    change B w (u - L f) = B w u
    rw [map_sub, hAnn w f, sub_zero]
  have heq := hEq w
  change B w u + inner ℂ q (V f) = (energy : ℂ) * inner ℂ q f + inner ℂ q r at heq
  rw [hB, hpair] at heq
  have hself : (inner ℂ q q).re = ‖q‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) q
  have hre : (B w w).re + (inner ℂ q (V f)).re =
      energy * ‖q‖ ^ 2 + (inner ℂ q r).re := by
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hself] using congrArg Complex.re heq
  have hpert : -(inner ℂ q (V f)).re ≤ ‖q‖ * (‖V‖ * ‖f‖) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (V.le_opNorm f) (norm_nonneg q))))
  have hr : (inner ℂ q r).re ≤ ‖q‖ * ‖r‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hmult : (g - energy) * ‖q‖ ^ 2 ≤ (‖r‖ + ‖V‖ * ‖f‖) * ‖q‖ := by
    have hb := hGap w hOrth
    change g * ‖q‖ ^ 2 ≤ (B w w).re at hb
    nlinarith only [hb, hre, hpert, hr]
  change ‖f - K.starProjection f‖ ≤ _
  rw [← hq]
  by_cases hq0 : q = 0
  · rw [hq0, norm_zero]
    exact div_nonneg (add_nonneg (norm_nonneg r) (mul_nonneg (norm_nonneg V) (norm_nonneg _)))
      (sub_nonneg.mpr he.le)
  · rw [le_div_iff₀ (sub_pos.mpr he)]
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hq0)).mp
    nlinarith only [hmult]

/-- For an exact weak eigenvector, the distance from the reference range is
of first order in the size of the physical perturbation. -/
theorem weakEigen_groundProjection_distance_le {energy : ℝ} (he : energy < g) (u : D)
    (hEq : ∀ v, B v u + inner ℂ (J v) (V (J u)) = (energy : ℂ) * inner ℂ (J v) (J u)) :
    ‖J u - K.starProjection (J u)‖ ≤ (‖V‖ / (g - energy)) * ‖J u‖ := by
  rw [div_mul_eq_mul_div]
  simpa only [norm_zero, zero_add] using
    weakResidual_groundProjection_distance_le J K L hL B hAnn hGap V he u (0 : H)
      (fun v => by simpa only [inner_zero_right, add_zero] using hEq v)

/-- A uniform bound on the shifted spectral action on a linear subspace
gives the same first-order control there, including arbitrary superpositions. -/
theorem weakSpectralSubspace_groundProjection_distance_le (hg : 0 < g)
    (S : Submodule ℂ D) (T : S →L[ℂ] H) {κ : ℝ} (hT : ∀ u : S, ‖T u‖ ≤ κ * ‖J u.val‖)
    (hEq : ∀ (u : S) (v : D),
      B v u.val + inner ℂ (J v) (V (J u.val)) = inner ℂ (J v) (T u)) (u : S) :
    ‖J u.val - K.starProjection (J u.val)‖ ≤ ((κ + ‖V‖) / g) * ‖J u.val‖ := by
  have hh := weakResidual_groundProjection_distance_le J K L hL B hAnn hGap V hg u.val (T u)
    (fun v => by simpa only [Complex.ofReal_zero, zero_mul, zero_add] using hEq u v)
  rw [sub_zero] at hh
  refine hh.trans ?_
  rw [div_mul_eq_mul_div, add_mul]
  exact div_le_div_of_nonneg_right (add_le_add_right (hT u) _) hg.le

end WeakProjection

set_option maxHeartbeats 1000000 in
/-- The linear projection estimate for the actual Coulomb ground space
and weak equations shifted by the Coulomb ground energy. -/
theorem coulombWeakEigen_groundProjection_distance_le (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hnZ : n ≤ m.electrons) :
    ∃ g > 0, ∀ (V : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n) {energy : ℝ}, energy < g →
      ∀ u : sobolevGraphClosure n,
        (∀ v, closedFragmentGroundExcessPair m Y n v u +
          inner ℂ (formEmbedding n v) (V (formEmbedding n u)) =
            (energy : ℂ) * inner ℂ (formEmbedding n v) (formEmbedding n u)) →
        ‖formEmbedding n u - coulombGroundProjection m Y hnZ (formEmbedding n u)‖ ≤
          (‖V‖ / (g - energy)) * ‖formEmbedding n u‖ := by
  let K := coulombHamiltonianGroundEigenspace m Y n
  letI : FiniteDimensional ℂ K :=
    finiteDimensional_coulombHamiltonianGroundEigenspace_of_le_charge m Y hnZ
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundFormGap_unnormalized_of_le_charge m Y hnZ
  refine ⟨g, hg, fun V energy he u hEq => ?_⟩
  exact weakEigen_groundProjection_distance_le (formEmbedding n) K (coulombGroundProjectionLift m Y hnZ)
    (formEmbedding_coulombGroundProjectionLift m Y hnZ) (closedFragmentGroundExcessPair m Y n)
    (fun v f => closedFragmentGroundExcessPair_apply_ground m Y n v _
      (coulombGroundProjectionLift_mem m Y hnZ f)) hgap V he u hEq

end Isomerization
