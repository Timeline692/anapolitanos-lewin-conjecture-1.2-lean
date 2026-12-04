import Isomerization.FullProductAgmonIdentity
import Isomerization.GroundDipoleCutoffBridge
import Isomerization.GroundDipoleGradientIntegrability

open MeasureTheory Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

private def cutoffGradientSq (f : Positions n → ℝ) (x : Positions n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin 3, (cutoffSlope f i j x) ^ 2

private theorem cutoffGradientSq_nonneg (f : Positions n → ℝ) (x : Positions n) :
    0 ≤ cutoffGradientSq f x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem integrable_cutoffGradientSq_mul_spinor
    {f : Positions n → ℝ} (hf : ContDiff ℝ ∞ f) {D : ℝ}
    (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D) (ψ : SpinorL2 n) :
    Integrable (fun x => cutoffGradientSq f x * ‖ψ x‖ ^ 2) := by
  simp only [cutoffGradientSq, Finset.sum_mul]
  refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
  refine (spinorL2_integrable_norm_sq ψ).bdd_mul
    (((cutoffSlope_contDiff hf i j).continuous.pow 2).aestronglyMeasurable) ⟨D ^ 2, fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hD x i j) 2

set_option maxHeartbeats 1800000 in
/-- A fixed positive portion of the gradient energy remains after every
sufficiently large cutoff, because the multiplier and its first derivatives
agree with the original multiplier on any fixed interior ball. -/
private theorem exists_scaledProductBallCutoff_mul_gradient_lower_bound
    (φ : Positions n → ℝ) (ψ : FermionAmbientL2 n)
    (hi : ∀ s, Integrable (fun x => cutoffGradientSq φ x * ‖ψ s x‖ ^ 2))
    (hPos : 0 < ∑ s, ∫ x, cutoffGradientSq φ x * ‖ψ s x‖ ^ 2) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 ≤ ρ ∧ ∀ {R : ℝ} (hR : 0 < R), 16 * ρ ≤ R →
      let g (x : Positions n) := scaledProductBallCutoff 0 R x * φ x
      ContDiff ℝ ∞ g → ∀ {D : ℝ}, (∀ x i j, ‖cutoffSlope g i j x‖ ≤ D) →
      δ ≤ ∑ s, ∫ x, cutoffGradientSq g x * ‖ψ s x‖ ^ 2 := by
  let F (x : Positions n) := ∑ s, cutoffGradientSq φ x * ‖ψ s x‖ ^ 2
  have hF : Integrable F := integrable_finset_sum _ fun s _ => hi s
  have hFPos : 0 < ∫ x, F x := by
    rw [show (∫ x, F x) = _ from integral_finset_sum _ (fun s _ => hi s)]
    exact hPos
  let balls (k : ℕ) := Metric.ball (0 : Positions n) (k : ℝ)
  have hBalls : (⋃ k, balls k) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨k, by simpa only [balls, Metric.mem_ball, dist_zero_right] using hk⟩
  have hT : Tendsto (fun k => ∫ x in balls k, F x) atTop (𝓝 (∫ x, F x)) := by
    have hMonotone : Monotone balls := fun _ _ h => Metric.ball_subset_ball (by exact_mod_cast h)
    have hI : IntegrableOn F (⋃ k, balls k) := hF.integrableOn
    simpa only [hBalls, Measure.restrict_univ] using
      tendsto_setIntegral_of_monotone (s := balls) (fun _ => measurableSet_ball) hMonotone hI
  obtain ⟨k, hk⟩ := (hT.eventually_const_lt hFPos).exists
  refine ⟨∫ x in balls k, F x, (k : ℝ), hk, Nat.cast_nonneg k, ?_⟩
  intro R hR hRρ g hg D hD
  let G (x : Positions n) := ∑ s, cutoffGradientSq g x * ‖ψ s x‖ ^ 2
  have hGi (s : Spins n) : Integrable (fun x => cutoffGradientSq g x * ‖ψ s x‖ ^ 2) :=
    integrable_cutoffGradientSq_mul_spinor hg hD (ψ s)
  have hG : Integrable G := integrable_finset_sum _ fun s _ => hGi s
  have hEq (x : Positions n) (hx : x ∈ balls k) : F x = G x := by
    have hx' : ‖x‖ < (k : ℝ) := by simpa only [balls, Metric.mem_ball, dist_zero_right] using hx
    have hxR : x ∈ Metric.ball (0 : Positions n) (R / 16) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith only [hx', hRρ]
    have hφ : g =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_ball.mem_nhds hxR] with y hy
      have hy' : ‖y‖ < R / 16 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
      have hOne : scaledProductBallCutoff 0 R y = 1 := by
        apply scaledProductBallCutoff_one _ _ hR
        intro i
        change dist (y i) 0 ≤ _
        rw [dist_zero_right]
        exact (norm_le_pi_norm y i).trans hy'.le
      dsimp only [g]
      rw [hOne, one_mul]
    have hGrad : cutoffGradientSq φ x = cutoffGradientSq g x := by
      simp only [cutoffGradientSq, cutoffSlope, hφ.fderiv_eq]
    simp only [F, G, hGrad]
  calc
    _ = ∫ x in balls k, G x := setIntegral_congr_fun measurableSet_ball hEq
    _ ≤ ∫ x, G x := setIntegral_le_integral hG (Eventually.of_forall fun x =>
      Finset.sum_nonneg fun s _ => mul_nonneg (cutoffGradientSq_nonneg g x) (sq_nonneg ‖ψ s x‖))
    _ = _ := integral_finset_sum _ fun s _ => hGi s

set_option maxHeartbeats 4500000 in
/-- Every ambient representative of the actual double-dipole source of a
nonzero product ground vector lies outside the whole product ground span. -/
theorem productDipoleSource_not_mem_fullProductAmbientGroundSpan
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons)
    (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons)
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (e d₁ d₂ : Spatial) (he : ‖e‖ = 1)
    (q : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) (hq : q ≠ 0)
    (f : FermionAmbientL2 n)
    (hf : ∀ s, (f s : Positions n → ℂ) =ᵐ[volume] fun x => productDipoleMultiplier S e d₁ d₂ x • q.val s x) :
    f ∉ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := by
  intro hfK
  obtain ⟨L, hLPhys, hLNull, _⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let u := L q
  let p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := ⟨f, hfK⟩
  let w := L p
  let φ := productDipoleMultiplier S e d₁ d₂
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let Q := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have hu : fullProductAmbientEmbedding S u = q.val := hLPhys q
  have hw : fullProductAmbientEmbedding S w = f := hLPhys p
  have hRep : ∀ s, (fullProductAmbientEmbedding S w s : Positions n → ℂ) =ᵐ[volume]
      fun x => φ x • fullProductAmbientEmbedding S u s x := by
    rw [hu, hw]
    exact hf
  have hwK : fullProductAmbientEmbedding S w ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ :=
    hw.symm ▸ hfK
  obtain ⟨C, hC, hUpper⟩ := exists_fullProductGroundSpan_cutoff_energy_le_inv_seventh
    m₁ Y₁ m₂ Y₂ S hn₁ hZ₁ hn₂ hZ₂ hb₁ hb₂ w hwK
  obtain ⟨δ, ρ, hδ, _, hLower⟩ := exists_scaledProductBallCutoff_mul_gradient_lower_bound φ q.val
    (integrable_productDipoleMultiplierGradientSq_fullProductAmbientGroundSpan
      m₁ Y₁ m₂ Y₂ S hn₁ hn₂ hZ₁ hZ₂ hb₁ hb₂ e d₁ d₂ q)
    (productDipoleMultiplier_coordinateGradient_sq_integral_ground_pos
      m₁ Y₁ m₂ Y₂ S hn₁ hn₂ hZ₁ hZ₂ hb₁ hb₂ e d₁ d₂ he q hq)
  let R := max (16 * ρ) (1 + C / δ)
  have hOne : 1 ≤ R := (le_add_of_nonneg_right (div_nonneg hC hδ.le)).trans (le_max_right _ _)
  have hR : 0 < R := zero_lt_one.trans_le hOne
  have hRU : C / R < δ := by
    apply (div_lt_iff₀ hR).mpr
    have hlt : C / δ < R := (lt_add_of_pos_left _ zero_lt_one).trans_le (le_max_right _ _)
    simpa only [mul_comm δ R] using (div_lt_iff₀ hδ).mp hlt
  have hInv : C * R⁻¹ ^ 7 < δ := by
    rw [inv_pow]
    rw [div_eq_mul_inv] at hRU
    exact (mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (pow_pos hR 7) hR).mpr (le_self_pow₀ hOne (by decide))) hC).trans_lt hRU
  let g (x : Positions n) := scaledProductBallCutoff 0 R x * φ x
  obtain ⟨hg, A, D, B, hA, hD, hB⟩ := exists_scaledProductBallCutoff_mul_bounds φ
    (contDiff_productDipoleMultiplier S e d₁ d₂) hR
  have hgPerm (perm : Equiv.Perm (Fin n)) (hp : ∀ i, perm i ∈ S ↔ i ∈ S) (x : Positions n) :
      g (x ∘ perm) = g x := by
    dsimp only [g, φ]
    rw [scaledProductBallCutoff_perm 0 R perm (fun _ => rfl) x,
      productDipoleMultiplier_blockPerm S e d₁ d₂ perm hp x]
  let T := fullProductScaledGroundBallFormCutoff S 0 0 hR
  let M := fullProductScalarMultiplier S g hg hgPerm hA hD
  have hSame : T w = M u :=
    fullProductScaledGroundBallFormCutoff_of_multiplier_rep S φ u w hRep hR hg hgPerm hA hD
  have hAgmon := fullDecoupledAtEnergyPair_cutoff_agmon_of_null S g hg hgPerm hA hD hB
    m₁ Y₁ m₂ Y₂ E u (hLNull q)
  have hAgmon' : (Q (T w) (T w)).re = ∑ s, ∫ x, cutoffGradientSq g x * ‖q.val s x‖ ^ 2 := by
    change (Q (M u) (M u)).re = _ at hAgmon
    rwa [← hSame, hu] at hAgmon
  have hLower' : δ ≤ (Q (T w) (T w)).re := hAgmon'.symm ▸ hLower hR (le_max_left _ _) hg hD
  exact hInv.not_ge (hLower'.trans ((Complex.re_le_norm _).trans (hUpper hR)))

end Isomerization
