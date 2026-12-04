import Isomerization.DirichletSupport
import Isomerization.ClosedJetIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

/-- The bounded quotient of an amplitude and its spatial translate. -/
def regularizedTranslatedOverlap {n : ℕ} (a : Positions n → ℝ) (s : Positions n)
    (ε : ℝ) (x : Positions n) : ℝ :=
  a (x + s) ^ 2 / (a x ^ 2 + a (x + s) ^ 2 + ε)

theorem contDiff_regularizedTranslatedOverlap {n : ℕ} {a : Positions n → ℝ}
    (ha : ContDiff ℝ ∞ a) (s : Positions n) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (regularizedTranslatedOverlap a s ε) := by
  have hShift : ContDiff ℝ ∞ (fun x => a (x + s)) := ha.comp (contDiff_id.add contDiff_const)
  exact (hShift.pow 2).div (((ha.pow 2).add (hShift.pow 2)).add contDiff_const)
    (fun x => (add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) hε).ne')

theorem regularizedTranslatedOverlap_eq_zero_of_translate_zero {n : ℕ}
    {a : Positions n → ℝ} {s x : Positions n} (ε : ℝ) (h : a (x + s) = 0) :
    regularizedTranslatedOverlap a s ε x = 0 := by simp [regularizedTranslatedOverlap, h]

theorem abs_regularizedTranslatedOverlap_le_one {n : ℕ}
    (a : Positions n → ℝ) (s x : Positions n) {ε : ℝ} (hε : 0 < ε) :
    |regularizedTranslatedOverlap a s ε x| ≤ 1 := by
  unfold regularizedTranslatedOverlap
  have hDen : 0 < a x ^ 2 + a (x + s) ^ 2 + ε :=
    add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) hε
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hDen.le)]
  exact (div_le_one hDen).2 (by linarith only [sq_nonneg (a x), hε.le])

theorem hasCompactSupport_regularizedTranslatedOverlap {n : ℕ} {a : Positions n → ℝ}
    (ha : HasCompactSupport a) (s : Positions n) (ε : ℝ) :
    HasCompactSupport (regularizedTranslatedOverlap a s ε) := by
  have hShift : HasCompactSupport (fun x => a (x + s)) :=
    ha.comp_homeomorph (Homeomorph.addRight s)
  exact hShift.mono (fun x hx h => hx (regularizedTranslatedOverlap_eq_zero_of_translate_zero ε h))

/-- A smooth compactly supported translated quotient and its positive
integer powers act on the physical closed form, with the exact product jet.
The numerator support puts the resulting vector in the Dirichlet form domain. -/
theorem exists_regularizedTranslatedOverlapPower_closedDirichletGraph {n : ℕ}
    (Ω : Set (Positions n)) (a : Positions n → ℝ) (s : Positions n) {ε : ℝ} (hε : 0 < ε)
    (ha : ContDiff ℝ ∞ a) (haCompact : HasCompactSupport a)
    (hSupport : ∀ x, a (x + s) ≠ 0 → x ∈ Ω)
    (hPerm : ∀ (p : Equiv.Perm (Fin n)) x,
      regularizedTranslatedOverlap a s ε (x ∘ p) = regularizedTranslatedOverlap a s ε x)
    (k : ℕ) (hk : k ≠ 0) (u : sobolevGraphClosure n) :
    let g (x : Positions n) := regularizedTranslatedOverlap a s ε x ^ k
    ∃ v ∈ closedDirichletFormDomain Ω,
      (∀ t : Spins n, (v.val (t, none) : Positions n → ℂ) =ᵐ[volume]
        fun x => g x • u.val (t, none) x) ∧
      ∀ (t : Spins n) (i : Fin n) (j : Fin 3),
        (v.val (t, some (i, j)) : Positions n → ℂ) =ᵐ[volume] fun x =>
          g x • u.val (t, some (i, j)) x +
            fderiv ℝ g x (coordinateDirection i j) • u.val (t, none) x := by
  intro g
  have hg : ContDiff ℝ ∞ g := (contDiff_regularizedTranslatedOverlap ha s hε).pow k
  have hs : HasCompactSupport g := (hasCompactSupport_regularizedTranslatedOverlap haCompact s ε).mono
    (fun x hx h => by
      apply hx
      change regularizedTranslatedOverlap a s ε x = 0 at h
      change regularizedTranslatedOverlap a s ε x ^ k = 0
      rw [h, zero_pow hk])
  have hBound (x : Positions n) : ‖g x‖ ≤ 1 := by
    change ‖regularizedTranslatedOverlap a s ε x ^ k‖ ≤ 1
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_regularizedTranslatedOverlap_le_one a s x hε)
  have hPermG (p : Equiv.Perm (Fin n)) (x : Positions n) : g (x ∘ p) = g x :=
    congrArg (fun y : ℝ => y ^ k) (hPerm p x)
  have hSupportG (x : Positions n) (hx : g x ≠ 0) : x ∈ Ω := by
    apply hSupport x
    intro h
    apply hx
    change regularizedTranslatedOverlap a s ε x ^ k = 0
    rw [regularizedTranslatedOverlap_eq_zero_of_translate_zero ε h, zero_pow hk]
  have hCoord (ij : Fin n × Fin 3) :
      ∃ B : ℝ, ∀ x, ‖fderiv ℝ g x (coordinateDirection ij.1 ij.2)‖ ≤ B :=
    (hs.fderiv_apply ℝ (coordinateDirection ij.1 ij.2)).exists_bound_of_continuous
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
  choose B hB using hCoord
  let D := ∑ ij, max (B ij) 0
  have hDeriv (x : Positions n) (i : Fin n) (j : Fin 3) :
      ‖fderiv ℝ g x (coordinateDirection i j)‖ ≤ D :=
    ((hB (i, j) x).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun ij _ => le_max_right (B ij) 0) (Finset.mem_univ (i, j)))
  refine ⟨scalarMultiplier g hg hBound hDeriv hPermG u,
    scalarMultiplier_mem_closedDirichletFormDomain Ω g hg hBound hDeriv hPermG hSupportG u, ?_, ?_⟩
  · exact scalarMultiplier_mass_ae g hg hBound hDeriv hPermG u
  · exact scalarMultiplier_derivative_ae g hg hBound hDeriv hPermG u

private theorem tendsto_spinorL2_of_ae_dominated_difference {n : ℕ}
    (v : ℕ → SpinorL2 n) (u : SpinorL2 n) (G : Positions n → ℝ)
    (hG : Integrable G)
    (hPoint : ∀ᵐ x ∂volume, Tendsto (fun k => v k x) atTop (𝓝 (u x)))
    (hBound : ∀ k, ∀ᵐ x ∂volume, ‖v k x - u x‖ ^ 2 ≤ G x) :
    Tendsto v atTop (𝓝 u) := by
  have hMeasure (k : ℕ) : AEStronglyMeasurable (fun x => ‖v k x - u x‖ ^ 2) volume :=
    (((Lp.aestronglyMeasurable (v k)).sub (Lp.aestronglyMeasurable u)).norm.pow 2)
  have hLim : ∀ᵐ x ∂volume, Tendsto (fun k => ‖v k x - u x‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hPoint] with x hx
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((hx.sub (tendsto_const_nhds (x := u x))).norm.pow 2)
  have hInt : Tendsto (fun k => ∫ x, ‖v k x - u x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence G hMeasure hG
      (fun k => (hBound k).mono fun x hx => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v k x - u x‖)] using hx) hLim
  have hEq (k : ℕ) : ‖v k - u‖ ^ 2 = ∫ x, ‖v k x - u x‖ ^ 2 := by
    rw [spinorL2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (v k) u] with x hx
    rw [hx, Pi.sub_apply]
  have hNormSq : Tendsto (fun k => ‖v k - u‖ ^ 2) atTop (𝓝 0) := hInt.congr (fun k => (hEq k).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hRoot : Tendsto (fun k => √(‖v k - u‖ ^ 2)) atTop (𝓝 (√0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hNormSq
  rw [Real.sqrt_zero] at hRoot
  exact hRoot.congr (fun k => Real.sqrt_sq (norm_nonneg (v k - u)))

/-- Dominated convergence of each value and weak derivative entry passes
supported form approximants to a Dirichlet graph vector with exactly the
specified limiting jet. The coordinate dominators bound squared differences. -/
theorem exists_closedDirichletFormDomain_of_ae_jet_approximation {n : ℕ}
    (Ω : Set (Positions n)) (v : ℕ → sobolevGraphClosure n)
    (hv : ∀ k, v k ∈ closedDirichletFormDomain Ω) (w : SobolevJet n)
    (hPoint : ∀ j : JetIndex n, ∀ᵐ x ∂volume, Tendsto (fun k => (v k).val j x) atTop (𝓝 (w j x)))
    (hBound : ∀ j : JetIndex n, ∃ G : Positions n → ℝ, Integrable G ∧
      ∀ k, ∀ᵐ x ∂volume, ‖(v k).val j x - w j x‖ ^ 2 ≤ G x) :
    ∃ u ∈ closedDirichletFormDomain Ω, u.val = w := by
  let E := PiLp.continuousLinearEquiv 2 ℂ (fun _ : JetIndex n => SpinorL2 n)
  have hPi : Tendsto (fun k => E (v k).val) atTop (𝓝 (E w)) := by
    apply tendsto_pi_nhds.2
    intro j
    obtain ⟨G, hG, hGDom⟩ := hBound j
    exact tendsto_spinorL2_of_ae_dominated_difference (fun k => (v k).val j) (w j)
      G hG (hPoint j) hGDom
  have hJet : Tendsto (fun k => (v k).val) atTop (𝓝 w) := by
    simpa only [Function.comp_apply, E.symm_apply_apply] using (E.symm.continuous.tendsto _).comp hPi
  have hw : w ∈ sobolevGraphClosure n := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    hJet (Eventually.of_forall (fun k => (v k).property))
  let u : sobolevGraphClosure n := ⟨w, hw⟩
  have hSub : Tendsto v atTop (𝓝 u) := tendsto_subtype_rng.2 hJet
  exact ⟨u, (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hSub (Eventually.of_forall hv), rfl⟩

end Isomerization
