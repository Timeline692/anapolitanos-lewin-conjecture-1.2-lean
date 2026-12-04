import Isomerization.OccupationDipoleSource

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Acting on a single localized assignment, the actual cross potential
minus its leading dipole term has a fourth-order inverse-distance bound in L².
The bound uses the sixth moment of the state. -/
theorem exists_neutralDipoleResidual_L2_on_assignment (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (hn : 0 < n) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r : ℝ} (hr : 0 < r) (hNear : R ≤ r / 10) (hBR : B ≤ R)
    (e : Spatial) (he : ‖e‖ = 1) (hsep : c true - c false = r • e)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (σ : Fin n → Bool)
    (hσ : clusterAssignmentAllocation σ = q) (u : SpinorL2 n)
    (hsupp : ∀ᵐ x, u x ≠ 0 → x ∈ clusterAssignmentCell R c σ)
    (hmom : Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖u x‖ ^ 2)) :
    let S := electronicRegionIndices (some ∘ σ) false
    let f := clusterSectorCrossPotential m Y ν R c q
    let D (x : Positions n) := clusterCrossDipoleTerm m Y ν (c false) (c true) r e
      (electronicClusterFinSplit S x).1 (electronicClusterFinSplit S x).2
    ∃ v : SpinorL2 n, (v : Positions n → ℂ) =ᵐ[volume] (fun x => ((f x - D x : ℝ) : ℂ) * u x) ∧
      ‖v‖ ≤ (128 * ((nuclearFragment m ν false).electrons : ℝ) * (nuclearFragment m ν true).electrons / r ^ 4) *
        Real.sqrt (B ^ 6 * ‖u‖ ^ 2 + ∫ x, farthestClusterDistance c x hn ^ 6 * ‖u x‖ ^ 2) := by
  let S := electronicRegionIndices (some ∘ σ) false
  let f := clusterSectorCrossPotential m Y ν R c q
  let D (x : Positions n) := clusterCrossDipoleTerm m Y ν (c false) (c true) r e
    (electronicClusterFinSplit S x).1 (electronicClusterFinSplit S x).2
  let ρ (x : Positions n) := farthestClusterDistance c x hn
  let K := 128 * ((nuclearFragment m ν false).electrons : ℝ) * (nuclearFragment m ν true).electrons / r ^ 4
  let F (x : Positions n) := ((f x - D x : ℝ) : ℂ) * u x
  let G (x : Positions n) := K ^ 2 * (B ^ 6 * ‖u x‖ ^ 2 + ρ x ^ 6 * ‖u x‖ ^ 2)
  let M := B ^ 6 * ‖u‖ ^ 2 + ∫ x, ρ x ^ 6 * ‖u x‖ ^ 2
  have hA : 0 ≤ K := by unfold K; positivity
  have hM : 0 ≤ M := add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (integral_nonneg fun x => mul_nonneg (by positivity) (sq_nonneg _))
  have hcoef : Continuous (fun w : Spatial => coulombMultipoleCoeff e w 2) := by
    have hI : Continuous (fun w : Spatial => ⟪e, w⟫_ℝ) := continuous_const.inner continuous_id
    simp only [coulombMultipoleCoeff_two]
    exact ((continuous_const.mul (hI.pow 2)).sub (continuous_norm.pow 2)).div_const 2
  have hD : Measurable D :=
    ((measurable_clusterCrossKernelSum m Y ν (c false) (c true) _ hcoef.measurable).comp
      (electronicClusterFinSplit S).measurable).div_const _
  have hF : AEStronglyMeasurable F :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((clusterSectorCrossPotential_measurable m Y ν R c q).sub hD).aestronglyMeasurable)).mul (Lp.aestronglyMeasurable u)
  have hMass := spinorL2_integrable_norm_sq u
  have hG : Integrable G := ((hMass.const_mul (B ^ 6)).add hmom).const_mul (K ^ 2)
  have hp : ∀ᵐ x, ‖F x‖ ^ 2 ≤ G x := by
    filter_upwards [hsupp] with x hcell
    change ‖F x‖ ^ 2 ≤ K ^ 2 * (B ^ 6 * ‖u x‖ ^ 2 + ρ x ^ 6 * ‖u x‖ ^ 2)
    by_cases hx : u x = 0
    · simp only [F, hx, mul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, le_refl]
    have h := (clusterSectorCrossPotential_neutral_bounds_on_assignment m Y ν hn c q hneutral
      hr hNear hBR e he hsep hY σ hσ (hcell hx)).2
    have hsq : (f x - D x) ^ 2 ≤ (K * max B (ρ x) ^ 3) ^ 2 := by
      rw [← sq_abs (f x - D x)]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans h)).mpr h
    have hpow : max B (ρ x) ^ 6 ≤ B ^ 6 + ρ x ^ 6 := by
      rcases le_total B (ρ x) with h' | h'
      · rw [max_eq_right h']; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h']; exact le_add_of_nonneg_right (by positivity)
    simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      _ ≤ (K * max B (ρ x) ^ 3) ^ 2 * ‖u x‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = K ^ 2 * (max B (ρ x) ^ 6 * ‖u x‖ ^ 2) := by ring
      _ ≤ K ^ 2 * ((B ^ 6 + ρ x ^ 6) * ‖u x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have hi : Integrable (fun x => ‖F x‖ ^ 2) := hG.mono' (hF.norm.pow 2)
    (hp.mono fun x hx => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hLp : MemLp F 2 volume := (memLp_two_iff_integrable_sq_norm hF).mpr hi
  let v := hLp.toLp F
  refine ⟨v, hLp.coeFn_toLp, ?_⟩
  change ‖v‖ ≤ K * Real.sqrt M
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hM, spinorL2_norm_sq_eq_integral]
  calc
    _ = ∫ x, ‖F x‖ ^ 2 := integral_congr_ae (hLp.coeFn_toLp.mono fun x hx => by
      change ‖hLp.toLp F x‖ ^ 2 = _
      rw [hx])
    _ ≤ ∫ x, G x := integral_mono_ae hi hG hp
    _ = _ := by
      dsimp only [G, M]
      rw [integral_const_mul, integral_add (hMass.const_mul _) hmom, integral_const_mul, ← spinorL2_norm_sq_eq_integral]

end Isomerization
