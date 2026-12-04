import Isomerization.RegularizedOverlapSobolev
import Isomerization.RegularizedOverlapGradient
import Isomerization.SeparatedEnergy
import Isomerization.FermionDensity

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

/-- Average a labelled multiplier over simultaneous electronic permutations. -/
def permutationAverageMultiplier {n : ℕ} (g : Positions n → ℝ) (x : Positions n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), g (x ∘ p)

theorem permutationAverageMultiplier_permutation {n : ℕ} (g : Positions n → ℝ)
    (p : Equiv.Perm (Fin n)) (x : Positions n) :
    permutationAverageMultiplier g (x ∘ p) = permutationAverageMultiplier g x := by
  unfold permutationAverageMultiplier
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft p) (fun q => g (x ∘ q))

theorem contDiff_permutationAverageMultiplier {n : ℕ} {g : Positions n → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (permutationAverageMultiplier g) := by
  refine contDiff_const.mul (ContDiff.sum (fun p _ => ?_))
  have h := hg.comp (coordinateLinearPermutation p).toContinuousLinearMap.contDiff
  change ContDiff ℝ ∞ (fun x => g (coordinateLinearPermutation p x)) at h
  simpa only [coordinateLinearPermutation_eq] using h

theorem hasCompactSupport_permutationAverageMultiplier {n : ℕ} {g : Positions n → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (permutationAverageMultiplier g) := by
  classical
  have hTerm (p : Equiv.Perm (Fin n)) : HasCompactSupport (fun x => g (x ∘ p)) := by
    have h := hg.comp_homeomorph (coordinateLinearPermutation p).toHomeomorph
    change HasCompactSupport (fun x => g (coordinateLinearPermutation p x)) at h
    simpa only [coordinateLinearPermutation_eq] using h
  have hSum (A : Finset (Equiv.Perm (Fin n))) : HasCompactSupport (fun x => ∑ p ∈ A, g (x ∘ p)) := by
    induction A using Finset.induction_on with
    | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Positions n → ℝ))
    | insert p A hp ih => simpa only [Finset.sum_insert hp, Pi.add_apply] using (hTerm p).add ih
  exact (hSum Finset.univ).mul_left

/-- Reindexing the spin sum removes the fermionic sign from the density. -/
theorem spinMassDensity_ae_permutation {n : ℕ} {ψ : Spinor n}
    (hψ : aeAntisymmetric ψ) (p : Equiv.Perm (Fin n)) :
    (fun x => spinMassDensity ψ (x ∘ p)) =ᵐ[volume] spinMassDensity ψ := by
  filter_upwards [(ae_all_iff).2 (hψ p)] with x hx
  unfold spinMassDensity
  rw [← Equiv.sum_comp (spinPermutation p) (fun s => ‖ψ s (x ∘ p)‖ ^ 2)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  change ‖ψ (s ∘ p) (x ∘ p)‖ ^ 2 = _
  rw [hx s, norm_mul, norm_sign_eq_one, one_mul]

private theorem integrable_permuted_spinDensity_pairing {n : ℕ} {ψ : Spinor n}
    (hψ : aeAntisymmetric ψ) (K g : Positions n → ℝ)
    (hK : ∀ p : Equiv.Perm (Fin n), (fun x => K (x ∘ p)) =ᵐ[volume] K)
    (hInt : Integrable (fun x => g x * K x * spinMassDensity ψ x))
    (p : Equiv.Perm (Fin n)) :
    Integrable (fun x => g (x ∘ p) * K x * spinMassDensity ψ x) := by
  refine ((measurePreserving_spatialPermutation p).integrable_comp_of_integrable hInt).congr ?_
  filter_upwards [hK p, spinMassDensity_ae_permutation hψ p] with x hk hx
  change g (x ∘ p) * K (x ∘ p) * spinMassDensity ψ (x ∘ p) = _
  rw [hk, hx]

/-- Spatial averaging leaves the pairing with a permutation-invariant
force density unchanged for an antisymmetric physical state. -/
theorem integral_permutationAverageMultiplier_force_pairing {n : ℕ} {ψ : Spinor n}
    (hψ : aeAntisymmetric ψ) (K g : Positions n → ℝ)
    (hK : ∀ p : Equiv.Perm (Fin n), (fun x => K (x ∘ p)) =ᵐ[volume] K)
    (hInt : Integrable (fun x => g x * K x * spinMassDensity ψ x)) :
    (∫ x, permutationAverageMultiplier g x * K x * spinMassDensity ψ x) =
      ∫ x, g x * K x * spinMassDensity ψ x := by
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hN : N ≠ 0 := by
    change (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
  let F (x : Positions n) := g x * K x * spinMassDensity ψ x
  let Fp (p : Equiv.Perm (Fin n)) (x : Positions n) := g (x ∘ p) * K x * spinMassDensity ψ x
  have hP (p : Equiv.Perm (Fin n)) : Integrable (Fp p) :=
    integrable_permuted_spinDensity_pairing hψ K g hK hInt p
  have hIntegral (p : Equiv.Perm (Fin n)) : (∫ x, Fp p x) = ∫ x, F x := by
    calc
      _ = ∫ x, F (x ∘ p) := by
        apply integral_congr_ae
        filter_upwards [hK p, spinMassDensity_ae_permutation hψ p] with x hk hx
        dsimp only [Fp, F]
        rw [hk, hx]
      _ = _ := by
        simpa only [coordinatePermutation_eq] using
          (measurePreserving_coordinatePermutation p).integral_comp (coordinatePermutation p).measurableEmbedding F
  calc
    _ = ∫ x, N⁻¹ * ∑ p : Equiv.Perm (Fin n), Fp p x := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => by simp only [permutationAverageMultiplier, N, Fp,
        Finset.sum_mul, mul_assoc])
    _ = N⁻¹ * ∑ p : Equiv.Perm (Fin n), ∫ x, Fp p x := by
      rw [integral_const_mul, integral_finset_sum _ (fun p _ => hP p)]
    _ = _ := by
      simp_rw [hIntegral]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N⁻¹ * (N * ∫ x, F x) = ∫ x, F x
      rw [← mul_assoc, inv_mul_cancel₀ hN, one_mul]

private theorem fderiv_comp_coordinatePermutation {n : ℕ} {g : Positions n → ℝ}
    (hg : Differentiable ℝ g) (p : Equiv.Perm (Fin n)) (x : Positions n) (i : Fin n) (j : Fin 3) :
    fderiv ℝ (fun y => g (y ∘ p)) x (coordinateDirection i j) =
      fderiv ℝ g (x ∘ p) (coordinateDirection (p.symm i) j) := by
  let e := coordinateLinearPermutation p
  have he : (fun y => g (y ∘ p)) = g ∘ e := by funext y; simp only [Function.comp_apply, e, coordinateLinearPermutation_eq]
  rw [he, fderiv_comp x (hg _) e.differentiable.differentiableAt, e.fderiv]
  change fderiv ℝ g (e x) (e (coordinateDirection i j)) = _
  have hdir := coordinateLinearPermutation_direction p (p.symm i) j
  rw [p.apply_symm_apply] at hdir
  rw [coordinateLinearPermutation_eq, hdir]

/-- The derivative of the averaged multiplier is the average of the
reindexed coordinate derivatives. -/
theorem fderiv_permutationAverageMultiplier_coordinate {n : ℕ} {g : Positions n → ℝ}
    (hg : Differentiable ℝ g) (x : Positions n) (i : Fin n) (j : Fin 3) :
    fderiv ℝ (permutationAverageMultiplier g) x (coordinateDirection i j) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n),
        fderiv ℝ g (x ∘ p) (coordinateDirection (p.symm i) j) := by
  have h (p : Equiv.Perm (Fin n)) : DifferentiableAt ℝ (fun y : Positions n => g (y ∘ p)) x := by
    have hp := (hg.comp (coordinateLinearPermutation p).toContinuousLinearMap.differentiable) x
    change DifferentiableAt ℝ (fun y => g (coordinateLinearPermutation p y)) x at hp
    simpa only [coordinateLinearPermutation_eq] using hp
  have hSum : DifferentiableAt ℝ (fun y : Positions n => ∑ p : Equiv.Perm (Fin n), g (y ∘ p)) x :=
    DifferentiableAt.fun_sum (u := Finset.univ) (fun p _ => h p)
  unfold permutationAverageMultiplier
  rw [fderiv_const_mul hSum, fderiv_fun_sum (fun p _ => h p)]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
    fderiv_comp_coordinatePermutation hg]

/-- Sum of squared physical coordinate derivatives of a real multiplier. -/
def multiplierCoordinateGradientSq {n : ℕ} (g : Positions n → ℝ) (x : Positions n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin 3, (fderiv ℝ g x (coordinateDirection i j)) ^ 2

/-- Jensen's inequality for the physical squared gradient under finite
permutation averaging, with the exact coordinate reindexing. -/
theorem multiplierCoordinateGradientSq_permutationAverage_le {n : ℕ}
    {g : Positions n → ℝ} (hg : Differentiable ℝ g) (x : Positions n) :
    multiplierCoordinateGradientSq (permutationAverageMultiplier g) x ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ p : Equiv.Perm (Fin n), multiplierCoordinateGradientSq g (x ∘ p) := by
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hN : N ≠ 0 := by
    change (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
  let d (p : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin 3) :=
    fderiv ℝ g (x ∘ p) (coordinateDirection (p.symm i) j)
  have hPoint (i : Fin n) (j : Fin 3) :
      (fderiv ℝ (permutationAverageMultiplier g) x (coordinateDirection i j)) ^ 2 ≤
        N⁻¹ * ∑ p, d p i j ^ 2 := by
    rw [fderiv_permutationAverageMultiplier_coordinate hg, mul_pow]
    change N⁻¹ ^ 2 * (∑ p, d p i j) ^ 2 ≤ _
    have hCS : (∑ p, d p i j) ^ 2 ≤ N * ∑ p, d p i j ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, N] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Equiv.Perm (Fin n) => (1 : ℝ))
          (fun p => d p i j)
    calc
      _ ≤ N⁻¹ ^ 2 * (N * ∑ p, d p i j ^ 2) := mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = _ := by field_simp
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin 3, N⁻¹ * ∑ p, d p i j ^ 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hPoint i j))
    _ = N⁻¹ * ∑ i : Fin n, ∑ j : Fin 3, ∑ p, d p i j ^ 2 := by
      simp only [Finset.mul_sum]
    _ = N⁻¹ * ∑ p, ∑ i : Fin n, ∑ j : Fin 3, d p i j ^ 2 := by
      congr 1
      calc
        _ = ∑ i : Fin n, ∑ p, ∑ j : Fin 3, d p i j ^ 2 :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by
      congr 1
      exact Finset.sum_congr rfl (fun p _ => Equiv.sum_comp p.symm (fun i : Fin n => ∑ j : Fin 3,
        (fderiv ℝ g (x ∘ p) (coordinateDirection i j)) ^ 2))

private theorem continuous_multiplierCoordinateGradientSq {n : ℕ} {g : Positions n → ℝ}
    (hg : ContDiff ℝ ∞ g) : Continuous (multiplierCoordinateGradientSq g) := by
  exact continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ =>
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2))

/-- The integrated gradient cost of averaging against a physical density
does not exceed the cost before averaging. -/
theorem integral_multiplierCoordinateGradientSq_permutationAverage_le {n : ℕ}
    {ψ : Spinor n} (hψ : aeAntisymmetric ψ) (hψM : ∀ s, Measurable (ψ s))
    {g : Positions n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hInt : Integrable (fun x => multiplierCoordinateGradientSq g x * spinMassDensity ψ x)) :
    Integrable (fun x => multiplierCoordinateGradientSq (permutationAverageMultiplier g) x *
      spinMassDensity ψ x) ∧
    (∫ x, multiplierCoordinateGradientSq (permutationAverageMultiplier g) x * spinMassDensity ψ x) ≤
      ∫ x, multiplierCoordinateGradientSq g x * spinMassDensity ψ x := by
  let G := multiplierCoordinateGradientSq g
  let ρ := spinMassDensity ψ
  have hρ (x : Positions n) : 0 ≤ ρ x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hρM : Measurable ρ :=
    Finset.measurable_sum _ (fun s _ => (hψM s).norm.pow_const 2)
  have hAvg : Integrable (fun x => permutationAverageMultiplier G x * ρ x) := by
    have hEach (p : Equiv.Perm (Fin n)) : Integrable (fun x => G (x ∘ p) * ρ x) := by
      simpa only [mul_one] using integrable_permuted_spinDensity_pairing hψ (fun _ => 1) G
        (fun _ => EventuallyEq.rfl) (by simpa only [mul_one] using hInt) p
    exact ((integrable_finset_sum Finset.univ (fun p _ => hEach p)).const_mul
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹)).congr
      (Eventually.of_forall fun x => by simp only [permutationAverageMultiplier, Finset.sum_mul, mul_assoc])
  have hLe (x : Positions n) :
      multiplierCoordinateGradientSq (permutationAverageMultiplier g) x * ρ x ≤
        permutationAverageMultiplier G x * ρ x :=
    mul_le_mul_of_nonneg_right
      (multiplierCoordinateGradientSq_permutationAverage_le (hg.differentiable (by simp)) x) (hρ x)
  have h₀ (x : Positions n) :
      0 ≤ multiplierCoordinateGradientSq (permutationAverageMultiplier g) x * ρ x :=
    mul_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (hρ x)
  have hLeft : Integrable (fun x => multiplierCoordinateGradientSq (permutationAverageMultiplier g) x * ρ x) :=
    hAvg.mono' ((continuous_multiplierCoordinateGradientSq (contDiff_permutationAverageMultiplier hg)).measurable.mul
      hρM).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h₀ x)] using hLe x)
  refine ⟨hLeft, (integral_mono hLeft hAvg hLe).trans_eq ?_⟩
  simpa only [mul_one] using integral_permutationAverageMultiplier_force_pairing hψ (fun _ => 1) G
    (fun _ => EventuallyEq.rfl) (by simpa only [mul_one] using hInt)

/-- The labelled regularized multiplier built from the signed translated
overlaps in the force test. -/
def labelledRegularizedOverlapMultiplier {n : ℕ} (T : Finset (Positions n))
    (σ b d : Positions n → ℝ) (ε : ℝ) (x : Positions n) : ℝ :=
  ∑ s ∈ T, σ s * (d (x - s) ^ 2 / (b x ^ 2 + ε))

theorem contDiff_labelledRegularizedOverlapMultiplier {n : ℕ} (T : Finset (Positions n))
    (σ : Positions n → ℝ) {b d : Positions n → ℝ} {ε : ℝ}
    (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d) (hε : 0 < ε) :
    ContDiff ℝ ∞ (labelledRegularizedOverlapMultiplier T σ b d ε) := by
  refine ContDiff.sum (fun s _ => contDiff_const.mul ?_)
  exact ((hd.comp (contDiff_id.sub contDiff_const)).pow 2).div ((hb.pow 2).add contDiff_const)
    (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne')

theorem hasCompactSupport_labelledRegularizedOverlapMultiplier {n : ℕ} (T : Finset (Positions n))
    (σ : Positions n → ℝ) {b d : Positions n → ℝ} (ε : ℝ) (hd : HasCompactSupport d) :
    HasCompactSupport (labelledRegularizedOverlapMultiplier T σ b d ε) := by
  classical
  have hTerm (s : Positions n) :
      HasCompactSupport (fun x => σ s * (d (x - s) ^ 2 / (b x ^ 2 + ε))) := by
    have hs := hd.comp_homeomorph (Homeomorph.addRight (-s))
    change HasCompactSupport (fun x => d (x + -s)) at hs
    refine hs.mono (fun x hx hz => hx ?_)
    change d (x + -s) = 0 at hz
    change σ s * (d (x - s) ^ 2 / (b x ^ 2 + ε)) = 0
    simp only [sub_eq_add_neg, hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, mul_zero]
  unfold labelledRegularizedOverlapMultiplier
  induction T using Finset.induction_on with
  | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Positions n → ℝ))
  | insert s T hs ih => simpa only [Finset.sum_insert hs, Pi.add_apply] using (hTerm s).add ih

/-- The exact labelled multiplier has the uniform weighted derivative
bound when each translated overlap is between zero and the density amplitude. -/
theorem norm_fderiv_labelledRegularizedOverlapMultiplier_weighted_le {n : ℕ}
    (T : Finset (Positions n)) (σ : Positions n → ℝ) {b d : Positions n → ℝ}
    {x : Positions n} (hb : DifferentiableAt ℝ b x) (hd : Differentiable ℝ d)
    (hb₀ : 0 ≤ b x) (hd₀ : ∀ s ∈ T, 0 ≤ d (x - s)) (hdb : ∀ s ∈ T, d (x - s) ≤ b x)
    {ε : ℝ} (hε : 0 < ε) :
    b x * ‖fderiv ℝ (labelledRegularizedOverlapMultiplier T σ b d ε) x‖ ≤
      ∑ s ∈ T, |σ s| * (2 * ‖fderiv ℝ d (x - s)‖ + 2 * ‖fderiv ℝ b x‖) := by
  have hSmooth (s : Positions n) : DifferentiableAt ℝ (fun x => d (x - s)) x :=
    (hd _).comp x (differentiableAt_id.sub_const s)
  have hSlope (s : Positions n) : fderiv ℝ (fun x => d (x - s)) x = fderiv ℝ d (x - s) := by
    have hShift := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const s
    have h := (hd (x - s)).hasFDerivAt.comp x hShift
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_id] using h.fderiv
  simpa only [labelledRegularizedOverlapMultiplier, hSlope] using
    norm_fderiv_finite_regularized_sq_ratio_weighted_le T σ
      (d := fun s x => d (x - s)) hb hb₀ (fun s _ => hSmooth s) hd₀ hdb hε

/-- The smooth realization of the exact finite-translate multiplier, after
permutation averaging, gives a supported physical form vector and its
actual weak product jet. Every translated numerator must be supported
inside the prescribed region after its coordinate reindexing. -/
theorem exists_labelledRegularizedOverlapAveragePower_closedDirichletGraph {n : ℕ}
    (Ω : Set (Positions n)) (T : Finset (Positions n)) (σ : Positions n → ℝ)
    {b d : Positions n → ℝ} (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d) (hdc : HasCompactSupport d)
    (hSupport : ∀ (p : Equiv.Perm (Fin n)) s, s ∈ T → ∀ x, d ((x ∘ p) - s) ≠ 0 → x ∈ Ω)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) (hk : k ≠ 0) (u : sobolevGraphClosure n) :
    let g (x : Positions n) := permutationAverageMultiplier
      (labelledRegularizedOverlapMultiplier T σ b d ε) x ^ k
    ∃ v ∈ closedDirichletFormDomain Ω,
      (∀ t : Spins n, (v.val (t, none) : Positions n → ℂ) =ᵐ[volume]
        fun x => g x • u.val (t, none) x) ∧
      ∀ (t : Spins n) (i : Fin n) (j : Fin 3),
        (v.val (t, some (i, j)) : Positions n → ℂ) =ᵐ[volume] fun x =>
          g x • u.val (t, some (i, j)) x +
            fderiv ℝ g x (coordinateDirection i j) • u.val (t, none) x := by
  intro g
  let f := labelledRegularizedOverlapMultiplier T σ b d ε
  let F := permutationAverageMultiplier f
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_permutationAverageMultiplier (contDiff_labelledRegularizedOverlapMultiplier T σ hb hd hε)).pow k
  have hF : HasCompactSupport F := hasCompactSupport_permutationAverageMultiplier
    (hasCompactSupport_labelledRegularizedOverlapMultiplier T σ ε hdc)
  have hs : HasCompactSupport g := hF.mono (fun x hx h => by
    apply hx
    change F x = 0 at h
    change F x ^ k = 0
    rw [h, zero_pow hk])
  have hPerm (p : Equiv.Perm (Fin n)) (x : Positions n) : g (x ∘ p) = g x :=
    congrArg (fun r : ℝ => r ^ k) (permutationAverageMultiplier_permutation f p x)
  have hSupp (x : Positions n) (hx : g x ≠ 0) : x ∈ Ω := by
    by_contra hout
    have hTerm (p : Equiv.Perm (Fin n)) : f (x ∘ p) = 0 := by
      unfold f labelledRegularizedOverlapMultiplier
      exact Finset.sum_eq_zero (fun s hs => by
        have hz : d ((x ∘ p) - s) = 0 := not_ne_iff.mp (fun h => hout (hSupport p s hs x h))
        simp [hz])
    apply hx
    change (permutationAverageMultiplier f x) ^ k = 0
    simp only [permutationAverageMultiplier, hTerm, Finset.sum_const_zero, mul_zero, zero_pow hk]
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hg.continuous
  have hCoord (ij : Fin n × Fin 3) :
      ∃ B : ℝ, ∀ x, ‖fderiv ℝ g x (coordinateDirection ij.1 ij.2)‖ ≤ B :=
    (hs.fderiv_apply ℝ (coordinateDirection ij.1 ij.2)).exists_bound_of_continuous
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
  choose C hC using hCoord
  let D := ∑ ij, max (C ij) 0
  have hDeriv (x : Positions n) (i : Fin n) (j : Fin 3) :
      ‖fderiv ℝ g x (coordinateDirection i j)‖ ≤ D :=
    ((hC (i, j) x).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun ij _ => le_max_right (C ij) 0) (Finset.mem_univ (i, j)))
  exact ⟨scalarMultiplier g hg hB hDeriv hPerm u,
    scalarMultiplier_mem_closedDirichletFormDomain Ω g hg hB hDeriv hPerm hSupp u,
    scalarMultiplier_mass_ae g hg hB hDeriv hPerm u,
    scalarMultiplier_derivative_ae g hg hB hDeriv hPerm u⟩

end Isomerization
