import Isomerization.GroundDipoleSourceMoments
import Isomerization.AmbientProductBallCutoff
import Isomerization.ClusterSpinSlice
import Isomerization.LocalizedInversePairing

open Filter MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1500000

variable {n : ℕ}

/-- The physical spin-summed operator corresponding to the scaled product of ball cutoffs. -/
abbrev scaledProductPhysicalCutoff (c : Positions n) (R : ℝ) :
    FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n :=
  ambientScaledProductBallCutoff c R

/-- The physical value obtained by multiplying each component by an exponential weight. -/
def ambientExponentialL2 (c : Positions n) (r : ℝ) (u : FermionAmbientL2 n)
    (hu : ∀ s, MemLp (fun x => Real.exp (r * ‖x - c‖) • u s x) 2 volume) :
    FermionAmbientL2 n :=
  WithLp.toLp 2 (fun s => (hu s).toLp (fun x => Real.exp (r * ‖x - c‖) • u s x))

private theorem ambientExponentialL2_ae (c : Positions n) (r : ℝ) (u : FermionAmbientL2 n)
    (hu : ∀ s, MemLp (fun x => Real.exp (r * ‖x - c‖) • u s x) 2 volume) (s : Spins n) :
    (ambientExponentialL2 c r u hu s : Positions n → ℂ) =ᵐ[volume]
      fun x => Real.exp (r * ‖x - c‖) • u s x :=
  (hu s).coeFn_toLp

private theorem norm_one_sub_scaledProductBallCutoff_le (c x : Positions n)
    {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    ‖1 - scaledProductBallCutoff c R x‖ ≤ (2 * Real.exp (-r * (R / 16))) * Real.exp (r * ‖x - c‖) := by
  by_cases hx : ‖x - c‖ ≤ R / 16
  · have hc : ∀ i, dist (x i) (c i) ≤ R / 16 := by
      intro i
      rw [dist_eq_norm]
      exact (norm_le_pi_norm (x - c) i).trans hx
    rw [scaledProductBallCutoff_one c x hR hc, sub_self, norm_zero]
    positivity
  have hExp : 1 ≤ Real.exp (-r * (R / 16)) * Real.exp (r * ‖x - c‖) := by
    rw [← Real.exp_add]
    apply Real.one_le_exp
    nlinarith only [mul_nonneg hr (sub_nonneg.mpr (le_of_not_ge hx))]
  calc
    _ ≤ ‖(1 : ℝ)‖ + ‖scaledProductBallCutoff c R x‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith only [scaledProductBallCutoff_norm_le_one c R x, norm_one (α := ℝ)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 2)]

/-- Convert a physical weighted (L^2) bound into the exponentially small
error from the prescribed (R/16)-to-(R/8) product cutoff. -/
theorem norm_sub_scaledProductPhysicalCutoff_le_exponential (c : Positions n)
    (u : FermionAmbientL2 n) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hu : ∀ s, MemLp (fun x => Real.exp (r * ‖x - c‖) • u s x) 2 volume) :
    ‖u - scaledProductPhysicalCutoff c R u‖ ≤
      (2 * Real.exp (-r * (R / 16))) * ‖ambientExponentialL2 c r u hu‖ := by
  let α := 2 * Real.exp (-r * (R / 16))
  have hα : 0 ≤ α := by dsimp [α]; positivity
  let w := ambientExponentialL2 c r u hu
  let T := scaledProductPhysicalCutoff c R
  have hcomp (s : Spins n) : ‖(u - T u) s‖ ≤ α * ‖w s‖ := by
    change ‖u s - T u s‖ ≤ _
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (u s) (T u s), ambientExponentialL2_ae c r u hu s,
      ambientScaledProductBallCutoff_ae c R u s] with x h₁ h₂ h₃
    have h₃' : T u s x = scaledProductBallCutoff c R x • u s x := h₃
    change ‖(u s - T u s) x‖ ≤ α * ‖w s x‖
    rw [h₁, Pi.sub_apply, h₃', show w s x = _ from h₂]
    rw [show u s x - scaledProductBallCutoff c R x • u s x =
      (1 - scaledProductBallCutoff c R x) • u s x by rw [sub_smul, one_smul],
      norm_smul, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
        norm_one_sub_scaledProductBallCutoff_le c x hR hr) (norm_nonneg _)
  change ‖u - T u‖ ≤ α * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα (norm_nonneg _))).mpr (hcomp s)

/-- Subtracting a low projection costs its own cutoff tail, with the
operator applied on the same physical spin-summed space. -/
theorem norm_sub_scaledProductPhysicalCutoff_projected_le (c : Positions n) (R : ℝ)
    (P : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n) (u : FermionAmbientL2 n) :
    let T := scaledProductPhysicalCutoff c R
    ‖(u - P u) - T (u - P u)‖ ≤ ‖u - T u‖ + ‖P u - T (P u)‖ := by
  let T := scaledProductPhysicalCutoff c R
  change ‖(u - P u) - T (u - P u)‖ ≤ _
  rw [map_sub, sub_sub_sub_comm]
  exact norm_sub_le _ _

/-- An inverse-radius error on the source and a relative inverse-radius
error on the low space give an inverse-radius error for the projected source. -/
theorem norm_sub_scaledProductPhysicalCutoff_projected_le_inv_radius
    (c : Positions n) {R A B K M : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (P : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n) (u : FermionAmbientL2 n)
    (hPu : ‖P u‖ ≤ ‖u‖) (hu : ‖u‖ ≤ K * M)
    (hSource : ‖u - scaledProductPhysicalCutoff c R u‖ ≤ (A / R) * M)
    (hLow : ‖P u - scaledProductPhysicalCutoff c R (P u)‖ ≤ (B / R) * ‖P u‖) :
    let T := scaledProductPhysicalCutoff c R
    ‖(u - P u) - T (u - P u)‖ ≤ ((A + B * K) / R) * M := by
  refine (norm_sub_scaledProductPhysicalCutoff_projected_le c R P u).trans ?_
  calc
    _ ≤ (A / R) * M + (B / R) * (K * M) :=
      add_le_add hSource (hLow.trans (mul_le_mul_of_nonneg_left (hPu.trans hu) (div_nonneg hB hR.le)))
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- A projected source with weighted source and low-component values
inherits the sum of their two exponential cutoff estimates. -/
theorem norm_sub_scaledProductPhysicalCutoff_projected_le_exponential
    (c : Positions n) (P : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n)
    (u : FermionAmbientL2 n) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hu : ∀ s, MemLp (fun x => Real.exp (r * ‖x - c‖) • u s x) 2 volume)
    (hP : ∀ s, MemLp (fun x => Real.exp (r * ‖x - c‖) • P u s x) 2 volume) :
    let T := scaledProductPhysicalCutoff c R
    ‖(u - P u) - T (u - P u)‖ ≤ (2 * Real.exp (-r * (R / 16))) *
      (‖ambientExponentialL2 c r u hu‖ + ‖ambientExponentialL2 c r (P u) hP‖) := by
  rw [mul_add]
  exact (norm_sub_scaledProductPhysicalCutoff_projected_le c R P u).trans
    (add_le_add (norm_sub_scaledProductPhysicalCutoff_le_exponential c u hR hr hu)
      (norm_sub_scaledProductPhysicalCutoff_le_exponential c (P u) hR hr hP))

/-- The twice-cut source defect in the finite-source pairing theorem is
controlled by the same weighted physical norm. -/
theorem norm_scaledProductPhysicalCutoffSquared_sub_le_exponential
    (c : Positions n) (u : FermionAmbientL2 n) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (hu : ∀ s, MemLp (fun x => Real.exp (r * ‖x - c‖) • u s x) 2 volume) :
    let T := scaledProductPhysicalCutoff c R
    ‖T (T u) - u‖ ≤ (4 * Real.exp (-r * (R / 16))) * ‖ambientExponentialL2 c r u hu‖ := by
  let T := scaledProductPhysicalCutoff c R
  have hT (z : FermionAmbientL2 n) : ‖T z‖ ≤ ‖z‖ :=
    norm_ambientScaledProductBallCutoff_apply_le c R z
  calc
    ‖T (T u) - u‖ ≤ 2 * ‖T u - u‖ := norm_cutoffSquared_sub_le T hT u
    _ = 2 * ‖u - T u‖ := by rw [norm_sub_rev]
    _ ≤ 2 * ((2 * Real.exp (-r * (R / 16))) * ‖ambientExponentialL2 c r u hu‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_scaledProductPhysicalCutoff_le_exponential c u hR hr hu) zero_le_two
    _ = _ := by ring

theorem scaledProductBallCutoff_exp_le_inv_radius {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    Real.exp (-r * (R / 16)) ≤ (16 / r) / R := by
  have ht : 0 < r * (R / 16) := by positivity
  have he : r * (R / 16) ≤ Real.exp (r * (R / 16)) := by
    simpa using Real.pow_div_factorial_le_exp (r * (R / 16)) ht.le 1
  calc
    _ ≤ (r * (R / 16))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) ht).mpr he
    _ = _ := by simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring

/-- The inverse-radius bound has constant 32/r times the weighted physical norm. -/
theorem norm_sub_scaledProductPhysicalCutoff_le_inv_radius (c : Positions n)
    (u : FermionAmbientL2 n) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hu : ∀ s, MemLp (fun x => Real.exp (r * ‖x - c‖) • u s x) 2 volume) :
    ‖u - scaledProductPhysicalCutoff c R u‖ ≤ ((32 / r) / R) * ‖ambientExponentialL2 c r u hu‖ := by
  refine (norm_sub_scaledProductPhysicalCutoff_le_exponential c u hR hr.le hu).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ 2 * ((16 / r) / R) :=
      mul_le_mul_of_nonneg_left (scaledProductBallCutoff_exp_le_inv_radius hR hr) zero_le_two
    _ = _ := by ring

private theorem memLp_exp_smul_mono {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} {F : X → ℂ} (hf : Measurable f) (hg : Measurable g) (hle : ∀ x, f x ≤ g x)
    (hG : MemLp (fun x => Real.exp (g x) • F x) 2 μ) :
    MemLp (fun x => Real.exp (f x) • F x) 2 μ := by
  apply hG.of_le_mul (c := 1)
  · have heq : (fun x => Real.exp (f x) • F x) =
        fun x => Real.exp (f x - g x) • (Real.exp (g x) • F x) := by
      funext x
      rw [smul_smul, ← Real.exp_add, sub_add_cancel]
    rw [heq]
    exact (Real.continuous_exp.measurable.comp (hf.sub hg)).aestronglyMeasurable.smul
      hG.aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [one_mul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hle x)) (norm_nonneg _)

private theorem norm_le_clusterSplit_sum (S : Finset (Fin n)) (x : Positions n) :
    ‖x‖ ≤ ‖(electronicClusterFinSplit S x).1‖ + ‖(electronicClusterFinSplit S x).2‖ := by
  apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  by_cases hi : i ∈ S
  · rw [← electronicClusterFinSplit_left S x ⟨i, hi⟩]
    exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [← electronicClusterFinSplit_right S x ⟨i, hi⟩]
    exact (norm_le_pi_norm _ _).trans (le_add_of_nonneg_left (norm_nonneg _))

private theorem measurePreserving_centeredClusterSplit (S : Finset (Fin n)) (c : Positions n) :
    MeasurePreserving (fun x : Positions n => electronicClusterFinSplit S (x - c)) := by
  simpa only [Function.comp_apply, sub_eq_add_neg] using
    (measurePreserving_electronicClusterFinSplit S).comp (measurePreserving_add_right volume (-c))

/-- A physical double-dipole source in the assigned electronic coordinates,
formed from a finite complex combination of exact ground products. -/
def groundDipoleSourceSpinor {ι : Type*} (S : Finset (Fin n)) (c : Positions n)
    (e d₁ d₂ : Spatial) (I : Finset ι) (z : ι → ℂ)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)) : Spinor n :=
  fun s x =>
    let p := electronicClusterFinSplit S (x - c)
    let t := electronicClusterSpinSplit S s
    electronicDipoleInteraction e d₁ d₂ p •
      (∑ i ∈ I, z i * ((u i).val (t.1, none) p.1 * (v i).val (t.2, none) p.2))

/-- The cutoff tail is exponentially small for the actual full physical
double-dipole source and all finite combinations of ground products. The
rate depends on the two isolated fragments and is independent of the
position of their assigned centers. -/
theorem exists_groundDipoleSource_scaledProductPhysicalCutoff_tail {ι : Type*}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn : 0 < S.card) (hk : 0 < n - S.card)
    (hnZ : S.card ≤ m₁.electrons) (hkZ : n - S.card ≤ m₂.electrons) :
    ∃ r : ℝ, 0 < r ∧ ∀ (c : Positions n) (e d₁ d₂ : Spatial) (I : Finset ι) (z : ι → ℂ)
      (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      (∀ i ∈ I, IsClosedFragmentGroundMinimizer m₁ Y₁ S.card (u i)) →
      (∀ i ∈ I, IsClosedFragmentGroundMinimizer m₂ Y₂ (n - S.card) (v i)) →
      ∃ w : FermionAmbientL2 n,
        (∀ s, (w s : Positions n → ℂ) =ᵐ[volume] groundDipoleSourceSpinor S c e d₁ d₂ I z u v s) ∧
        ∃ hw : ∀ s, MemLp (fun x => Real.exp (r * ‖x - c‖) • w s x) 2 volume,
          ∀ {R : ℝ}, 0 < R → ‖w - scaledProductPhysicalCutoff c R w‖ ≤
            (2 * Real.exp (-r * (R / 16))) * ‖ambientExponentialL2 c r w hw‖ := by
  obtain ⟨a, b, ha, hb, hMem⟩ := exists_groundProduct_dipole_source_exponential_finiteSum_memLp
    m₁ Y₁ m₂ Y₂ hn hk hnZ hkZ (ι := ι)
  let r := min (a / 2) (b / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨r, hr, fun c e d₁ d₂ I z u v hu hv => ?_⟩
  let H := groundDipoleSourceSpinor S c e d₁ d₂ I z u v
  let P (x : Positions n) := electronicClusterFinSplit S (x - c)
  let wExp (x : Positions n) := a / 2 * ‖(P x).1‖ + b / 2 * ‖(P x).2‖
  have hP : MeasurePreserving P := measurePreserving_centeredClusterSplit S c
  have hExp : Measurable wExp :=
    (measurable_const.mul (hP.measurable.fst.norm)).add
      (measurable_const.mul (hP.measurable.snd.norm))
  have hsmall : Measurable (fun x : Positions n => r * ‖x - c‖) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).norm)).measurable
  have hdom (x : Positions n) : r * ‖x - c‖ ≤ wExp x := by
    calc
      _ ≤ r * (‖(P x).1‖ + ‖(P x).2‖) :=
        mul_le_mul_of_nonneg_left (norm_le_clusterSplit_sum S (x - c)) hr.le
      _ = r * ‖(P x).1‖ + r * ‖(P x).2‖ := mul_add _ _ _
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have hraw (s : Spins n) :
      MemLp (fun x => Real.exp (r * ‖x - c‖) • H s x) 2 volume :=
    memLp_exp_smul_mono hsmall hExp hdom
      ((hMem I z u v hu hv (electronicClusterSpinSplit S s).1 (electronicClusterSpinSplit S s).2
        e d₁ d₂).comp_measurePreserving hP)
  have hF (s : Spins n) : MemLp (H s) 2 volume := by
    simpa only [Real.exp_zero, one_smul] using
      (memLp_exp_smul_mono (measurable_const (a := (0 : ℝ))) hsmall
        (fun x => mul_nonneg hr.le (norm_nonneg (x - c))) (hraw s))
  let w : FermionAmbientL2 n := WithLp.toLp 2 fun s => (hF s).toLp (H s)
  have hw0 (s : Spins n) : (w s : Positions n → ℂ) =ᵐ[volume] H s := (hF s).coeFn_toLp
  have hw (s : Spins n) : MemLp (fun x => Real.exp (r * ‖x - c‖) • w s x) 2 volume := by
    refine (hraw s).ae_eq ?_
    filter_upwards [hw0 s] with x hx
    rw [hx]
  exact ⟨w, hw0, hw, fun {_} hR => norm_sub_scaledProductPhysicalCutoff_le_exponential c w hR hr.le hw⟩

private theorem memLp_mul_product {k : ℕ} {f : Positions n → ℂ} {g : Positions k → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hfM : StronglyMeasurable f) (hgM : StronglyMeasurable g) :
    MemLp (fun p : Positions n × Positions k => f p.1 * g p.2) 2 volume := by
  rw [Measure.volume_eq_prod]
  apply (memLp_two_iff_integrable_sq_norm
    (((hfM.comp_measurable measurable_fst).mul (hgM.comp_measurable measurable_snd)).aestronglyMeasurable)).mpr
  change Integrable (fun p : Positions n × Positions k => ‖f p.1 * g p.2‖ ^ 2) _
  simpa only [norm_mul, mul_pow] using
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mul_prod
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)

private theorem norm_exponential_dipole_product_le_unit {k : ℕ} (e d₁ d₂ : Spatial)
    (he : ‖e‖ ≤ 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : Positions n) (y : Positions k) (u v : ℂ) :
    ‖Real.exp (a / 2 * ‖x‖ + b / 2 * ‖y‖) • (electronicDipoleInteraction e d₁ d₂ (x, y) • (u * v))‖ ≤
      (4 * ((‖d₁‖ + (n : ℝ) / (a / 2)) * (‖d₂‖ + (k : ℝ) / (b / 2)))) *
        ‖(Real.exp (a * ‖x‖) • u) * (Real.exp (b * ‖y‖) • v)‖ := by
  let A := ‖d₁‖ + (n : ℝ) * ‖x‖
  let B := ‖d₂‖ + (k : ℝ) * ‖y‖
  let D₁ := ‖d₁‖ + (n : ℝ) / (a / 2)
  let D₂ := ‖d₂‖ + (k : ℝ) / (b / 2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD₁ : 0 ≤ D₁ := by dsimp [D₁]; positivity
  let l := Real.exp (a / 2 * ‖x‖)
  let r := Real.exp (b / 2 * ‖y‖)
  have hl : A * l ≤ D₁ * Real.exp (a * ‖x‖) :=
    affine_mul_exp_half_le ha (norm_nonneg _) (by positivity) (norm_nonneg _)
  have hr : B * r ≤ D₂ * Real.exp (b * ‖y‖) :=
    affine_mul_exp_half_le hb (norm_nonneg _) (by positivity) (norm_nonneg _)
  have hCoef : ‖electronicDipoleInteraction e d₁ d₂ (x, y)‖ ≤ 4 * (A * B) := by
    refine (norm_electronicDipoleInteraction_bound e d₁ d₂ x y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [(sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr he])
      (mul_nonneg hA hB)
  have hprod : 0 ≤ l * r := by dsimp [l, r]; positivity
  rw [Real.exp_add, norm_smul, norm_smul, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), norm_mul]
  change l * r * (‖electronicDipoleInteraction e d₁ d₂ (x, y)‖ * (‖u‖ * ‖v‖)) ≤ _
  calc
    _ ≤ l * r * ((4 * (A * B)) * (‖u‖ * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCoef
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hprod
    _ = 4 * ((A * l) * (B * r)) * (‖u‖ * ‖v‖) := by ring
    _ ≤ 4 * ((D₁ * Real.exp (a * ‖x‖)) * (D₂ * Real.exp (b * ‖y‖))) * (‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hl hr (mul_nonneg hB (Real.exp_nonneg _)) (mul_nonneg hD₁ (Real.exp_nonneg _)))
          (by norm_num)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      simp only [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      ring

/-- One physical cutoff estimate for every unit direction and every
coefficient vector on a fixed finite family of ground products. -/
theorem exists_uniform_groundDipoleSource_scaledProductPhysicalCutoff_tail
    {ι : Type*} [Fintype ι] (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hn : 0 < S.card) (hk : 0 < n - S.card)
    (hnZ : S.card ≤ m₁.electrons) (hkZ : n - S.card ≤ m₂.electrons)
    (d₁ d₂ : Spatial) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Y₁ S.card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Y₂ (n - S.card) (v i)) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ (c : Positions n) (e : Spatial), ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ),
        ∃ w : FermionAmbientL2 n,
          (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
            groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
          ‖w‖ ≤ K * ‖z‖ ∧ ∀ {R : ℝ}, 0 < R → ‖w - scaledProductPhysicalCutoff c R w‖ ≤
            (K * Real.exp (-r * (R / 16))) * ‖z‖ := by
  obtain ⟨a, ha, hU⟩ := exists_ground_exponentialValues_memLp m₁ Y₁ hn hnZ
  obtain ⟨b, hb, hV⟩ := exists_ground_exponentialValues_memLp m₂ Y₂ hk hkZ
  obtain ⟨_, _, hSource⟩ := exists_groundDipoleSource_scaledProductPhysicalCutoff_tail
    m₁ Y₁ m₂ Y₂ S hn hk hnZ hkZ (ι := ι)
  let r := min (a / 2) (b / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let C := 4 * ((‖d₁‖ + (S.card : ℝ) / (a / 2)) *
    (‖d₂‖ + ((n - S.card : ℕ) : ℝ) / (b / 2)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let X := Positions S.card × Positions (n - S.card)
  let sSplit := electronicClusterSpinSplit S
  let U (s : Spins n) (i : ι) (x : Positions S.card) :=
    Real.exp (a * ‖x‖) • (u i).val ((sSplit s).1, none) x
  let V (s : Spins n) (i : ι) (y : Positions (n - S.card)) :=
    Real.exp (b * ‖y‖) • (v i).val ((sSplit s).2, none) y
  let G (s : Spins n) (p : X) := ∑ i : ι, ‖U s i p.1 * V s i p.2‖
  have hG (s : Spins n) : MemLp (G s) 2 volume := by
    apply memLp_finset_sum Finset.univ
    intro i _
    apply MemLp.norm
    apply memLp_mul_product (hU (u i) (hu i) (sSplit s).1) (hV (v i) (hv i) (sSplit s).2)
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable.smul
        (Lp.stronglyMeasurable ((u i).val ((sSplit s).1, none)))
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).stronglyMeasurable.smul
        (Lp.stronglyMeasurable ((v i).val ((sSplit s).2, none)))
  let g : PiLp 2 (fun _ : Spins n => Lp ℝ 2 (volume : Measure X)) :=
    WithLp.toLp 2 (fun s => (hG s).toLp (G s))
  refine ⟨r, 2 * C * ‖g‖, hr, by positivity, fun c e he z => ?_⟩
  obtain ⟨w, hw0, _, _⟩ := hSource c e d₁ d₂ Finset.univ (fun i => z i) u v
    (fun i _ => hu i) (fun i _ => hv i)
  let P (x : Positions n) := electronicClusterFinSplit S (x - c)
  have hP : MeasurePreserving P := measurePreserving_centeredClusterSplit S c
  let H := groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v
  have hraw (s : Spins n) (x : Positions n) :
      ‖Real.exp (r * ‖x - c‖) • H s x‖ ≤ C * ‖z‖ * G s (P x) := by
    let t := Real.exp (a / 2 * ‖(P x).1‖ + b / 2 * ‖(P x).2‖)
    let W := electronicDipoleInteraction e d₁ d₂ (P x)
    let f (i : ι) := (u i).val ((sSplit s).1, none) (P x).1 *
      (v i).val ((sSplit s).2, none) (P x).2
    have hdom : r * ‖x - c‖ ≤ a / 2 * ‖(P x).1‖ + b / 2 * ‖(P x).2‖ := by
      calc
        _ ≤ r * (‖(P x).1‖ + ‖(P x).2‖) :=
          mul_le_mul_of_nonneg_left (norm_le_clusterSplit_sum S (x - c)) hr.le
        _ = r * ‖(P x).1‖ + r * ‖(P x).2‖ := mul_add _ _ _
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    calc
      _ ≤ ‖t • H s x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), t]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdom) (norm_nonneg _)
      _ = ‖∑ i, z i * (t • (W • f i))‖ := by
        change ‖t • (W • ∑ i, z i * f i)‖ = _
        congr 1
        simp only [Complex.real_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, ‖z i * (t • (W • f i))‖ := norm_sum_le _ _
      _ ≤ ∑ i, (C * ‖z‖) * ‖U s i (P x).1 * V s i (P x).2‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := norm_exponential_dipole_product_le_unit e d₁ d₂ he ha hb (P x).1 (P x).2
          ((u i).val ((sSplit s).1, none) (P x).1) ((v i).val ((sSplit s).2, none) (P x).2)
        rw [norm_mul]
        refine (mul_le_mul (PiLp.norm_apply_le z i) h (norm_nonneg _) (norm_nonneg _)).trans ?_
        exact le_of_eq (by ring)
      _ = _ := (Finset.mul_sum _ _ _).symm
  let Gs (s : Spins n) := Lp.compMeasurePreserving P hP (g s)
  have hGs (s : Spins n) : (Gs s : Positions n → ℝ) =ᵐ[volume] fun x => G s (P x) :=
    (Lp.coeFn_compMeasurePreserving (g s) hP).trans
      (hP.quasiMeasurePreserving.ae (hG s).coeFn_toLp)
  have hSum {A : ℝ} (hA : 0 ≤ A) (q : FermionAmbientL2 n)
      (hq : ∀ s, ‖q s‖ ≤ A * ‖g s‖) : ‖q‖ ≤ A * ‖g‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mpr (hq s)
  have hwhole : ‖w‖ ≤ (C * ‖z‖) * ‖g‖ := by
    apply hSum (mul_nonneg hC (norm_nonneg _))
    intro s
    rw [← Lp.norm_compMeasurePreserving (g s) hP]
    change ‖w s‖ ≤ (C * ‖z‖) * ‖Gs s‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hw0 s, hGs s] with x hx hg
    rw [hx, hg, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    calc
      ‖H s x‖ ≤ Real.exp (r * ‖x - c‖) * ‖H s x‖ := by
        exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hr.le (norm_nonneg _)))
      _ = ‖Real.exp (r * ‖x - c‖) • H s x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ _ := hraw s x
  refine ⟨w, hw0, hwhole.trans ?_, fun {R} hR => ?_⟩
  · calc
      _ = (C * ‖g‖) * ‖z‖ := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC (norm_nonneg g)]) (norm_nonneg z)
  let T := scaledProductPhysicalCutoff c R
  let α := (2 * Real.exp (-r * (R / 16))) * (C * ‖z‖)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hcomp (s : Spins n) : ‖(w - T w) s‖ ≤ α * ‖g s‖ := by
    rw [← Lp.norm_compMeasurePreserving (g s) hP]
    change ‖w s - T w s‖ ≤ α * ‖Gs s‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (w s) (T w s), ambientScaledProductBallCutoff_ae c R w s,
      hw0 s, hGs s] with x h₁ h₂ h₃ h₄
    change ‖(w s - T w s) x‖ ≤ α * ‖Gs s x‖
    rw [h₁, Pi.sub_apply, show T w s x = _ from h₂, show w s x = H s x from h₃, h₄]
    rw [show H s x - scaledProductBallCutoff c R x • H s x =
      (1 - scaledProductBallCutoff c R x) • H s x by rw [sub_smul, one_smul], norm_smul]
    have hG0 : 0 ≤ G s (P x) := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc
      _ ≤ ((2 * Real.exp (-r * (R / 16))) * Real.exp (r * ‖x - c‖)) * ‖H s x‖ :=
        mul_le_mul_of_nonneg_right (norm_one_sub_scaledProductBallCutoff_le c x hR hr.le) (norm_nonneg _)
      _ = (2 * Real.exp (-r * (R / 16))) * ‖Real.exp (r * ‖x - c‖) • H s x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), mul_assoc]
      _ ≤ α * ‖G s (P x)‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hG0]
        refine (mul_le_mul_of_nonneg_left (hraw s x) (by positivity)).trans ?_
        exact le_of_eq (by dsimp [α]; ring)
  have hAll : ‖w - T w‖ ≤ α * ‖g‖ := hSum hα _ hcomp
  exact hAll.trans (le_of_eq (by dsimp [α]; ring))

end Isomerization
