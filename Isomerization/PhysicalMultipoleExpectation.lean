import Isomerization.PhysicalMultipoleBound

open MeasureTheory Set Filter

noncomputable section

namespace Isomerization

variable {n : ℕ}

def clusterCrossKernelSum (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {a b : ℕ} (c₁ c₂ : Spatial) (P : Spatial → ℝ) (x : Positions a) (y : Positions b) : ℝ :=
  signedChargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
    (fun i => fragmentChargePosition m Y ν false x i - c₁)
    (fun j => fragmentChargePosition m Y ν true y j - c₂) P

/-- The expectation of a relative-coordinate kernel in an unprojected separated trial. -/
def clusterCrossKernelExpectation (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (S : Finset (Fin n)) (ψ : Spinor S.card) (u : Spinor (n - S.card))
    (c₁ c₂ : Spatial) (P : Spatial → ℝ) : ℝ :=
  ∑ s, ∑ t, ∫ p : Positions S.card × Positions (n - S.card),
    clusterCrossKernelSum m Y ν c₁ c₂ P p.1 p.2 * (‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2)

/-- The sixth radial moment against the spin-summed density of one fragment. -/
def clusterChargeRadiusMoment6 (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (side : Bool) (c : Spatial) (ψ : Spinor n) : ℝ :=
  ∑ s, ∫ x, chargeRadiusMoment6 (fragmentPointCharge m ν side)
    (fun i => fragmentChargePosition m Y ν side x i - c) * ‖ψ s x‖ ^ 2

theorem measurable_clusterCrossKernelSum (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (c₁ c₂ : Spatial) (P : Spatial → ℝ) (hP : Measurable P) :
    Measurable (fun p : Positions a × Positions b => clusterCrossKernelSum m Y ν c₁ c₂ P p.1 p.2) := by
  unfold clusterCrossKernelSum signedChargeCrossSum
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  refine measurable_const.mul (hP.comp (Continuous.measurable ?_))
  exact (((continuous_fragmentChargePosition m Y ν true j).comp continuous_snd).sub continuous_const).sub
    (((continuous_fragmentChargePosition m Y ν false i).comp continuous_fst).sub continuous_const)

theorem continuous_clusterCrossKernelSum (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (c₁ c₂ : Spatial) (P : Spatial → ℝ) (hP : Continuous P) :
    Continuous (fun p : Positions a × Positions b => clusterCrossKernelSum m Y ν c₁ c₂ P p.1 p.2) := by
  unfold clusterCrossKernelSum signedChargeCrossSum
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  refine continuous_const.mul (hP.comp ?_)
  exact (((continuous_fragmentChargePosition m Y ν true j).comp continuous_snd).sub continuous_const).sub
    (((continuous_fragmentChargePosition m Y ν false i).comp continuous_fst).sub continuous_const)

private theorem integrable_clusterChargeRadiusMoment6_density (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (side : Bool) (c : Spatial) (ψ : Positions n → ℂ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => chargeRadiusMoment6 (fragmentPointCharge m ν side)
      (fun i => fragmentChargePosition m Y ν side x i - c) * ‖ψ x‖ ^ 2) := by
  have hcont : Continuous (fun x : Positions n => chargeRadiusMoment6 (fragmentPointCharge m ν side)
      (fun i => fragmentChargePosition m Y ν side x i - c)) := by
    unfold chargeRadiusMoment6
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      ((((continuous_fragmentChargePosition m Y ν side i).sub continuous_const).norm).pow 6)
  exact (hcont.mul (hψ.norm.pow 2)).integrable_of_hasCompactSupport
    ((hψc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left)

private theorem hasCompactSupport_product_density {a b : ℕ} (ψ : Positions a → ℂ)
    (u : Positions b → ℂ) (hψ : HasCompactSupport ψ) (hu : HasCompactSupport u) :
    HasCompactSupport (fun p : Positions a × Positions b => ‖ψ p.1‖ ^ 2 * ‖u p.2‖ ^ 2) := by
  change IsCompact (closure _)
  have hc : IsCompact (tsupport ψ ×ˢ tsupport u) := hψ.prod hu
  refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ (isClosed_closure.prod isClosed_closure))
  intro p hp
  have h : ‖ψ p.1‖ ^ 2 * ‖u p.2‖ ^ 2 ≠ 0 := hp
  exact ⟨subset_closure (show ψ p.1 ≠ 0 from fun hz => h (by simp [hz])),
    subset_closure (show u p.2 ≠ 0 from fun hz => h (by simp [hz]))⟩

private theorem abs_integral_sub_le_of_abs_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F P M : X → ℝ} (hF : AEStronglyMeasurable F μ) (hP : Integrable P μ) (hM : Integrable M μ)
    (hb : ∀ x, |F x - P x| ≤ M x) : |(∫ x, F x ∂μ) - ∫ x, P x ∂μ| ≤ ∫ x, M x ∂μ := by
  have hd : Integrable (fun x => F x - P x) μ := hM.mono'
    (hF.sub hP.aestronglyMeasurable) (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have hF' : Integrable F μ := (hd.add hP).congr (.of_forall fun x => sub_add_cancel (F x) (P x))
  rw [← integral_sub hF' hP, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hd.norm hM fun x => by simpa only [Real.norm_eq_abs] using hb x)

/-- For compact separated factors, the physical expectation differs from
the kernel approximation by the two individual sixth moments times the
opposite masses and total absolute charges. -/
theorem clusterCrossFormExpectation_sub_kernel_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (ψ : Spinor S.card) (u : Spinor (n - S.card))
    (hψ : ∀ s, Continuous (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, Continuous (u t) ∧ HasCompactSupport (u t))
    (c₁ c₂ : Spatial) (P : Spatial → ℝ) (hP : Continuous P) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hleft : ∀ s x, ψ s x ≠ 0 → ∀ i, ‖fragmentChargePosition m Y ν false x i - c₁‖ ≤ R / 10)
    (hright : ∀ t y, u t y ≠ 0 → ∀ j, ‖fragmentChargePosition m Y ν true y j - c₂‖ ≤ R / 10)
    (herr : ∀ z : Spatial, 5 * ‖z‖ ≤ R → |‖(c₂ - c₁) + z‖⁻¹ - P z| ≤ C * ‖z‖ ^ 6 / R ^ 7) :
    |clusterCrossFormExpectation m Y ν S ψ u - clusterCrossKernelExpectation m Y ν S ψ u c₁ c₂ P| ≤
      (64 * C / R ^ 7) *
        ((((nuclearFragment m ν true).electrons : ℝ) + ((n - S.card : ℕ) : ℝ)) *
          (clusterChargeRadiusMoment6 m Y ν false c₁ ψ * mass u) +
         ((nuclearFragment m ν false).electrons + S.card : ℝ) *
          (mass ψ * clusterChargeRadiusMoment6 m Y ν true c₂ u)) := by
  let L (x : Positions S.card) := chargeRadiusMoment6 (fragmentPointCharge m ν false)
    (fun i => fragmentChargePosition m Y ν false x i - c₁)
  let M (y : Positions (n - S.card)) := chargeRadiusMoment6 (fragmentPointCharge m ν true)
    (fun j => fragmentChargePosition m Y ν true y j - c₂)
  let a : ℝ := (nuclearFragment m ν false).electrons + S.card
  let b : ℝ := (nuclearFragment m ν true).electrons + ((n - S.card : ℕ) : ℝ)
  let K (p : Positions S.card × Positions (n - S.card)) := clusterCrossCoulomb m Y ν p.1 p.2
  let Q (p : Positions S.card × Positions (n - S.card)) := clusterCrossKernelSum m Y ν c₁ c₂ P p.1 p.2
  let d := 64 * C / R ^ 7
  have hK : Measurable K := by
    have he : K = fun p => clusterCrossKernelSum m Y ν c₁ c₂ (fun z => ‖(c₂ - c₁) + z‖⁻¹) p.1 p.2 :=
      funext fun p => clusterCrossCoulomb_signedChargeCrossSum m Y ν p.1 p.2 c₁ c₂
    rw [he]
    exact measurable_clusterCrossKernelSum m Y ν c₁ c₂ _
      ((continuous_const.add continuous_id).norm.measurable.inv)
  have hQ : Continuous Q := continuous_clusterCrossKernelSum m Y ν c₁ c₂ P hP
  have hst (s : Spins S.card) (t : Spins (n - S.card)) :
      |(∫ p, K p * (‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2)) -
       (∫ p, Q p * (‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2))| ≤
        d * (b * ((∫ x, L x * ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2) +
             a * ((∫ x, ‖ψ s x‖ ^ 2) * ∫ y, M y * ‖u t y‖ ^ 2)) := by
    let F (x : Positions S.card) := ‖ψ s x‖ ^ 2
    let G (y : Positions (n - S.card)) := ‖u t y‖ ^ 2
    let W (p : Positions S.card × Positions (n - S.card)) := F p.1 * G p.2
    let A (p : Positions S.card × Positions (n - S.card)) := (L p.1 * F p.1) * G p.2
    let B (p : Positions S.card × Positions (n - S.card)) := F p.1 * (M p.2 * G p.2)
    let major (p : Positions S.card × Positions (n - S.card)) := d * (b * A p + a * B p)
    have hW : Continuous W := (((hψ s).1.norm.pow 2).comp continuous_fst).mul
      (((hu t).1.norm.pow 2).comp continuous_snd)
    have hWc : HasCompactSupport W := hasCompactSupport_product_density (ψ s) (u t) (hψ s).2 (hu t).2
    have hA : Integrable A :=
      (integrable_clusterChargeRadiusMoment6_density m Y ν false c₁ (ψ s) (hψ s).1 (hψ s).2).mul_prod
        (continuous_compact_mass_integrable (hu t).1 (hu t).2)
    have hB : Integrable B := (continuous_compact_mass_integrable (hψ s).1 (hψ s).2).mul_prod
      (integrable_clusterChargeRadiusMoment6_density m Y ν true c₂ (u t) (hu t).1 (hu t).2)
    have hmajor : Integrable major := (((hA.const_mul b).add (hB.const_mul a)).const_mul d)
    have hbd (p : Positions S.card × Positions (n - S.card)) : |K p * W p - Q p * W p| ≤ major p := by
      by_cases h₁ : ψ s p.1 = 0
      · simp [major, A, B, W, F, h₁]
      by_cases h₂ : u t p.2 = 0
      · simp [major, A, B, W, G, h₂]
      have h := clusterCrossCoulomb_sub_kernel_le m Y ν p.1 p.2 c₁ c₂ P hR hC
        (hleft s p.1 h₁) (hright t p.2 h₂) herr
      dsimp only at h
      rw [absChargeSum_fragmentPointCharge m ν false S.card,
        absChargeSum_fragmentPointCharge m ν true (n - S.card)] at h
      have hh : |K p - Q p| ≤ d * (L p.1 * b + a * M p.2) := h
      have hW₀ : 0 ≤ W p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [← sub_mul, abs_mul, abs_of_nonneg hW₀]
      exact (mul_le_mul_of_nonneg_right hh hW₀).trans_eq (by dsimp [major, A, B, W]; ring)
    have hQW : Integrable (fun p => Q p * W p) := by
      letI : IsFiniteMeasureOnCompacts (volume : Measure (Positions S.card × Positions (n - S.card))) :=
        Measure.prod.instIsFiniteMeasureOnCompacts (volume : Measure (Positions S.card))
          (volume : Measure (Positions (n - S.card)))
      exact (hQ.mul hW).integrable_of_hasCompactSupport hWc.mul_left
    have hstep := abs_integral_sub_le_of_abs_bound (hK.mul hW.measurable).aestronglyMeasurable hQW hmajor hbd
    refine hstep.trans_eq ?_
    have hIA : (∫ p, A p) = (∫ x, L x * F x) * (∫ y, G y) := integral_prod_mul (fun x => L x * F x) G
    have hIB : (∫ p, B p) = (∫ x, F x) * (∫ y, M y * G y) := integral_prod_mul F (fun y => M y * G y)
    change (∫ p, d * (b * A p + a * B p)) = _
    rw [integral_const_mul, integral_add (hA.const_mul b) (hB.const_mul a),
      integral_const_mul, integral_const_mul, hIA, hIB]
  change |(∑ s, ∑ t, ∫ p, K p * (‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2)) -
      (∑ s, ∑ t, ∫ p, Q p * (‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2))| ≤
    d * (b * (clusterChargeRadiusMoment6 m Y ν false c₁ ψ * mass u) +
      a * (mass ψ * clusterChargeRadiusMoment6 m Y ν true c₂ u))
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s : Spins S.card, ∑ t : Spins (n - S.card),
        |(∫ p, K p * (‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2)) -
         (∫ p, Q p * (‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ s : Spins S.card, ∑ t : Spins (n - S.card),
        d * (b * ((∫ x, L x * ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2) +
             a * ((∫ x, ‖ψ s x‖ ^ 2) * ∫ y, M y * ‖u t y‖ ^ 2)) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hst s t
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      simp only [clusterChargeRadiusMoment6, mass, L, M, ← Finset.sum_mul]

end Isomerization
