import Isomerization.ClosedScalarMultiplier
import Isomerization.ClosedVariational

open MeasureTheory Filter
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem spinorL2_integrable_norm_sq (u : SpinorL2 n) :
    Integrable (fun x => ‖u x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

theorem spinorL2_norm_sq_eq_integral (u : SpinorL2 n) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u)]
  exact integral_congr_ae (.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

theorem closedMass_eq_integral (u : sobolevGraphClosure n) :
    closedMass u = ∑ s : Spins n, ∫ x, ‖u.val (s, none) x‖ ^ 2 := by
  rw [closedMass, closedMassPair_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (u.val (s, none))).trans
    (spinorL2_norm_sq_eq_integral (u.val (s, none)))

theorem closedGraph_norm_sq_eq_mass_add_derivative_integrals (u : sobolevGraphClosure n) :
    ‖u‖ ^ 2 = closedMass u +
       ∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ∫ x, ‖u.val (s, some (i, j)) x‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, closedMass_eq_integral]
  simp_rw [Fintype.sum_option, Fintype.sum_prod_type, spinorL2_norm_sq_eq_integral]
  exact Finset.sum_add_distrib

section Multiplier

variable (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
  (hB : ∀ x, ‖f x‖ ≤ B)
  (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
  (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)

private theorem scalarMultiplier_mass_sq_ae (u : sobolevGraphClosure n) (s : Spins n) :
    (fun x => ‖(scalarMultiplier f hf hB hD hperm u).val (s, none) x‖ ^ 2) =ᵐ[volume]
      fun x => f x ^ 2 * ‖u.val (s, none) x‖ ^ 2 := by
  filter_upwards [scalarMultiplier_mass_ae f hf hB hD hperm u s] with x hx
  rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem closedMass_scalarMultiplier_eq_integral (u : sobolevGraphClosure n) :
    closedMass (scalarMultiplier f hf hB hD hperm u) =
      ∑ s : Spins n, ∫ x, f x ^ 2 * ‖u.val (s, none) x‖ ^ 2 := by
  rw [closedMass_eq_integral]
  exact Finset.sum_congr rfl fun s _ =>
    integral_congr_ae (scalarMultiplier_mass_sq_ae f hf hB hD hperm u s)

theorem ofReal_closedMass_scalarMultiplier_eq_lintegral (u : sobolevGraphClosure n) :
    ENNReal.ofReal (closedMass (scalarMultiplier f hf hB hD hperm u)) =
      ∑ s : Spins n, ∫⁻ x, ENNReal.ofReal (f x ^ 2 * ‖u.val (s, none) x‖ ^ 2) := by
  rw [closedMass_scalarMultiplier_eq_integral]
  have hnonneg (s : Spins n) (x : Positions n) : 0 ≤ f x ^ 2 * ‖u.val (s, none) x‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [ENNReal.ofReal_sum_of_nonneg fun s _ => integral_nonneg (hnonneg s)]
  apply Finset.sum_congr rfl
  intro s _
  exact ofReal_integral_eq_lintegral_ofReal
    ((spinorL2_integrable_norm_sq ((scalarMultiplier f hf hB hD hperm u).val (s, none))).congr
      (scalarMultiplier_mass_sq_ae f hf hB hD hperm u s))
    (.of_forall (hnonneg s))

end Multiplier

private theorem integrable_weighted_entry_sq (f : Positions n → ℝ) (hf : Continuous f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (u : SpinorL2 n) :
    Integrable (fun x => f x ^ 2 * ‖u x‖ ^ 2) := by
  apply (spinorL2_integrable_norm_sq (scalarMultiplierL2 f hf hB u)).congr
  filter_upwards [scalarMultiplierL2_ae f hf hB u] with x hx
  rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

section Derivatives

variable (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
  (hB : ∀ x, ‖f x‖ ≤ B)
  (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
  (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)

/-- The closed product rule bounds weighted derivatives by the derivative
energy of the localized state and the squared gradient of the weight. -/
theorem integral_weighted_jet_sq_le (u : sobolevGraphClosure n) {A b : ℝ}
    (hgrad : ∀ x, (∑ i : Fin n, ∑ j : Fin 3,
      (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤ A + b * f x ^ 2) :
    let v := scalarMultiplier f hf hB hD hperm u
    (∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3,
        ∫ x, f x ^ 2 * ‖u.val (s, some (i, j)) x‖ ^ 2) ≤
      2 * (‖v‖ ^ 2 - closedMass v) + 2 * (A * closedMass u + b * closedMass v) := by
  let v := scalarMultiplier f hf hB hD hperm u
  let a (i : Fin n) (j : Fin 3) (x : Positions n) := fderiv ℝ f x (coordinateDirection i j)
  let W (s : Spins n) (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  let V (s : Spins n) (i : Fin n) (j : Fin 3) (x : Positions n) :=
    ‖v.val (s, some (i, j)) x‖ ^ 2
  have hW (s : Spins n) : Integrable (W s) := spinorL2_integrable_norm_sq (u.val (s, none))
  have hV (s : Spins n) (i : Fin n) (j : Fin 3) : Integrable (V s i j) :=
    spinorL2_integrable_norm_sq (v.val (s, some (i, j)))
  have hWf (s : Spins n) : Integrable (fun x => f x ^ 2 * W s x) :=
    integrable_weighted_entry_sq f hf.continuous hB (u.val (s, none))
  have hWa (s : Spins n) (i : Fin n) (j : Fin 3) : Integrable (fun x => a i j x ^ 2 * W s x) :=
    integrable_weighted_entry_sq (a i j)
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) (fun x => hD x i j)
      (u.val (s, none))
  have hlocal (s : Spins n) (i : Fin n) (j : Fin 3) :
      (∫ x, f x ^ 2 * ‖u.val (s, some (i, j)) x‖ ^ 2) ≤
        2 * (∫ x, V s i j x) + 2 * (∫ x, a i j x ^ 2 * W s x) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hV s i j).const_mul 2) ((hWa s i j).const_mul 2)]
    apply integral_mono_ae (integrable_weighted_entry_sq f hf.continuous hB (u.val (s, some (i, j))))
      (((hV s i j).const_mul 2).add ((hWa s i j).const_mul 2))
    filter_upwards [scalarMultiplier_derivative_ae f hf hB hD hperm u s i j] with x hx
    let L := v.val (s, some (i, j)) x
    let R := a i j x • u.val (s, none) x
    have heq : f x • u.val (s, some (i, j)) x = L - R := by
      change _ = v.val (s, some (i, j)) x - R
      rw [show v.val (s, some (i, j)) x = f x • u.val (s, some (i, j)) x + R from hx, add_sub_cancel_right]
    have hs : ‖L - R‖ ^ 2 ≤ (‖L‖ + ‖R‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 (norm_sub_le _ _)
    have hr : ‖R‖ ^ 2 = a i j x ^ 2 * W s x := by
      change ‖a i j x • u.val (s, none) x‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hl : ‖f x • u.val (s, some (i, j)) x‖ ^ 2 = f x ^ 2 * ‖u.val (s, some (i, j)) x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    change f x ^ 2 * ‖u.val (s, some (i, j)) x‖ ^ 2 ≤ 2 * ‖L‖ ^ 2 + 2 * (a i j x ^ 2 * W s x)
    rw [← hl, heq, ← hr]
    nlinarith only [hs, sq_nonneg (‖L‖ - ‖R‖)]
  have herror (s : Spins n) :
      (∑ i : Fin n, ∑ j : Fin 3, ∫ x, a i j x ^ 2 * W s x) ≤
        A * (∫ x, W s x) + b * (∫ x, f x ^ 2 * W s x) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hW s).const_mul A) ((hWf s).const_mul b)]
    have hi (i : Fin n) : Integrable (fun x => ∑ j : Fin 3, a i j x ^ 2 * W s x) :=
      integrable_finset_sum Finset.univ fun j _ => hWa s i j
    have hj (i : Fin n) : (∫ x, ∑ j : Fin 3, a i j x ^ 2 * W s x) =
        ∑ j : Fin 3, ∫ x, a i j x ^ 2 * W s x :=
      integral_finset_sum Finset.univ fun j _ => hWa s i j
    simp_rw [← hj]
    rw [← integral_finset_sum Finset.univ fun i _ => hi i]
    apply integral_mono (integrable_finset_sum Finset.univ fun i _ => hi i)
      (((hW s).const_mul A).add ((hWf s).const_mul b))
    intro x
    change (∑ i : Fin n, ∑ j : Fin 3, a i j x ^ 2 * W s x) ≤ A * W s x + b * (f x ^ 2 * W s x)
    simpa only [Finset.sum_mul, add_mul, mul_assoc] using
      (mul_le_mul_of_nonneg_right (hgrad x) (sq_nonneg (‖u.val (s, none) x‖)))
  have herrorSum : (∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ∫ x, a i j x ^ 2 * W s x) ≤
      A * closedMass u + b * closedMass v := by
    rw [closedMass_eq_integral u, show closedMass v = _ from closedMass_scalarMultiplier_eq_integral f hf hB hD hperm u]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => herror s
  have hv : (∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ∫ x, V s i j x) =
      ‖v‖ ^ 2 - closedMass v := by
    rw [closedGraph_norm_sq_eq_mass_add_derivative_integrals, add_sub_cancel_left]
  change _ ≤ 2 * (‖v‖ ^ 2 - closedMass v) + 2 * (A * closedMass u + b * closedMass v)
  calc
    _ ≤ ∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3,
        (2 * (∫ x, V s i j x) + 2 * (∫ x, a i j x ^ 2 * W s x)) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlocal s i j
    _ = 2 * (‖v‖ ^ 2 - closedMass v) +
        2 * (∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ∫ x, a i j x ^ 2 * W s x) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left herrorSum (by norm_num)) _

theorem lintegral_weighted_jet_sq_le (u : sobolevGraphClosure n) {A b : ℝ}
    (hgrad : ∀ x, (∑ i : Fin n, ∑ j : Fin 3,
      (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤ A + b * f x ^ 2) :
    let v := scalarMultiplier f hf hB hD hperm u
    (∑ a : Spins n × (Fin n × Fin 3),
        ∫⁻ x, ENNReal.ofReal (f x ^ 2 * ‖u.val (a.1, some a.2) x‖ ^ 2)) ≤
      ENNReal.ofReal (2 * (‖v‖ ^ 2 - closedMass v) + 2 * (A * closedMass u + b * closedMass v)) := by
  have hnonneg (a : Spins n × (Fin n × Fin 3)) (x : Positions n) :
      0 ≤ f x ^ 2 * ‖u.val (a.1, some a.2) x‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have heq (a : Spins n × (Fin n × Fin 3)) :
      ENNReal.ofReal (∫ x, f x ^ 2 * ‖u.val (a.1, some a.2) x‖ ^ 2) =
        ∫⁻ x, ENNReal.ofReal (f x ^ 2 * ‖u.val (a.1, some a.2) x‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal
      (integrable_weighted_entry_sq f hf.continuous hB (u.val (a.1, some a.2))) (.of_forall (hnonneg a))
  simp_rw [← heq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg (hnonneg a)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [Fintype.sum_prod_type]
  exact integral_weighted_jet_sq_le f hf hB hD hperm u hgrad

end Derivatives

/-- A common weighted L² bound on finitely many components passes to pointwise limits. -/
theorem weightedL2_lintegral_sum_le_of_tendsto {ι : Type*} [Fintype ι] (u : ι → SpinorL2 n)
    (f : ℕ → Positions n → ℝ) (g : Positions n → ℝ)
    (hf : ∀ k, AEMeasurable (f k) volume)
    (hfg : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (g x)))
    {M : ℝ≥0∞} (hbound : ∀ k, (∑ s : ι,
      ∫⁻ x, ENNReal.ofReal (f k x ^ 2 * ‖u s x‖ ^ 2)) ≤ M) :
    (∑ s : ι, ∫⁻ x, ENNReal.ofReal (g x ^ 2 * ‖u s x‖ ^ 2)) ≤ M := by
  let w (f' : Positions n → ℝ) (s : ι) (x : Positions n) :=
    ENNReal.ofReal (f' x ^ 2 * ‖u s x‖ ^ 2)
  have hw (f' : Positions n → ℝ) (h : AEMeasurable f' volume) (s : ι) :
      AEMeasurable (w f' s) volume :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((h.pow_const 2).mul ((Lp.aestronglyMeasurable (u s)).aemeasurable.norm.pow_const 2))
  have hg : AEMeasurable g volume := aemeasurable_of_tendsto_metrizable_ae' hf (.of_forall hfg)
  let W (k : ℕ) (x : Positions n) := ∑ s : ι, w (f k) s x
  have hWm (k : ℕ) : AEMeasurable (W k) volume :=
    Finset.aemeasurable_fun_sum _ fun s _ => hw (f k) (hf k) s
  have hW (x : Positions n) : Tendsto (fun k => W k x) atTop (𝓝 (∑ s : ι, w g s x)) := by
    apply tendsto_finset_sum
    intro s _
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hfg x).pow 2).mul tendsto_const_nhds)
  have hb (k : ℕ) : (∫⁻ x, W k x) ≤ M := by
    unfold W
    rw [lintegral_finset_sum' _ fun s _ => hw (f k) (hf k) s]
    exact hbound k
  change (∑ s : ι, ∫⁻ x, w g s x) ≤ M
  rw [← lintegral_finset_sum' _ fun s _ => hw g hg s]
  calc
    _ = ∫⁻ x, liminf (fun k => W k x) atTop :=
      lintegral_congr fun x => (hW x).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, W k x) atTop := lintegral_liminf_le' hWm
    _ ≤ M := liminf_le_of_le (h := fun b h => by
      obtain ⟨k, hk⟩ := h.exists
      exact hk.trans (hb k))

theorem closedWeightedMass_lintegral_le_of_tendsto (u : sobolevGraphClosure n)
    (f : ℕ → Positions n → ℝ) (g : Positions n → ℝ)
    (hf : ∀ k, AEMeasurable (f k) volume)
    (hfg : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (g x)))
    {M : ℝ≥0∞} (hbound : ∀ k, (∑ s : Spins n,
      ∫⁻ x, ENNReal.ofReal (f k x ^ 2 * ‖u.val (s, none) x‖ ^ 2)) ≤ M) :
    (∑ s : Spins n, ∫⁻ x, ENNReal.ofReal (g x ^ 2 * ‖u.val (s, none) x‖ ^ 2)) ≤ M :=
  weightedL2_lintegral_sum_le_of_tendsto (fun s : Spins n => u.val (s, none)) f g hf hfg hbound

end Isomerization
