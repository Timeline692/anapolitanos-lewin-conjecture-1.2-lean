import Isomerization.ClosedExteriorGap
import Isomerization.ClosedJetIntegrals
import Isomerization.PotentialControl

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section
namespace Isomerization

variable {n : ℕ}

private def weightedMassEntry (s : Spins n) : sobolevGraphClosure n →L[ℂ] SpinorL2 n :=
  (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : JetIndex n => SpinorL2 n) (s, none)).comp
    (sobolevGraphClosure n).subtypeL

private theorem weighted_sqrt_mul_sq (c : ℝ) (hc : 0 ≤ c) (z : ℂ) :
    ‖Real.sqrt c • z‖ ^ 2 = c * ‖z‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c), Real.sq_sqrt hc]

set_option maxHeartbeats 1800000 in
/-- A nonnegative weighted mass bound on the smooth fermionic core passes
to the full closed graph. The proof extends bounded truncations first, then
uses monotone convergence. -/
theorem closedWeightedMass_integrable_of_coreBound
    (W : Positions n → ℝ) (hW : Measurable W) (hW₀ : ∀ x, 0 ≤ W x)
    (s : Spins n) {C : ℝ} (hC : 0 ≤ C)
    (hCore : ∀ ψ : FermionFormCore n,
      Integrable (fun x => W x * ‖ψ.val s x‖ ^ 2) ∧
      (∫ x, W x * ‖ψ.val s x‖ ^ 2) ≤ C * ‖formCoreGraph n ψ‖ ^ 2)
    (u : sobolevGraphClosure n) :
    Integrable (fun x => W x * ‖u.val (s, none) x‖ ^ 2) ∧
      (∫ x, W x * ‖u.val (s, none) x‖ ^ 2) ≤ C * ‖u‖ ^ 2 := by
  let a (k : ℕ) (x : Positions n) := Real.sqrt (min (W x) (k : ℝ))
  have hA (k : ℕ) : AEStronglyMeasurable (a k) :=
    (Real.continuous_sqrt.measurable.comp (hW.min measurable_const)).aestronglyMeasurable
  have hBound (k : ℕ) (x : Positions n) : ‖a k x‖ ≤ Real.sqrt k := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (min_le_right _ _)
  let M (k : ℕ) := (measurableScalarMultiplierL2 (a k) (hA k) (hBound k)).comp (weightedMassEntry s)
  have hSqu (k : ℕ) (v : sobolevGraphClosure n) :
      (fun x => ‖M k v x‖ ^ 2) =ᵐ[volume]
        fun x => min (W x) (k : ℝ) * ‖v.val (s, none) x‖ ^ 2 := by
    filter_upwards [measurableScalarMultiplierL2_ae (a k) (hA k) (hBound k) (weightedMassEntry s v)] with x hx
    change ‖M k v x‖ ^ 2 = _
    rw [show M k v x = a k x • v.val (s, none) x from hx]
    exact weighted_sqrt_mul_sq _ (le_min (hW₀ x) (Nat.cast_nonneg _)) _
  have hTrunc (k : ℕ) (v : sobolevGraphClosure n) :
      Integrable (fun x => min (W x) (k : ℝ) * ‖v.val (s, none) x‖ ^ 2) :=
    (spinorL2_integrable_norm_sq (M k v)).congr (hSqu k v)
  have hIntegral (k : ℕ) (v : sobolevGraphClosure n) :
      ‖M k v‖ ^ 2 = ∫ x, min (W x) (k : ℝ) * ‖v.val (s, none) x‖ ^ 2 :=
    (spinorL2_norm_sq_eq_integral (M k v)).trans (integral_congr_ae (hSqu k v))
  have hClosed (k : ℕ) (v : sobolevGraphClosure n) : ‖M k v‖ ^ 2 ≤ C * ‖v‖ ^ 2 := by
    refine (formCoreToClosure_denseRange n).induction_on v
      (isClosed_le ((M k).continuous.norm.pow 2) (continuous_const.mul (continuous_norm.pow 2))) ?_
    intro ψ
    rw [hIntegral]
    have hEq : (fun x => min (W x) (k : ℝ) * ‖(formCoreToClosure n ψ).val (s, none) x‖ ^ 2) =ᵐ[volume]
        fun x => min (W x) (k : ℝ) * ‖ψ.val s x‖ ^ 2 :=
      (formCoreGraph_massEntry ψ s).mono fun x hx => congrArg (fun z : ℂ => min (W x) (k : ℝ) * ‖z‖ ^ 2) hx
    rw [integral_congr_ae hEq]
    exact (integral_mono ((hTrunc k (formCoreToClosure n ψ)).congr hEq) (hCore ψ).1
      (fun x => mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))).trans (hCore ψ).2
  let w (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  let F (k : ℕ) (x : Positions n) := ENNReal.ofReal (min (W x) (k : ℝ) * w x)
  have hw : AEMeasurable w volume :=
    (Lp.aestronglyMeasurable (u.val (s, none))).norm.aemeasurable.pow_const 2
  have hMeas (k : ℕ) : AEMeasurable (F k) volume :=
    (((hW.min measurable_const).aemeasurable).mul hw).ennreal_ofReal
  have hMono (x : Positions n) : Monotone fun k => F k x := fun k l hkl =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.mpr hkl)) (sq_nonneg _))
  have hSup (x : Positions n) : (⨆ k, F k x) = ENNReal.ofReal (W x * w x) := by
    apply le_antisymm (iSup_le fun _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    obtain ⟨k, hk⟩ := exists_nat_ge (W x)
    exact le_iSup_of_le k (by simp only [min_eq_left hk, le_rfl])
  have hLin : (∫⁻ x, ENNReal.ofReal (W x * w x)) ≤ ENNReal.ofReal (C * ‖u‖ ^ 2) := by
    simp_rw [← hSup]
    rw [lintegral_iSup' hMeas (Eventually.of_forall hMono)]
    apply iSup_le
    intro k
    rw [← ofReal_integral_eq_lintegral_ofReal (hTrunc k u)
      (Eventually.of_forall fun x => mul_nonneg (le_min (hW₀ x) (Nat.cast_nonneg _)) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal ((hIntegral k u).ge.trans (hClosed k u))
  have hNonneg : 0 ≤ᵐ[volume] fun x => W x * w x :=
    Eventually.of_forall fun x => mul_nonneg (hW₀ x) (sq_nonneg _)
  have hInt : Integrable (fun x => W x * w x) :=
    ⟨(hW.aemeasurable.mul hw).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hNonneg).mpr (hLin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg] at hLin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _))).mp hLin

set_option maxHeartbeats 2300000 in
/-- The same weighted quadratic expectation is continuous in the graph norm. -/
theorem continuous_closedWeightedMass_of_coreBound
    (W : Positions n → ℝ) (hW : Measurable W) (hW₀ : ∀ x, 0 ≤ W x)
    (s : Spins n) {C : ℝ} (hC : 0 ≤ C)
    (hCore : ∀ ψ : FermionFormCore n,
      Integrable (fun x => W x * ‖ψ.val s x‖ ^ 2) ∧
      (∫ x, W x * ‖ψ.val s x‖ ^ 2) ≤ C * ‖formCoreGraph n ψ‖ ^ 2) :
    Continuous (fun u : sobolevGraphClosure n => ∫ x, W x * ‖u.val (s, none) x‖ ^ 2) := by
  let M := weightedMassEntry s
  have hMem (u : sobolevGraphClosure n) : MemLp (fun x => Real.sqrt (W x) • M u x) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      ((Real.continuous_sqrt.measurable.comp hW).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable (M u)))).2
    exact (closedWeightedMass_integrable_of_coreBound W hW hW₀ s hC hCore u).1.congr
      (Eventually.of_forall fun x => (weighted_sqrt_mul_sq _ (hW₀ x) _).symm)
  let F (u : sobolevGraphClosure n) := (hMem u).toLp _
  have hAE (u : sobolevGraphClosure n) : (F u : Positions n → ℂ) =ᵐ[volume]
      fun x => Real.sqrt (W x) • M u x := (hMem u).coeFn_toLp
  have hIntegral (u : sobolevGraphClosure n) : ‖F u‖ ^ 2 = ∫ x, W x * ‖u.val (s, none) x‖ ^ 2 := by
    rw [spinorL2_norm_sq_eq_integral]
    refine integral_congr_ae ((hAE u).mono fun x hx => ?_)
    change ‖F u x‖ ^ 2 = W x * ‖M u x‖ ^ 2
    rw [hx]
    exact weighted_sqrt_mul_sq _ (hW₀ x) _
  let L : sobolevGraphClosure n →ₗ[ℂ] SpinorL2 n :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hAE (u + v), hAE u, hAE v, Lp.coeFn_add (M u) (M v),
          Lp.coeFn_add (F u) (F v)] with x h₁ h₂ h₃ h₄ h₅
        change F (u + v) x = (F u + F v) x
        rw [h₁, h₅, Pi.add_apply, h₂, h₃, map_add, h₄, Pi.add_apply, smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [hAE (c • u), hAE u, Lp.coeFn_smul c (M u), Lp.coeFn_smul c (F u)]
          with x h₁ h₂ h₃ h₄
        change F (c • u) x = (c • F u) x
        rw [h₁, h₄, Pi.smul_apply, h₂, map_smul, h₃, Pi.smul_apply, smul_comm] }
  let Lc := L.mkContinuous (Real.sqrt C) (fun u => by
    change ‖F u‖ ≤ Real.sqrt C * ‖u‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [hIntegral u, mul_pow, Real.sq_sqrt hC]
    exact (closedWeightedMass_integrable_of_coreBound W hW hW₀ s hC hCore u).2)
  exact (Lc.continuous.norm.pow 2).congr hIntegral

private theorem exists_coreBound_of_le_abs_electronicPotential
    (m : Molecule) (Y : Configuration m) (W : Positions n → ℝ) (hW : Measurable W)
    (hW₀ : ∀ x, 0 ≤ W x) (hWV : ∀ x, W x ≤ |fragmentElectronicPotential m Y x|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Spins n) (ψ : FermionFormCore n),
      Integrable (fun x => W x * ‖ψ.val s x‖ ^ 2) ∧
      (∫ x, W x * ‖ψ.val s x‖ ^ 2) ≤ C * ‖formCoreGraph n ψ‖ ^ 2 := by
  obtain ⟨C, hC, hCore⟩ := electronic_potential_abs_integral_form_infinitesimal m n zero_lt_one
  refine ⟨1 + C, by positivity, fun s ψ => ?_⟩
  obtain ⟨hInt, hSum⟩ := hCore Y ψ.val ψ.property.2
  have hWInt : Integrable (fun x => W x * ‖ψ.val s x‖ ^ 2) := by
    apply (hInt s).mono'
      (hW.mul (((ψ.property.2 s).1.continuous.norm.pow 2).measurable)).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hW₀ x) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hWV x) (sq_nonneg _)
  refine ⟨hWInt, ?_⟩
  calc
    _ ≤ ∫ x, |fragmentElectronicPotential m Y x| * ‖ψ.val s x‖ ^ 2 :=
      integral_mono hWInt (hInt s) fun x => mul_le_mul_of_nonneg_right (hWV x) (sq_nonneg _)
    _ ≤ ∑ t, ∫ x, |fragmentElectronicPotential m Y x| * ‖ψ.val t x‖ ^ 2 :=
      Finset.single_le_sum (f := fun t : Spins n => ∫ x, |fragmentElectronicPotential m Y x| * ‖ψ.val t x‖ ^ 2)
        (fun t _ => integral_nonneg fun x => mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (Finset.mem_univ s)
    _ ≤ 1 * kineticEnergy ψ.val + C * mass ψ.val := hSum
    _ ≤ _ := by
      rw [formCoreGraph_norm_sq]
      have hm : 0 ≤ mass ψ.val :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      nlinarith only [hm, mul_nonneg hC (kineticEnergy_nonneg ψ.val)]

/-- The absolute electronic Coulomb potential is integrable on every
spin component of a closed fermionic form-domain state. -/
theorem closedElectronicPotential_abs_integrable (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) (s : Spins n) :
    Integrable (fun x => |fragmentElectronicPotential m Y x| * ‖u.val (s, none) x‖ ^ 2) := by
  let W := fun x : Positions n => |fragmentElectronicPotential m Y x|
  have hW : Measurable W := by
    simpa only [W, Real.norm_eq_abs] using (measurable_fragmentElectronicPotential (k := n) m Y).norm
  obtain ⟨C, hC, hCore⟩ := exists_coreBound_of_le_abs_electronicPotential m Y W hW
    (fun _ => abs_nonneg _) fun _ => le_rfl
  exact (closedWeightedMass_integrable_of_coreBound W hW (fun _ => abs_nonneg _) s hC (hCore s) u).1

theorem closedElectronicPotential_integrable (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) (s : Spins n) :
    Integrable (fun x => fragmentElectronicPotential m Y x * ‖u.val (s, none) x‖ ^ 2) := by
  apply (closedElectronicPotential_abs_integrable m Y u s).mono'
    (((measurable_fragmentElectronicPotential m Y).aestronglyMeasurable).mul
      ((Lp.aestronglyMeasurable (u.val (s, none))).norm.pow 2))
  exact Eventually.of_forall fun x => by
    change ‖fragmentElectronicPotential m Y x * ‖u.val (s, none) x‖ ^ 2‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]

private theorem coreBound_of_single_electron_estimate
    (W : Positions n → ℝ) (s : Spins n) (i : Fin n) {C : ℝ} (hC : 0 ≤ C)
    (hEstimate : ∀ ψ : FermionFormCore n,
      (∫ x, W x * ‖ψ.val s x‖ ^ 2) ≤
        (∫ x, ∑ k : Fin 3, ‖fderiv ℝ (ψ.val s) x (coordinateDirection i k)‖ ^ 2) +
          C * (∫ x, ‖ψ.val s x‖ ^ 2)) (ψ : FermionFormCore n) :
    (∫ x, W x * ‖ψ.val s x‖ ^ 2) ≤ (1 + C) * ‖formCoreGraph n ψ‖ ^ 2 := by
  have hNonneg (t : Spins n) (j : Fin n) : 0 ≤ electronKineticEnergy ψ.val t j :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : electronKineticEnergy ψ.val s i ≤ kineticEnergy ψ.val :=
    (Finset.single_le_sum (fun j _ => hNonneg s j) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun j _ => hNonneg t j) (Finset.mem_univ s))
  have hMass (t : Spins n) : 0 ≤ ∫ x, ‖ψ.val t x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hM : (∫ x, ‖ψ.val s x‖ ^ 2) ≤ mass ψ.val :=
    Finset.single_le_sum (fun t _ => hMass t) (Finset.mem_univ s)
  have hm : 0 ≤ mass ψ.val := Finset.sum_nonneg fun t _ => hMass t
  change (∫ x, W x * ‖ψ.val s x‖ ^ 2) ≤ _
  rw [formCoreGraph_norm_sq]
  calc
    _ ≤ _ := hEstimate ψ
    _ ≤ kineticEnergy ψ.val + C * mass ψ.val := add_le_add hK (mul_le_mul_of_nonneg_left hM hC)
    _ ≤ _ := by nlinarith only [hm, mul_nonneg hC (kineticEnergy_nonneg ψ.val)]

/-- The reference electron--nucleus inverse distance is integrable against
every closed spin density. -/
theorem closedCoulomb_electronNucleus_integrable (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (a : Spatial) :
    Integrable (fun x => invDistance (x i) a * ‖u.val (s, none) x‖ ^ 2) := by
  let W (x : Positions n) := invDistance (x i) a
  have hW : Measurable W := ((measurable_pi_apply i).dist measurable_const).inv
  obtain ⟨C, hC, hCore⟩ := electron_nucleus_form_infinitesimal zero_lt_one
  apply (closedWeightedMass_integrable_of_coreBound W hW (fun _ => inv_nonneg.mpr dist_nonneg)
    s (show 0 ≤ 1 + C by positivity) ?_ u).1
  intro ψ
  refine ⟨integrable_weighted_electron_nucleus i a ((ψ.property.2 s).1.continuous.norm.pow 2)
    ((ψ.property.2 s).2.norm.mono fun _ => by simp), ?_⟩
  apply coreBound_of_single_electron_estimate W s i hC
  intro φ
  simpa only [W, one_mul] using hCore n i a (φ.val s) (φ.property.2 s).1 (φ.property.2 s).2

/-- The reference electron--electron inverse distance is integrable against
every closed spin density. -/
theorem closedCoulomb_electronElectron_integrable (u : sobolevGraphClosure n)
    (s : Spins n) (i j : Fin n) :
    Integrable (fun x => invDistance (x i) (x j) * ‖u.val (s, none) x‖ ^ 2) := by
  by_cases hij : i = j
  · simp [hij, invDistance]
  let W (x : Positions n) := invDistance (x i) (x j)
  have hW : Measurable W := ((measurable_pi_apply i).dist (measurable_pi_apply j)).inv
  obtain ⟨C, hC, hCore⟩ := electron_electron_form_infinitesimal zero_lt_one
  apply (closedWeightedMass_integrable_of_coreBound W hW (fun _ => inv_nonneg.mpr dist_nonneg)
    s (show 0 ≤ 1 + C by positivity) ?_ u).1
  intro ψ
  refine ⟨integrable_weighted_electron_electron i j ((ψ.property.2 s).1.continuous.norm.pow 2)
    ((ψ.property.2 s).2.norm.mono fun _ => by simp), ?_⟩
  apply coreBound_of_single_electron_estimate W s i hC
  intro φ
  simpa only [W, one_mul] using hCore n i j (φ.val s) hij (φ.property.2 s).1 (φ.property.2 s).2

private theorem continuous_closedElectronicPotential_expectation (m : Molecule) (Y : Configuration m) :
    Continuous (fun u : sobolevGraphClosure n =>
      ∑ s : Spins n, ∫ x, fragmentElectronicPotential m Y x * ‖u.val (s, none) x‖ ^ 2) := by
  let V := fragmentElectronicPotential (k := n) m Y
  let P (x : Positions n) := max (V x) 0
  let N (x : Positions n) := max (-V x) 0
  have hV := measurable_fragmentElectronicPotential (k := n) m Y
  have hP : Measurable P := hV.max measurable_const
  have hN : Measurable N := hV.neg.max measurable_const
  have hP₀ (x : Positions n) : 0 ≤ P x := le_max_right _ _
  have hN₀ (x : Positions n) : 0 ≤ N x := le_max_right _ _
  obtain ⟨CP, hCP, hCoreP⟩ := exists_coreBound_of_le_abs_electronicPotential m Y P hP hP₀
    (fun x => max_le (le_abs_self _) (abs_nonneg _))
  obtain ⟨CN, hCN, hCoreN⟩ := exists_coreBound_of_le_abs_electronicPotential m Y N hN hN₀
    (fun x => max_le (neg_le_abs _) (abs_nonneg _))
  have hSplit (x : Positions n) : P x - N x = V x := by
    by_cases hx : 0 ≤ V x
    · simp only [P, N, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · simp only [P, N, max_eq_right (le_of_not_ge hx), max_eq_left (neg_nonneg.mpr (le_of_not_ge hx)),
        zero_sub, neg_neg]
  refine continuous_finset_sum _ fun s _ => ?_
  have hCE := (continuous_closedWeightedMass_of_coreBound P hP hP₀ s hCP (hCoreP s)).sub
    (continuous_closedWeightedMass_of_coreBound N hN hN₀ s hCN (hCoreN s))
  exact hCE.congr fun u => by
    rw [← integral_sub (closedWeightedMass_integrable_of_coreBound P hP hP₀ s hCP (hCoreP s) u).1
      (closedWeightedMass_integrable_of_coreBound N hN hN₀ s hCN (hCoreN s) u).1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change P x * ‖u.val (s, none) x‖ ^ 2 - N x * ‖u.val (s, none) x‖ ^ 2 = _
    rw [← sub_mul, hSplit]

/-- The closed potential pairing agrees with its actual electronic density
integral on the diagonal of the full fermionic form domain. -/
theorem closedElectronicPotentialPair_diag_eq_integral (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) :
    (closedElectronicPotentialPair m Y n u u).re =
      ∑ s : Spins n, ∫ x, fragmentElectronicPotential m Y x * ‖u.val (s, none) x‖ ^ 2 := by
  have hClosed : Continuous (fun v : sobolevGraphClosure n => (closedElectronicPotentialPair m Y n v v).re) :=
    Complex.continuous_re.comp ((closedElectronicPotentialPair m Y n).continuous.clm_apply continuous_id)
  refine (formCoreToClosure_denseRange n).induction_on u
    (isClosed_eq hClosed (continuous_closedElectronicPotential_expectation m Y)) ?_
  intro ψ
  rw [closedElectronicPotentialPair_core, electronicPotentialPair_self m Y ψ.val ψ.property.2,
    Complex.ofReal_re, ← fragmentElectronicPotential_expectation m Y ψ.val ψ.property.2]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ((formCoreGraph_massEntry ψ s).mono fun x hx => ?_)
  change fragmentElectronicPotential m Y x * ‖ψ.val s x‖ ^ 2 =
    fragmentElectronicPotential m Y x * ‖(formCoreToClosure n ψ).val (s, none) x‖ ^ 2
  rw [show (formCoreToClosure n ψ).val (s, none) x = ψ.val s x from hx]

/-- Separate the closed kinetic and electronic density integrals and the
nuclear repulsion times mass. -/
theorem closedFragmentEnergyForm_eq_kinetic_add_electronic_and_nuclear (m : Molecule)
    (Y : Configuration m) (u : sobolevGraphClosure n) :
    closedFragmentEnergyForm m Y n u =
      (∑ s : Spins n, ∑ i : Fin n, ∑ k : Fin 3, ∫ x, ‖u.val (s, some (i, k)) x‖ ^ 2) +
      nuclearRepulsion m Y * closedMass u +
      ∑ s : Spins n, ∫ x, fragmentElectronicPotential m Y x * ‖u.val (s, none) x‖ ^ 2 := by
  simp only [closedFragmentEnergyForm, closedShiftedElectronicPair, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, innerSL_apply,
    closedElectronicPotentialPair_diag_eq_integral]
  have hInner : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hInner, closedGraph_norm_sq_eq_mass_add_derivative_integrals]
  change closedMass u + _ + (nuclearRepulsion m Y - 1) * closedMass u + _ = _
  ring

/-- The neutral closed form is the sum of the true kinetic and full
clamped-nuclei Coulomb density integrals. -/
theorem closedFragmentEnergyForm_eq_kinetic_add_potential (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure m.electrons) :
    closedFragmentEnergyForm m Y m.electrons u =
      (∑ s : Spins m.electrons, ∑ i : Fin m.electrons, ∑ k : Fin 3,
        ∫ x, ‖u.val (s, some (i, k)) x‖ ^ 2) +
      ∑ s : Spins m.electrons, ∫ x, potential m Y x * ‖u.val (s, none) x‖ ^ 2 := by
  rw [closedFragmentEnergyForm_eq_kinetic_add_electronic_and_nuclear, closedMass_eq_integral, add_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul,
    ← integral_add ((spinorL2_integrable_norm_sq (u.val (s, none))).const_mul _)
      (closedElectronicPotential_integrable m Y u s)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change nuclearRepulsion m Y * ‖u.val (s, none) x‖ ^ 2 +
    fragmentElectronicPotential m Y x * ‖u.val (s, none) x‖ ^ 2 = _
  rw [← add_mul]
  congr 1
  change repulsionSum (fun a => (m.charge a : ℝ)) Y.val +
    (repulsionSum (fun _ => 1) x - ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)) =
    potential m Y x
  unfold potential
  ring

end Isomerization
