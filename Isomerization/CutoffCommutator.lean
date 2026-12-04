import Isomerization.ClosedScalarMultiplier
import Isomerization.WeightedCoreEnergy

open MeasureTheory Filter
open scoped BigOperators ContDiff ComplexConjugate

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1500000

variable {n : ℕ}

def cutoffSlope (f : Positions n → ℝ) (i : Fin n) (j : Fin 3)
    (x : Positions n) : ℝ :=
  fderiv ℝ f x (coordinateDirection i j)

def cutoffCurvature (f : Positions n → ℝ) (i : Fin n) (j : Fin 3)
    (x : Positions n) : ℝ :=
  fderiv ℝ (cutoffSlope f i j) x (coordinateDirection i j)

private theorem contDiff_cutoffSlope {f : Positions n → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin n) (j : Fin 3) : ContDiff ℝ ∞ (cutoffSlope f i j) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem continuous_cutoffCurvature {f : Positions n → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin n) (j : Fin 3) : Continuous (cutoffCurvature f i j) :=
  (contDiff_cutoffSlope (contDiff_cutoffSlope hf i j) i j).continuous

section Residual

variable (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {D L : ℝ}
  (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
  (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L)

private def slopeMultiplier (i : Fin n) (j : Fin 3) : SpinorL2 n →L[ℂ] SpinorL2 n :=
  scalarMultiplierL2 (cutoffSlope f i j) (contDiff_cutoffSlope hf i j).continuous
    (fun x => hD x i j)

private def curvatureMultiplier (i : Fin n) (j : Fin 3) : SpinorL2 n →L[ℂ] SpinorL2 n :=
  scalarMultiplierL2 (cutoffCurvature f i j) (continuous_cutoffCurvature hf i j)
    (fun x => hL x i j)

private def jetEntry (a : JetIndex n) : sobolevGraphClosure n →L[ℂ] SpinorL2 n :=
  (PiLp.proj 2 (fun _ : JetIndex n => SpinorL2 n) a).comp (sobolevGraphClosure n).subtypeL

private def cutoffCommutatorEntry (s : Spins n) (i : Fin n) (j : Fin 3) :
    sobolevGraphClosure n →L[ℂ] SpinorL2 n :=
  - (2 : ℂ) • (slopeMultiplier f hf hD i j).comp (jetEntry (s, some (i, j))) -
    (curvatureMultiplier f hf hL i j).comp (jetEntry (s, none))

/-- The (L^2) residual of commuting the kinetic energy (-\Delta) with a real cutoff. -/
def cutoffCommutatorL2 : sobolevGraphClosure n →L[ℂ] FermionAmbientL2 n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Spins n => SpinorL2 n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s => ∑ i : Fin n, ∑ j : Fin 3,
      cutoffCommutatorEntry f hf hD hL s i j))

theorem cutoffCommutatorL2_apply (u : sobolevGraphClosure n) (s : Spins n) :
    cutoffCommutatorL2 f hf hD hL u s = ∑ i : Fin n, ∑ j : Fin 3,
      (-(2 : ℂ) • slopeMultiplier f hf hD i j (u.val (s, some (i, j))) -
        curvatureMultiplier f hf hL i j (u.val (s, none))) := by
  change (∑ i : Fin n, ∑ j : Fin 3, cutoffCommutatorEntry f hf hD hL s i j) u = _
  simp only [ContinuousLinearMap.sum_apply, cutoffCommutatorEntry, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, jetEntry, PiLp.proj_apply,
    Submodule.subtypeL_apply, neg_smul]

private theorem cutoffCommutator_entry_norm_le (hD₀ : 0 ≤ D) (hL₀ : 0 ≤ L)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    ‖-(2 : ℂ) • slopeMultiplier f hf hD i j (u.val (s, some (i, j))) -
        curvatureMultiplier f hf hL i j (u.val (s, none))‖ ≤ (2 * D + L) * ‖u‖ := by
  have ha := (scalarMultiplierL2_norm_le (cutoffSlope f i j)
    (contDiff_cutoffSlope hf i j).continuous (fun x => hD x i j) (u.val (s, some (i, j)))).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val (s, some (i, j))) hD₀)
  have hb := (scalarMultiplierL2_norm_le (cutoffCurvature f i j)
    (continuous_cutoffCurvature hf i j) (fun x => hL x i j) (u.val (s, none))).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val (s, none)) hL₀)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_neg]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hTwo, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ha zero_le_two) hb

/-- A dimension-dependent graph-to-(L^2) bound with the explicit derivative scales. -/
theorem norm_cutoffCommutatorL2_le (hD₀ : 0 ≤ D) (hL₀ : 0 ≤ L)
    (u : sobolevGraphClosure n) :
    ‖cutoffCommutatorL2 f hf hD hL u‖ ≤
      Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L) * ‖u‖) := by
  let b : ℝ := (n : ℝ) * 3 * (2 * D + L) * ‖u‖
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hcomp (s : Spins n) : ‖cutoffCommutatorL2 f hf hD hL u s‖ ≤ b := by
    rw [cutoffCommutatorL2_apply]
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin 3, (2 * D + L) * ‖u‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
            cutoffCommutator_entry_norm_le f hf hD hL hD₀ hL₀ u s i j))
      _ = b := by simp [b, mul_assoc]
  change ‖cutoffCommutatorL2 f hf hD hL u‖ ≤ Real.sqrt _ * b
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card (Spins n) : ℝ))]
  calc
    _ ≤ ∑ s : Spins n, b ^ 2 := Finset.sum_le_sum fun s _ =>
      (sq_le_sq₀ (norm_nonneg _) hb).mpr (hcomp s)
    _ = _ := by simp

theorem norm_cutoffCommutatorL2_le_div (u : sobolevGraphClosure n)
    {R A C : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hD' : D = A / R) (hL' : L = C / R ^ 2) :
    ‖cutoffCommutatorL2 f hf hD hL u‖ ≤
      (Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * A + C))) / R * ‖u‖ := by
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hD₀ : 0 ≤ D := hD' ▸ div_nonneg hA hR₀.le
  have hL₀ : 0 ≤ L := hL' ▸ div_nonneg hC (sq_nonneg R)
  have hcurv : C / R ^ 2 ≤ C / R := by
    apply div_le_div_of_nonneg_left hC hR₀
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR) hR₀.le]
  refine (norm_cutoffCommutatorL2_le f hf hD hL hD₀ hL₀ u).trans ?_
  rw [hD', hL']
  calc
    _ ≤ Real.sqrt (Fintype.card (Spins n)) *
        ((n : ℝ) * 3 * (2 * (A / R) + C / R) * ‖u‖) := by gcongr
    _ = _ := by ring

end Residual

section Identity

variable (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D L : ℝ}
  (hB : ∀ x, ‖f x‖ ≤ B)
  (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
  (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L)
  (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)

private theorem inner_scalarMultiplierL2 {g : Positions n → ℝ} (hg : Continuous g)
    {K : ℝ} (hK : ∀ x, ‖g x‖ ≤ K) (v u : SpinorL2 n) :
    inner ℂ v (scalarMultiplierL2 g hg hK u) =
      inner ℂ (scalarMultiplierL2 g hg hK v) u := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarMultiplierL2_ae g hg hK u, scalarMultiplierL2_ae g hg hK v]
    with x hu hv
  rw [hu, hv, RCLike.inner_apply', RCLike.inner_apply', Complex.real_smul,
    Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem cutoff_massEntry (u : sobolevGraphClosure n) (s : Spins n) :
    (scalarMultiplier f hf hB hD hperm u).val (s, none) =
      scalarMultiplierL2 f hf.continuous hB (u.val (s, none)) := by
  apply Lp.ext
  exact (scalarMultiplier_mass_ae f hf hB hD hperm u s).trans
    (scalarMultiplierL2_ae f hf.continuous hB (u.val (s, none))).symm

private theorem cutoff_derivEntry (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    (scalarMultiplier f hf hB hD hperm u).val (s, some (i, j)) =
      scalarMultiplierL2 f hf.continuous hB (u.val (s, some (i, j))) +
        slopeMultiplier f hf hD i j (u.val (s, none)) := by
  let a := scalarMultiplierL2 f hf.continuous hB (u.val (s, some (i, j)))
  let b := slopeMultiplier f hf hD i j (u.val (s, none))
  apply Lp.ext
  change _ =ᵐ[volume] (a + b : SpinorL2 n)
  filter_upwards [scalarMultiplier_derivative_ae f hf hB hD hperm u s i j,
    scalarMultiplierL2_ae f hf.continuous hB (u.val (s, some (i, j))),
    scalarMultiplierL2_ae (cutoffSlope f i j) (contDiff_cutoffSlope hf i j).continuous
      (fun x => hD x i j) (u.val (s, none)), Lp.coeFn_add a b] with x hu ha hb hab
  rw [hu, hab, Pi.add_apply, show a x = _ from ha, show b x = _ from hb]
  rfl

private theorem cutoff_slope_integrationByParts_core (w u : FermionFormCore n)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    inner ℂ (formCoreGraph n w (s, some (i, j)))
      (slopeMultiplier f hf hD i j (formCoreGraph n u (s, none))) =
      -inner ℂ (formCoreGraph n w (s, none))
        (slopeMultiplier f hf hD i j (formCoreGraph n u (s, some (i, j))) +
         curvatureMultiplier f hf hL i j (formCoreGraph n u (s, none))) := by
  let v := coordinateDirection i j
  let g (x : Positions n) := cutoffSlope f i j x • u.val s x
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_cutoffSlope hf i j).smul (u.property.2 s).1
  have hgc : HasCompactSupport g := (u.property.2 s).2.smul_left
  have hdg (x : Positions n) :
      fderiv ℝ g x v = cutoffSlope f i j x • fderiv ℝ (u.val s) x v +
        cutoffCurvature f i j x • u.val s x := by
    rw [(((contDiff_cutoffSlope hf i j).differentiable (by simp) x).hasFDerivAt.fun_smul
      (((u.property.2 s).1.differentiable (by simp) x).hasFDerivAt)).fderiv]
    rfl
  let hdw : MemLp (fun x => fderiv ℝ (w.val s) x v) 2 volume :=
    (((w.property.2 s).1.continuous_fderiv (by simp)).clm_apply
    (g := fun _ : Positions n => v) continuous_const).memLp_of_hasCompactSupport
    ((w.property.2 s).2.fderiv_apply ℝ v)
  let hw : MemLp (w.val s) 2 volume :=
    (w.property.2 s).1.continuous.memLp_of_hasCompactSupport (w.property.2 s).2
  let hgl : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
  let hdgl : MemLp (fun x => fderiv ℝ g x v) 2 volume :=
    ((hg.continuous_fderiv (by simp)).clm_apply
    (g := fun _ : Positions n => v) continuous_const).memLp_of_hasCompactSupport
    (hgc.fderiv_apply ℝ v)
  have hw1 : formCoreGraph n w (s, some (i, j)) = hdw.toLp _ :=
    Lp.ext ((formCoreGraph_derivativeEntry w s i j).trans hdw.coeFn_toLp.symm)
  have hw0 : formCoreGraph n w (s, none) = hw.toLp _ :=
    Lp.ext ((formCoreGraph_massEntry w s).trans hw.coeFn_toLp.symm)
  let C01 := slopeMultiplier f hf hD i j (formCoreGraph n u (s, none))
  let C11 := slopeMultiplier f hf hD i j (formCoreGraph n u (s, some (i, j)))
  let C02 := curvatureMultiplier f hf hL i j (formCoreGraph n u (s, none))
  have hC01 : C01 = hgl.toLp g := by
    apply Lp.ext
    filter_upwards [scalarMultiplierL2_ae (cutoffSlope f i j) (contDiff_cutoffSlope hf i j).continuous
      (fun x => hD x i j) (formCoreGraph n u (s, none)),
      formCoreGraph_massEntry u s, hgl.coeFn_toLp] with x hx hu hgx
    rw [show C01 x = _ from hx, hu, hgx]
  have hC : C11 + C02 = hdgl.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add C11 C02,
      scalarMultiplierL2_ae (cutoffSlope f i j) (contDiff_cutoffSlope hf i j).continuous
        (fun x => hD x i j) (formCoreGraph n u (s, some (i, j))),
      scalarMultiplierL2_ae (cutoffCurvature f i j) (continuous_cutoffCurvature hf i j)
        (fun x => hL x i j) (formCoreGraph n u (s, none)),
      formCoreGraph_derivativeEntry u s i j, formCoreGraph_massEntry u s, hdgl.coeFn_toLp]
      with x hsum h₁ h₂ hu1 hu0 hx
    rw [hsum, Pi.add_apply, show C11 x = _ from h₁, show C02 x = _ from h₂, hu1, hu0, hx, hdg]
  change inner ℂ _ C01 = -inner ℂ _ (C11 + C02)
  rw [hw1, hw0, hC01, hC]
  exact inner_derivative_eq_neg_inner (w.property.2 s).1 (w.property.2 s).2 hg hgc v

private theorem cutoff_slope_integrationByParts (w u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    inner ℂ (w.val (s, some (i, j))) (slopeMultiplier f hf hD i j (u.val (s, none))) =
      -inner ℂ (w.val (s, none))
        (slopeMultiplier f hf hD i j (u.val (s, some (i, j))) +
         curvatureMultiplier f hf hL i j (u.val (s, none))) := by
  let P := fun a : sobolevGraphClosure n × sobolevGraphClosure n =>
    inner ℂ (jetEntry (s, some (i, j)) a.1) (slopeMultiplier f hf hD i j (jetEntry (s, none) a.2)) =
      -inner ℂ (jetEntry (s, none) a.1)
        (slopeMultiplier f hf hD i j (jetEntry (s, some (i, j)) a.2) +
          curvatureMultiplier f hf hL i j (jetEntry (s, none) a.2))
  change P (w, u)
  refine ((formCoreToClosure_denseRange n).prodMap (formCoreToClosure_denseRange n)).induction_on
    (p := P) (w, u) ?_ ?_
  · unfold P
    apply isClosed_eq
    · exact continuous_inner.comp
        (((jetEntry (s, some (i, j))).continuous.comp continuous_fst).prodMk
          ((slopeMultiplier f hf hD i j).continuous.comp
            ((jetEntry (s, none)).continuous.comp continuous_snd)))
    · exact (continuous_inner.comp
        (((jetEntry (s, none)).continuous.comp continuous_fst).prodMk
          (((slopeMultiplier f hf hD i j).continuous.comp
            ((jetEntry (s, some (i, j))).continuous.comp continuous_snd)).add
            ((curvatureMultiplier f hf hL i j).continuous.comp
              ((jetEntry (s, none)).continuous.comp continuous_snd))))).neg
  · rintro ⟨φ, ψ⟩
    exact cutoff_slope_integrationByParts_core f hf hD hL φ ψ s i j

private theorem cutoff_commutator_directional (w u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    let F := scalarMultiplier f hf hB hD hperm
    let a := (s, some (i, j))
    inner ℂ (w.val a) ((F u).val a) - inner ℂ ((F w).val a) (u.val a) =
      inner ℂ (w.val (s, none)) (cutoffCommutatorEntry f hf hD hL s i j u) := by
  simp only [cutoff_derivEntry, cutoffCommutatorEntry, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, jetEntry, PiLp.proj_apply,
    Submodule.subtypeL_apply, neg_smul, inner_add_left, inner_add_right, inner_sub_right,
    inner_neg_right, inner_smul_right]
  rw [inner_scalarMultiplierL2 hf.continuous hB]
  rw [cutoff_slope_integrationByParts f hf hD hL w u s i j, inner_add_right]
  have hmove :
      inner ℂ (w.val (s, none)) (slopeMultiplier f hf hD i j (u.val (s, some (i, j)))) =
        inner ℂ (slopeMultiplier f hf hD i j (w.val (s, none))) (u.val (s, some (i, j))) :=
    inner_scalarMultiplierL2 (contDiff_cutoffSlope hf i j).continuous
      (fun x => hD x i j) _ _
  rw [← hmove]
  ring

/-- The kinetic weak commutator on the completed graph. The extra mass in
the graph inner product cancels because the cutoff is real. -/
theorem graphInner_cutoff_commutator (w u : sobolevGraphClosure n) :
    let F := scalarMultiplier f hf hB hD hperm
    inner ℂ w (F u) - inner ℂ (F w) u =
      inner ℂ (formEmbedding n w).val (cutoffCommutatorL2 f hf hD hL u) := by
  let F := scalarMultiplier f hf hB hD hperm
  change inner ℂ w.val (F u).val - inner ℂ (F w).val u.val =
    inner ℂ (formEmbedding n w).val (cutoffCommutatorL2 f hf hD hL u)
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_option]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  change (inner ℂ (w.val (s, none)) ((F u).val (s, none)) + _) -
    (inner ℂ ((F w).val (s, none)) (u.val (s, none)) + _) =
    inner ℂ (w.val (s, none)) (cutoffCommutatorL2 f hf hD hL u s)
  rw [cutoff_massEntry, cutoff_massEntry, inner_scalarMultiplierL2 hf.continuous hB]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, cutoffCommutatorL2_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact cutoff_commutator_directional f hf hB hD hL hperm w u s i j

private theorem closedMassPair_cutoff (w u : sobolevGraphClosure n) :
    let F := scalarMultiplier f hf hB hD hperm
    closedMassPair n w (F u) = closedMassPair n (F w) u := by
  simp only [closedMassPair_apply, cutoff_massEntry]
  exact Finset.sum_congr rfl fun s _ => inner_scalarMultiplierL2 hf.continuous hB _ _

private theorem closedElectronicPotentialPair_cutoff (m : Molecule) (Y : Configuration m)
    (w u : sobolevGraphClosure n) :
    let F := scalarMultiplier f hf hB hD hperm
    closedElectronicPotentialPair m Y n w (F u) = closedElectronicPotentialPair m Y n (F w) u := by
  let F := scalarMultiplier f hf hB hD hperm
  let V := closedElectronicPotentialPair m Y n
  let P := fun a : sobolevGraphClosure n × sobolevGraphClosure n =>
    V a.1 (F a.2) = V (F a.1) a.2
  change P (w, u)
  refine ((formCoreToClosure_denseRange n).prodMap (formCoreToClosure_denseRange n)).induction_on
    (p := P) (w, u) ?_ ?_
  · exact isClosed_eq ((V.continuous.comp continuous_fst).clm_apply
      (F.continuous.comp continuous_snd))
      ((V.continuous.comp (F.continuous.comp continuous_fst)).clm_apply continuous_snd)
  · rintro ⟨φ, ψ⟩
    change V (formCoreToClosure n φ) (F (formCoreToClosure n ψ)) =
      V (F (formCoreToClosure n φ)) (formCoreToClosure n ψ)
    simp only [F, V, scalarMultiplier_core, closedElectronicPotentialPair_core,
      electronicPotentialPair, electronicPotentialPairDensity, scalarMultiplierCore_apply,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    congr 1
    funext s
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring

/-- The complete Coulomb form has the same cutoff commutator as its kinetic term. -/
theorem closedShiftedElectronicPair_cutoff_commutator (m : Molecule) (Y : Configuration m)
    (C : ℝ) (w u : sobolevGraphClosure n) :
    let F := scalarMultiplier f hf hB hD hperm
    let Q := closedShiftedElectronicPair m Y n C
    Q w (F u) - Q (F w) u =
      inner ℂ (formEmbedding n w).val (cutoffCommutatorL2 f hf hD hL u) := by
  simp only [closedShiftedElectronicPair, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply]
  rw [closedMassPair_cutoff, closedElectronicPotentialPair_cutoff]
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact graphInner_cutoff_commutator f hf hB hD hL hperm w u

/-- Real multiplication on the ambient physical spin (L^2) space. -/
def ambientCutoff (t : FermionAmbientL2 n) : FermionAmbientL2 n :=
  WithLp.toLp 2 (fun s => scalarMultiplierL2 f hf.continuous hB (t s))

/-- If a full-space weak equation has (L^2) forcing, the equation after
localization has that forcing multiplied by the cutoff plus the commutator. -/
theorem closedShiftedElectronicPair_cutoff_weak (m : Molecule) (Y : Configuration m) (C : ℝ)
    (u : sobolevGraphClosure n) (t : FermionAmbientL2 n)
    (hweak : ∀ w : sobolevGraphClosure n,
      closedShiftedElectronicPair m Y n C w u = inner ℂ (formEmbedding n w).val t)
    (w : sobolevGraphClosure n) :
    closedShiftedElectronicPair m Y n C w (scalarMultiplier f hf hB hD hperm u) =
      inner ℂ (formEmbedding n w).val
        (ambientCutoff f hf hB t + cutoffCommutatorL2 f hf hD hL u) := by
  have h := closedShiftedElectronicPair_cutoff_commutator f hf hB hD hL hperm m Y C w u
  dsimp only at h
  rw [hweak] at h
  have hmove : inner ℂ (formEmbedding n w).val (ambientCutoff f hf hB t) =
      inner ℂ (formEmbedding n (scalarMultiplier f hf hB hD hperm w)).val t := by
    simp only [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    change inner ℂ (w.val (s, none)) (scalarMultiplierL2 f hf.continuous hB (t s)) =
      inner ℂ ((scalarMultiplier f hf hB hD hperm w).val (s, none)) (t s)
    rw [cutoff_massEntry, inner_scalarMultiplierL2 hf.continuous hB]
  rw [inner_add_right, hmove, ← h]
  abel

end Identity

end Isomerization
