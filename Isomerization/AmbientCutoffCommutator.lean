import Isomerization.CutoffCommutator

open MeasureTheory Set Filter
open scoped BigOperators ContDiff ComplexConjugate

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1700000

variable {n : ℕ}

/-- A closed jet has this property in each electronic coordinate. -/
def HasClosedDirectionalJet (u : SobolevJet n) : Prop :=
  ∀ (s : Spins n) (i : Fin n) (j : Fin 3),
    (u (s, none), u (s, some (i, j))) ∈
      closure (directionalDerivativeGraph n (coordinateDirection i j))

theorem cutoffSlope_contDiff {f : Positions n → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin n) (j : Fin 3) : ContDiff ℝ ∞ (cutoffSlope f i j) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem cutoffCurvature_continuous {f : Positions n → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin n) (j : Fin 3) : Continuous (cutoffCurvature f i j) :=
  (cutoffSlope_contDiff (cutoffSlope_contDiff hf i j) i j).continuous

private theorem inner_directionalGraph_skew (v : Positions n)
    {w u : SpinorL2 n × SpinorL2 n}
    (hw : w ∈ closure (directionalDerivativeGraph n v))
    (hu : u ∈ closure (directionalDerivativeGraph n v)) :
    inner ℂ w.2 u.1 = -inner ℂ w.1 u.2 := by
  let U := SpinorL2 n × SpinorL2 n
  let A : Set (U × U) := {p | inner ℂ p.1.2 p.2.1 = -inner ℂ p.1.1 p.2.2}
  have hA : IsClosed A := isClosed_eq
    (continuous_inner.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)))
    ((continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))).neg)
  have hcore : directionalDerivativeGraph n v ×ˢ directionalDerivativeGraph n v ⊆ A := by
    rintro ⟨p, q⟩ ⟨⟨g, hg, hgc, rfl⟩, ⟨h, hh, hhc, rfl⟩⟩
    exact inner_derivative_eq_neg_inner hg hgc hh hhc v
  have hmem : (w, u) ∈ closure
      (directionalDerivativeGraph n v ×ˢ directionalDerivativeGraph n v) := by
    rw [closure_prod_eq]
    exact ⟨hw, hu⟩
  exact closure_minimal hcore hA hmem

/-- The scalar closed directional derivative graph has the bounded smooth
product rule, independent of any permutation symmetry. -/
theorem scalarMultiplierL2_mem_directionalDerivativeGraph_closure
    (v : Positions n) (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {A B : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖fderiv ℝ f x v‖ ≤ B)
    {u : SpinorL2 n × SpinorL2 n} (hu : u ∈ closure (directionalDerivativeGraph n v)) :
    (scalarMultiplierL2 f hf.continuous hA u.1,
      scalarMultiplierL2 f hf.continuous hA u.2 +
        scalarMultiplierL2 (fun x => fderiv ℝ f x v)
          ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) hB u.1) ∈
      closure (directionalDerivativeGraph n v) := by
  let df (x : Positions n) := fderiv ℝ f x v
  let hdf : Continuous df := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  let M := scalarMultiplierL2 f hf.continuous hA
  let N := scalarMultiplierL2 df hdf hB
  let F : SpinorL2 n × SpinorL2 n → SpinorL2 n × SpinorL2 n :=
    fun p => (M p.1, M p.2 + N p.1)
  have hF : Continuous F := (M.continuous.comp continuous_fst).prodMk
    ((M.continuous.comp continuous_snd).add (N.continuous.comp continuous_fst))
  have hm : MapsTo F (directionalDerivativeGraph n v) (directionalDerivativeGraph n v) := by
    rintro _ ⟨g, hg, hgc, rfl⟩
    let a (x : Positions n) := f x • g x
    have ha : ContDiff ℝ ∞ a := hf.smul hg
    have hac : HasCompactSupport a := hgc.smul_left
    have hda (x : Positions n) :
        fderiv ℝ a x v = f x • fderiv ℝ g x v + df x • g x := by
      rw [((hf.differentiable (by simp) x).hasFDerivAt.fun_smul
        (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    let hg0 : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hgc
    let hg1 : MemLp (fun x => fderiv ℝ g x v) 2 volume :=
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hgc.fderiv_apply ℝ v)
    let ha0 : MemLp a 2 volume := ha.continuous.memLp_of_hasCompactSupport hac
    let ha1 : MemLp (fun x => fderiv ℝ a x v) 2 volume :=
      ((ha.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hac.fderiv_apply ℝ v)
    refine ⟨a, ha, hac, Prod.ext ?_ ?_⟩
    · change M (hg0.toLp g) = ha0.toLp a
      apply Lp.ext
      filter_upwards [scalarMultiplierL2_ae f hf.continuous hA (hg0.toLp g),
        hg0.coeFn_toLp, ha0.coeFn_toLp] with x h₁ h₂ h₃
      rw [show M (hg0.toLp g) x = _ from h₁, h₂, h₃]
    · change M (hg1.toLp _) + N (hg0.toLp g) = ha1.toLp _
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (M (hg1.toLp _)) (N (hg0.toLp g)),
        scalarMultiplierL2_ae f hf.continuous hA (hg1.toLp _),
        scalarMultiplierL2_ae df hdf hB (hg0.toLp g),
        hg1.coeFn_toLp, hg0.coeFn_toLp, ha1.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
      rw [h₁, Pi.add_apply, show M (hg1.toLp _) x = _ from h₂,
        show N (hg0.toLp g) x = _ from h₃, h₄, h₅, h₆, hda]
  exact hm.closure hF hu

section Ambient

variable (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {A D L : ℝ}
  (hA : ∀ x, ‖f x‖ ≤ A)
  (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
  (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L)

private def M (i : Fin n) (j : Fin 3) : SpinorL2 n →L[ℂ] SpinorL2 n :=
  scalarMultiplierL2 (cutoffSlope f i j) (cutoffSlope_contDiff hf i j).continuous
    (fun x => hD x i j)

private def N (i : Fin n) (j : Fin 3) : SpinorL2 n →L[ℂ] SpinorL2 n :=
  scalarMultiplierL2 (cutoffCurvature f i j) (cutoffCurvature_continuous hf i j)
    (fun x => hL x i j)

private def jetProjection (a : JetIndex n) : SobolevJet n →L[ℂ] SpinorL2 n :=
  PiLp.proj 2 (fun _ : JetIndex n => SpinorL2 n) a

private def ambientCutoffJetEntry : JetIndex n → (SobolevJet n →L[ℂ] SpinorL2 n)
  | (s, none) => (scalarMultiplierL2 f hf.continuous hA).comp (jetProjection (s, none))
  | (s, some (i, j)) =>
    (scalarMultiplierL2 f hf.continuous hA).comp (jetProjection (s, some (i, j))) +
      (M f hf hD i j).comp (jetProjection (s, none))

/-- Multiplication on ambient first-order jets with the coordinate product rule. -/
def ambientCutoffJet : SobolevJet n →L[ℂ] SobolevJet n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : JetIndex n => SpinorL2 n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (ambientCutoffJetEntry f hf hA hD))

theorem ambientCutoffJet_mass (u : SobolevJet n) (s : Spins n) :
    ambientCutoffJet f hf hA hD u (s, none) = scalarMultiplierL2 f hf.continuous hA (u (s, none)) :=
  rfl

theorem ambientCutoffJet_deriv (u : SobolevJet n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    ambientCutoffJet f hf hA hD u (s, some (i, j)) =
      scalarMultiplierL2 f hf.continuous hA (u (s, some (i, j))) +
        scalarMultiplierL2 (cutoffSlope f i j) (cutoffSlope_contDiff hf i j).continuous
          (fun x => hD x i j) (u (s, none)) :=
  rfl

theorem ambientCutoffJet_hasClosedDirectionalJet (u : SobolevJet n) (hu : HasClosedDirectionalJet u) :
    HasClosedDirectionalJet (ambientCutoffJet f hf hA hD u) := by
  intro s i j
  exact scalarMultiplierL2_mem_directionalDerivativeGraph_closure
    (coordinateDirection i j) f hf hA (fun x => hD x i j) (hu s i j)

/-- The physical values of an ambient spin jet. -/
def ambientJetValues (n : ℕ) : SobolevJet n →L[ℂ] FermionAmbientL2 n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Spins n => SpinorL2 n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s => jetProjection (s, none)))

@[simp] theorem ambientJetValues_apply (u : SobolevJet n) (s : Spins n) :
    ambientJetValues n u s = u (s, none) :=
  rfl

/-- The same cutoff on physical (L^2) values. -/
def ambientCutoffPhysical : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Spins n => SpinorL2 n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s => (scalarMultiplierL2 f hf.continuous hA).comp
      (PiLp.proj 2 (fun _ : Spins n => SpinorL2 n) s)))

@[simp] theorem ambientCutoffPhysical_apply (u : FermionAmbientL2 n) (s : Spins n) :
    ambientCutoffPhysical f hf hA u s = scalarMultiplierL2 f hf.continuous hA (u s) :=
  rfl

theorem ambientJetValues_cutoff (u : SobolevJet n) :
    ambientJetValues n (ambientCutoffJet f hf hA hD u) =
      ambientCutoffPhysical f hf hA (ambientJetValues n u) :=
  PiLp.ext (fun _ => rfl)

private def ambientCutoffResidualEntry (s : Spins n) (i : Fin n) (j : Fin 3) :
    SobolevJet n →L[ℂ] SpinorL2 n :=
  -(2 : ℂ) • (M f hf hD i j).comp (jetProjection (s, some (i, j))) -
    (N f hf hL i j).comp (jetProjection (s, none))

/-- The kinetic cutoff commutator as an ambient spin-summed (L^2) residual. -/
def ambientCutoffResidual : SobolevJet n →L[ℂ] FermionAmbientL2 n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Spins n => SpinorL2 n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun s => ∑ i : Fin n, ∑ j : Fin 3,
      ambientCutoffResidualEntry f hf hD hL s i j))

private theorem ambientCutoffResidual_apply (u : SobolevJet n) (s : Spins n) :
    ambientCutoffResidual f hf hD hL u s = ∑ i : Fin n, ∑ j : Fin 3,
      (-(2 : ℂ) • M f hf hD i j (u (s, some (i, j))) - N f hf hL i j (u (s, none))) := by
  change (∑ i : Fin n, ∑ j : Fin 3, ambientCutoffResidualEntry f hf hD hL s i j) u = _
  simp only [ContinuousLinearMap.sum_apply, ambientCutoffResidualEntry, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    jetProjection, PiLp.proj_apply, neg_smul]

private theorem inner_scalarMultiplier {g : Positions n → ℝ} (hg : Continuous g)
    {K : ℝ} (hK : ∀ x, ‖g x‖ ≤ K) (w u : SpinorL2 n) :
    inner ℂ w (scalarMultiplierL2 g hg hK u) =
      inner ℂ (scalarMultiplierL2 g hg hK w) u := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [scalarMultiplierL2_ae g hg hK u, scalarMultiplierL2_ae g hg hK w]
    with x hu hw
  rw [hu, hw, RCLike.inner_apply', RCLike.inner_apply', Complex.real_smul,
    Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem ambientCutoffPhysical_inner (w u : FermionAmbientL2 n) :
    inner ℂ w (ambientCutoffPhysical f hf hA u) =
      inner ℂ (ambientCutoffPhysical f hf hA w) u := by
  simp only [PiLp.inner_apply, ambientCutoffPhysical_apply]
  exact Finset.sum_congr rfl fun s _ => inner_scalarMultiplier hf.continuous hA _ _

theorem norm_ambientCutoffPhysical_le (hA₀ : 0 ≤ A) (u : FermionAmbientL2 n) :
    ‖ambientCutoffPhysical f hf hA u‖ ≤ A * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA₀ (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [← mul_pow, ambientCutoffPhysical_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA₀ (norm_nonneg _))).mpr
    (scalarMultiplierL2_norm_le f hf.continuous hA (u s))

theorem ambientJetValues_cutoff_inner (w u : SobolevJet n) :
    inner ℂ (ambientJetValues n w) (ambientJetValues n (ambientCutoffJet f hf hA hD u)) =
      inner ℂ (ambientJetValues n (ambientCutoffJet f hf hA hD w)) (ambientJetValues n u) := by
  simp only [PiLp.inner_apply, ambientJetValues_apply, ambientCutoffJet_mass]
  exact Finset.sum_congr rfl fun s _ => inner_scalarMultiplier hf.continuous hA _ _

private theorem ambientCutoff_slope_skew (w u : SobolevJet n)
    (hw : HasClosedDirectionalJet w) (hu : HasClosedDirectionalJet u)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    inner ℂ (w (s, some (i, j))) (M f hf hD i j (u (s, none))) =
      -inner ℂ (w (s, none))
        (M f hf hD i j (u (s, some (i, j))) + N f hf hL i j (u (s, none))) :=
  inner_directionalGraph_skew (coordinateDirection i j) (hw s i j)
    (scalarMultiplierL2_mem_directionalDerivativeGraph_closure (coordinateDirection i j)
      (cutoffSlope f i j) (cutoffSlope_contDiff hf i j) (fun x => hD x i j)
      (fun x => hL x i j) (hu s i j))

private theorem ambientCutoff_commutator_directional (w u : SobolevJet n)
    (hw : HasClosedDirectionalJet w) (hu : HasClosedDirectionalJet u)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    let b := (s, some (i, j))
    let F := ambientCutoffJet f hf hA hD
    inner ℂ (w b) (F u b) - inner ℂ (F w b) (u b) =
      inner ℂ (w (s, none)) (ambientCutoffResidualEntry f hf hD hL s i j u) := by
  have hderiv (z : SobolevJet n) :
      ambientCutoffJet f hf hA hD z (s, some (i, j)) =
        scalarMultiplierL2 f hf.continuous hA (z (s, some (i, j))) +
          M f hf hD i j (z (s, none)) := rfl
  simp only [hderiv, ambientCutoffResidualEntry, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    jetProjection, PiLp.proj_apply, neg_smul, inner_add_left, inner_add_right, inner_sub_right,
    inner_neg_right, inner_smul_right]
  rw [inner_scalarMultiplier hf.continuous hA]
  rw [ambientCutoff_slope_skew f hf hD hL w u hw hu s i j, inner_add_right]
  have hmove :
      inner ℂ (w (s, none)) (M f hf hD i j (u (s, some (i, j)))) =
        inner ℂ (M f hf hD i j (w (s, none))) (u (s, some (i, j))) :=
    inner_scalarMultiplier (cutoffSlope_contDiff hf i j).continuous (fun x => hD x i j) _ _
  rw [← hmove]
  ring

/-- The ambient kinetic commutator requires only closed weak derivatives.
It therefore applies to block-antisymmetric graphs as well as the full fermionic graph. -/
theorem ambientCutoffJet_inner_commutator (w u : SobolevJet n)
    (hw : HasClosedDirectionalJet w) (hu : HasClosedDirectionalJet u) :
    inner ℂ w (ambientCutoffJet f hf hA hD u) - inner ℂ (ambientCutoffJet f hf hA hD w) u =
      inner ℂ (ambientJetValues n w) (ambientCutoffResidual f hf hD hL u) := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_option, ambientJetValues_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [ambientCutoffJet_mass, ambientCutoffJet_mass, inner_scalarMultiplier hf.continuous hA,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ambientCutoffResidual_apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    ambientCutoff_commutator_directional f hf hA hD hL w u hw hu s i j

private theorem ambientResidualEntry_norm_le (hD₀ : 0 ≤ D) (hL₀ : 0 ≤ L)
    (u : SobolevJet n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    ‖-(2 : ℂ) • M f hf hD i j (u (s, some (i, j))) - N f hf hL i j (u (s, none))‖ ≤
      (2 * D + L) * ‖u‖ := by
  have ha := (scalarMultiplierL2_norm_le (cutoffSlope f i j)
    (cutoffSlope_contDiff hf i j).continuous (fun x => hD x i j) (u (s, some (i, j)))).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (s, some (i, j))) hD₀)
  have hb := (scalarMultiplierL2_norm_le (cutoffCurvature f i j)
    (cutoffCurvature_continuous hf i j) (fun x => hL x i j) (u (s, none))).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (s, none)) hL₀)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_neg]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hTwo, add_mul, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left ha zero_le_two) hb

/-- Uniform ambient (L^2) residual controlled by the first and second derivative bounds. -/
theorem norm_ambientCutoffResidual_le (hD₀ : 0 ≤ D) (hL₀ : 0 ≤ L) (u : SobolevJet n) :
    ‖ambientCutoffResidual f hf hD hL u‖ ≤
      Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L) * ‖u‖) := by
  let b : ℝ := (n : ℝ) * 3 * (2 * D + L) * ‖u‖
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hcomp (s : Spins n) : ‖ambientCutoffResidual f hf hD hL u s‖ ≤ b := by
    rw [ambientCutoffResidual_apply]
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin 3, (2 * D + L) * ‖u‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
            ambientResidualEntry_norm_le f hf hD hL hD₀ hL₀ u s i j))
      _ = b := by simp [b, mul_assoc]
  change ‖ambientCutoffResidual f hf hD hL u‖ ≤ Real.sqrt _ * b
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card (Spins n) : ℝ))]
  calc
    _ ≤ ∑ s : Spins n, b ^ 2 := Finset.sum_le_sum fun s _ =>
      (sq_le_sq₀ (norm_nonneg _) hb).mpr (hcomp s)
    _ = _ := by simp

theorem norm_ambientCutoffResidual_le_div (u : SobolevJet n)
    {R K C : ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hD' : D = K / R) (hL' : L = C / R ^ 2) :
    ‖ambientCutoffResidual f hf hD hL u‖ ≤
      (Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * K + C))) / R * ‖u‖ := by
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hD₀ : 0 ≤ D := hD' ▸ div_nonneg hK hR₀.le
  have hL₀ : 0 ≤ L := hL' ▸ div_nonneg hC (sq_nonneg R)
  have hcurv : C / R ^ 2 ≤ C / R := by
    apply div_le_div_of_nonneg_left hC hR₀
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR) hR₀.le]
  refine (norm_ambientCutoffResidual_le f hf hD hL hD₀ hL₀ u).trans ?_
  rw [hD', hL']
  calc
    _ ≤ Real.sqrt (Fintype.card (Spins n)) *
        ((n : ℝ) * 3 * (2 * (K / R) + C / R) * ‖u‖) := by gcongr
    _ = _ := by ring

end Ambient

end Isomerization
