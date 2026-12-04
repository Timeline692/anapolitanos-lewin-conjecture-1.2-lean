import Isomerization.PhysicalLabelledOverlapSlopeBounds

open Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

private theorem uniformL2Bound_coreMass {I : Type*} {n : ℕ}
    (ψ : I → FermionFormCore n) {B : ℝ} (hB : ∀ k, ‖formCoreToClosure n (ψ k)‖ ≤ B)
    (t : Spins n) : UniformL2Bound volume (fun k => (ψ k).val t) :=
  UniformL2Bound.of_lp (fun k => formCoreGraph n (ψ k) (t, none))
    (fun k => (PiLp.norm_apply_le _ _).trans (hB k)) (fun k => formCoreGraph_massEntry (ψ k) t)

private theorem uniformL2Bound_coreDerivative {I : Type*} {n : ℕ}
    (ψ : I → FermionFormCore n) {B : ℝ} (hB : ∀ k, ‖formCoreToClosure n (ψ k)‖ ≤ B)
    (t : Spins n) (i : Fin n) (j : Fin 3) :
    UniformL2Bound volume (fun k x => fderiv ℝ ((ψ k).val t) x (coordinateDirection i j)) :=
  UniformL2Bound.of_lp (fun k => formCoreGraph n (ψ k) (t, some (i, j)))
    (fun k => (PiLp.norm_apply_le _ _).trans (hB k))
    (fun k => formCoreGraph_derivativeEntry (ψ k) t i j)

private theorem uniformL2Bound_overlapAverageDerivativeProduct {I : Type*} {n : ℕ}
    (T : I → Finset (Positions n)) (N : ℕ) (hT : ∀ k, (T k).card ≤ N)
    (σ : I → Positions n → ℝ) (hσ : ∀ k s, |σ k s| ≤ 1) (ψ : I → FermionFormCore n)
    (δ : I → ℝ) (hδ : ∀ k, 0 < δ k) (d : I → Positions n → ℝ)
    (hd : ∀ k, ContDiff ℝ ∞ (d k)) (hd₀ : ∀ k x, 0 ≤ d k x)
    (hdb : ∀ k s, s ∈ T k → ∀ x, d k (x - s) ≤ regularizedSpinAmplitude (δ k) (ψ k).val x)
    (hbL2 : ∀ (i : Fin n) (j : Fin 3), UniformL2Bound volume (fun k x => fderiv ℝ
      (regularizedSpinAmplitude (δ k) (ψ k).val) x (coordinateDirection i j)))
    (hdL2 : ∀ (i : Fin n) (j : Fin 3), UniformL2Bound volume
      (fun k x => fderiv ℝ (d k) x (coordinateDirection i j)))
    (ε : I → ℝ) (hε : ∀ k, 0 < ε k) (t : Spins n) (i : Fin n) (j : Fin 3) :
    let g (k : I) := permutationAverageMultiplier
      (labelledRegularizedOverlapMultiplier (T k) (σ k) (regularizedSpinAmplitude (δ k) (ψ k).val) (d k) (ε k))
    UniformL2Bound volume (fun k x => fderiv ℝ (g k) x (coordinateDirection i j) • (ψ k).val t x) := by
  intro g
  let b (k : I) := regularizedSpinAmplitude (δ k) (ψ k).val
  let f (k : I) := labelledRegularizedOverlapMultiplier (T k) (σ k) (b k) (d k) (ε k)
  have hψ (k : I) (s : Spins n) : ContDiff ℝ ∞ ((ψ k).val s) := ((ψ k).property.2 s).1
  have hb (k : I) : ContDiff ℝ ∞ (b k) := contDiff_regularizedSpinAmplitude (hδ k).ne' (hψ k)
  have hf (k : I) : ContDiff ℝ ∞ (f k) :=
    contDiff_labelledRegularizedOverlapMultiplier (T k) (σ k) (hb k) (hd k) (hε k)
  have hg (k : I) : ContDiff ℝ ∞ (g k) := contDiff_permutationAverageMultiplier (hf k)
  let U (r : Fin n) (k : I) (x : Positions n) :=
    ∑ s ∈ T k, |σ k s| * (2 * ‖fderiv ℝ (d k) (x - s) (coordinateDirection r j)‖ +
      2 * ‖fderiv ℝ (b k) x (coordinateDirection r j)‖)
  have hU (r : Fin n) : UniformL2Bound volume (U r) := by
    let w (z : I × Positions n) (x : Positions n) :=
      2 * ‖fderiv ℝ (d z.1) (x - z.2) (coordinateDirection r j)‖ +
        2 * ‖fderiv ℝ (b z.1) x (coordinateDirection r j)‖
    have hTrans : UniformL2Bound volume (fun z : I × Positions n => fun x =>
        ‖fderiv ℝ (d z.1) (x - z.2) (coordinateDirection r j)‖) := by
      simpa only [sub_eq_add_neg] using (hdL2 r j).norm.comp Prod.fst |>.comp_measurePreserving_family
        (r := fun z x => x + -z.2) (fun z => measurePreserving_add_right volume (-z.2))
    have hw : UniformL2Bound volume w := (hTrans.const_mul 2).add ((hbL2 r j).norm.comp Prod.fst |>.const_mul 2)
    have hWeighted : UniformL2Bound volume (fun z : I × Positions n => fun x => |σ z.1 z.2| * w z x) := by
      refine hw.mono_real (fun z => (hw.aestronglyMeasurable z).const_mul _) fun z =>
        Eventually.of_forall fun x => ?_
      have h₀ : 0 ≤ w z x := by dsimp only [w]; positivity
      rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg h₀]
      exact mul_le_of_le_one_left h₀ (hσ z.1 z.2)
    exact hWeighted.sum_varying T N hT
  let P : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hN₀ : 0 ≤ P := Nat.cast_nonneg _
  have hNL2 : UniformL2Bound volume (fun k x =>
      P⁻¹ * ∑ q : Equiv.Perm (Fin n), U (q.symm i) k (x ∘ q)) :=
    (UniformL2Bound.sum Finset.univ (fun q _ =>
      (hU (q.symm i)).comp_measurePreserving (measurePreserving_spatialPermutation q))).const_mul P⁻¹
  refine hNL2.mono_real (fun k => (((hg k).continuous_fderiv (by simp)).clm_apply
    continuous_const |>.smul (hψ k t).continuous).aestronglyMeasurable) fun k => ?_
  have hPerm (q : Equiv.Perm (Fin n)) : (fun x => b k (x ∘ q)) =ᵐ[volume] b k :=
    (spinMassDensity_ae_permutation
      (fun p s => Eventually.of_forall ((ψ k).property.1 p s)) q).mono
      (fun x hx => by simp only [b, regularizedSpinAmplitude, hx])
  filter_upwards [(ae_all_iff).2 hPerm] with x hx
  let D (q : Equiv.Perm (Fin n)) := fderiv ℝ (f k) (x ∘ q) (coordinateDirection (q.symm i) j)
  change ‖fderiv ℝ (permutationAverageMultiplier (f k)) x (coordinateDirection i j) •
    (ψ k).val t x‖ ≤ P⁻¹ * ∑ q : Equiv.Perm (Fin n), U (q.symm i) k (x ∘ q)
  rw [fderiv_permutationAverageMultiplier_coordinate ((hf k).differentiable (by simp)), norm_smul]
  change ‖P⁻¹ * ∑ q, D q‖ * ‖(ψ k).val t x‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hN₀), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN₀)
  calc
    _ ≤ (∑ q, ‖D q‖) * ‖(ψ k).val t x‖ := mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
    _ = ∑ q, ‖D q‖ * ‖(ψ k).val t x‖ := Finset.sum_mul ..
    _ ≤ _ := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      have hψb : ‖(ψ k).val t x‖ ≤ b k (x ∘ q) :=
        ((norm_spinor_le_spinMassAmplitude (ψ k).val t x).trans
          (spinMassAmplitude_le_regularizedSpinAmplitude (δ k) (ψ k).val x)).trans_eq (hx q).symm
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hψb (norm_nonneg _)).trans
        (norm_fderiv_labelledRegularizedOverlapMultiplier_apply_weighted_le (T k) (σ k)
          ((hb k).differentiable (by simp) _) ((hd k).differentiable (by simp))
          (Real.sqrt_nonneg _) (fun s _ => hd₀ k _) (fun s hs => hdb k s hs _) (hε k))

/-- Averaging the regularized quotient preserves its pointwise sign-weight bound. -/
theorem norm_physicalOverlapAverage_le {n : ℕ} (T : Finset (Positions n))
    (σ : Positions n → ℝ) {b d : Positions n → ℝ}
    (hd₀ : ∀ x, 0 ≤ d x) (hdb : ∀ s ∈ T, ∀ x, d (x - s) ≤ b x) {ε : ℝ} (hε : 0 < ε)
    (x : Positions n) :
    ‖permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ b d ε) x‖ ≤
      ∑ s ∈ T, |σ s| := by
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hN : 0 < N := by
    change 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin n)))
  let C := ∑ s ∈ T, |σ s|
  change ‖N⁻¹ * ∑ q : Equiv.Perm (Fin n),
    labelledRegularizedOverlapMultiplier T σ b d ε (x ∘ q)‖ ≤ C
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  calc
    _ ≤ N⁻¹ * ∑ q : Equiv.Perm (Fin n), C := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ =>
        norm_labelledRegularizedOverlapMultiplier_le T σ (fun _ _ => hd₀ _) (fun s hs => hdb s hs _) hε))
      (inv_nonneg.mpr hN.le)
    _ = C := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      change N⁻¹ * N * C = C
      rw [inv_mul_cancel₀ hN.ne', one_mul]

set_option maxHeartbeats 1500000 in
/-- Uniform graph bounds for the supported products of smooth fermionic
core vectors with powers of the averaged physical overlap quotient.
The denominator regularization can vary arbitrarily across the family. -/
theorem exists_varyingLabelledRegularizedOverlapAveragePower_uniformGraph {I : Type*} {n : ℕ}
    (Ω : I → Set (Positions n)) (T : I → Finset (Positions n)) (N : ℕ) (hT : ∀ k, (T k).card ≤ N)
    (σ : I → Positions n → ℝ) (hσ : ∀ k s, |σ k s| ≤ 1)
    (ψ : I → FermionFormCore n) {B : ℝ} (hB : ∀ k, ‖formCoreToClosure n (ψ k)‖ ≤ B)
    (δ : I → ℝ) (hδ : ∀ k, 0 < δ k)
    (d : I → Positions n → ℝ) (hd : ∀ k, ContDiff ℝ ∞ (d k))
    (hdc : ∀ k, HasCompactSupport (d k)) (hd₀ : ∀ k x, 0 ≤ d k x)
    (hdb : ∀ k s, s ∈ T k → ∀ x, d k (x - s) ≤ regularizedSpinAmplitude (δ k) (ψ k).val x)
    (hbL2 : ∀ (i : Fin n) (j : Fin 3), UniformL2Bound volume (fun k x => fderiv ℝ
      (regularizedSpinAmplitude (δ k) (ψ k).val) x (coordinateDirection i j)))
    (hdL2 : ∀ (i : Fin n) (j : Fin 3), UniformL2Bound volume
      (fun k x => fderiv ℝ (d k) x (coordinateDirection i j)))
    (hSupp : ∀ k (q : Equiv.Perm (Fin n)) s, s ∈ T k → ∀ x, d k ((x ∘ q) - s) ≠ 0 → x ∈ Ω k)
    (ε : I → ℝ) (hε : ∀ k, 0 < ε k) (p : ℕ) (hp : p ≠ 0) :
    let g (k : I) := permutationAverageMultiplier
      (labelledRegularizedOverlapMultiplier (T k) (σ k) (regularizedSpinAmplitude (δ k) (ψ k).val) (d k) (ε k))
    ∃ D : ℝ, ∃ v : I → sobolevGraphClosure n,
      (∀ k, v k ∈ closedDirichletFormDomain (Ω k) ∧ ‖v k‖ ≤ D) ∧
      ∀ k (t : Spins n), (v k).val (t, none) =ᵐ[volume] fun x => g k x ^ p • (ψ k).val t x := by
  intro g
  let b (k : I) := regularizedSpinAmplitude (δ k) (ψ k).val
  let G (k : I) (x : Positions n) := g k x ^ p
  let C : ℝ := N
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hψ (k : I) (s : Spins n) : ContDiff ℝ ∞ ((ψ k).val s) := ((ψ k).property.2 s).1
  have hb (k : I) : ContDiff ℝ ∞ (b k) := contDiff_regularizedSpinAmplitude (hδ k).ne' (hψ k)
  have hg (k : I) : ContDiff ℝ ∞ (g k) := contDiff_permutationAverageMultiplier
    (contDiff_labelledRegularizedOverlapMultiplier (T k) (σ k) (hb k) (hd k) (hε k))
  have hG (k : I) : ContDiff ℝ ∞ (G k) := (hg k).pow p
  have hgB (k : I) (x : Positions n) : ‖g k x‖ ≤ C :=
    (norm_physicalOverlapAverage_le (T k) (σ k) (hd₀ k) (hdb k) (hε k) x).trans (calc
      _ ≤ ∑ _s ∈ T k, (1 : ℝ) := Finset.sum_le_sum fun s _ => hσ k s
      _ ≤ C := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using (Nat.cast_le.mpr (hT k) : ((T k).card : ℝ) ≤ N))
  have hGB (k : I) (x : Positions n) : ‖G k x‖ ≤ C ^ p := by
    change ‖g k x ^ p‖ ≤ _
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgB k x) p
  have hDG (t : Spins n) (i : Fin n) (j : Fin 3) :
      UniformL2Bound volume
        (fun k x => fderiv ℝ (G k) x (coordinateDirection i j) • (ψ k).val t x) := by
    have hDg := uniformL2Bound_overlapAverageDerivativeProduct T N hT σ hσ ψ δ hδ d hd hd₀ hdb hbL2 hdL2 ε hε t i j
    refine hDg.mono_mul ((p : ℝ) * C ^ (p - 1))
      (fun k => (((hG k).continuous_fderiv (by simp)).clm_apply
        continuous_const |>.smul (hψ k t).continuous).aestronglyMeasurable) fun k =>
      Eventually.of_forall fun x => ?_
    let e := coordinateDirection i j
    have hDer : fderiv ℝ (G k) x = (p • g k x ^ (p - 1)) • fderiv ℝ (g k) x :=
      fderiv_fun_pow p ((hg k).differentiable (by simp) x)
    change ‖fderiv ℝ (G k) x e • (ψ k).val t x‖ ≤
      (p : ℝ) * C ^ (p - 1) * ‖fderiv ℝ (g k) x e • (ψ k).val t x‖
    rw [hDer, ContinuousLinearMap.smul_apply, smul_assoc, norm_smul, nsmul_eq_mul,
      norm_mul, Real.norm_natCast, norm_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hgB k x) (p - 1)) (Nat.cast_nonneg _)) (norm_nonneg _)
  choose v hv hMass hDer using fun k =>
    exists_labelledRegularizedOverlapAveragePower_closedDirichletGraph (Ω k) (T k) (σ k)
      (hb k) (hd k) (hdc k) (hSupp k) (hε k) p hp (formCoreToClosure n (ψ k))
  have hMassCore (k : I) (t : Spins n) :
      (v k).val (t, none) =ᵐ[volume] fun x => G k x • (ψ k).val t x :=
    (hMass k t).trans ((formCoreGraph_massEntry (ψ k) t).mono fun x hx =>
      congrArg (G k x • ·) hx)
  have hDerCore (k : I) (t : Spins n) (i : Fin n) (j : Fin 3) :
      (v k).val (t, some (i, j)) =ᵐ[volume] fun x =>
        G k x • fderiv ℝ ((ψ k).val t) x (coordinateDirection i j) +
          fderiv ℝ (G k) x (coordinateDirection i j) • (ψ k).val t x := by
    filter_upwards [hDer k t i j, formCoreGraph_massEntry (ψ k) t,
      formCoreGraph_derivativeEntry (ψ k) t i j] with x h₁ h₂ h₃
    rw [h₁, formCoreToClosure_val, h₂, h₃]
  have hEach (a : JetIndex n) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k, ‖(v k).val a‖ ≤ D := by
    rcases a with ⟨t, _ | ⟨i, j⟩⟩
    · have hU : UniformL2Bound volume (fun k x => G k x • (ψ k).val t x) := by
        refine (uniformL2Bound_coreMass ψ hB t).mono_mul (C ^ p)
          (fun k => ((hG k).continuous.smul (hψ k t).continuous).aestronglyMeasurable)
          fun k => Eventually.of_forall fun x => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hGB k x) (norm_nonneg _)
      exact hU.lp_bound (fun k => (v k).val (t, none)) (fun k => hMassCore k t)
    · let e := coordinateDirection i j
      have hU : UniformL2Bound volume (fun k x => G k x • fderiv ℝ ((ψ k).val t) x e) := by
        refine (uniformL2Bound_coreDerivative ψ hB t i j).mono_mul (C ^ p)
          (fun k => ((hG k).continuous.smul
            (((hψ k t).continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable)
          fun k => Eventually.of_forall fun x => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hGB k x) (norm_nonneg _)
      exact (hU.add (hDG t i j)).lp_bound (fun k => (v k).val (t, some (i, j)))
        (fun k => hDerCore k t i j)
  choose D hD₀ hD using hEach
  refine ⟨√(∑ a, (D a) ^ 2), v, fun k => ⟨hv k, ?_⟩, hMassCore⟩
  change ‖(v k).val‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
  rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hD a k) 2)

end Isomerization
