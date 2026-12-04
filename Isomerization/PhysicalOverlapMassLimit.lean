import Isomerization.BoundedDirichletGraphClosure
import Isomerization.RegularizedOverlapStrongGraph

open Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

theorem norm_labelledRegularizedOverlapMultiplier_le {n : ℕ}
    (T : Finset (Positions n)) (σ : Positions n → ℝ) {b d : Positions n → ℝ} {x : Positions n}
    (hd₀ : ∀ s ∈ T, 0 ≤ d (x - s)) (hdb : ∀ s ∈ T, d (x - s) ≤ b x)
    {ε : ℝ} (hε : 0 < ε) :
    ‖labelledRegularizedOverlapMultiplier T σ b d ε x‖ ≤ ∑ s ∈ T, |σ s| := by
  unfold labelledRegularizedOverlapMultiplier
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  have hDen := add_pos_of_nonneg_of_pos (sq_nonneg (b x)) hε
  have hsq := (sq_le_sq₀ (hd₀ s hs) ((hd₀ s hs).trans (hdb s hs))).2 (hdb s hs)
  rw [norm_mul, Real.norm_eq_abs (σ s), Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hDen.le)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((div_le_one hDen).2 (hsq.trans (le_add_of_nonneg_right hε.le)))

private theorem norm_permutationAverageMultiplier_le {n : ℕ} (g : Positions n → ℝ)
    {C : ℝ} (hg : ∀ x, ‖g x‖ ≤ C) (x : Positions n) :
    ‖permutationAverageMultiplier g x‖ ≤ C := by
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hN : 0 < N := by
    change 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin n)))
  change ‖N⁻¹ * ∑ p : Equiv.Perm (Fin n), g (x ∘ p)‖ ≤ C
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  calc
    _ ≤ N⁻¹ * ∑ p : Equiv.Perm (Fin n), C := mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hg (x ∘ p))) (inv_nonneg.mpr hN.le)
    _ = C := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      change N⁻¹ * N * C = C
      rw [inv_mul_cancel₀ hN.ne', one_mul]

/-- The actual signed quotient, after permutation averaging and any
fixed power, preserves almost-everywhere convergence of the amplitudes. -/
theorem ae_tendsto_labelledRegularizedOverlapAveragePower {n : ℕ}
    (T : Finset (Positions n)) (σ : Positions n → ℝ) {ε : ℝ} (hε : 0 < ε) (p : ℕ)
    (b d : ℕ → Positions n → ℝ) (b₀ d₀ : Positions n → ℝ)
    (hb : ∀ᵐ x ∂volume, Tendsto (fun k => b k x) atTop (𝓝 (b₀ x)))
    (hd : ∀ᵐ x ∂volume, Tendsto (fun k => d k x) atTop (𝓝 (d₀ x))) :
    ∀ᵐ x ∂volume,
      Tendsto (fun k => permutationAverageMultiplier
        (labelledRegularizedOverlapMultiplier T σ (b k) (d k) ε) x ^ p) atTop
        (𝓝 (permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ b₀ d₀ ε) x ^ p)) := by
  have hShift (s : T) : ∀ᵐ x ∂volume,
      Tendsto (fun k => d k (x - (s : Positions n))) atTop (𝓝 (d₀ (x - (s : Positions n)))) := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right volume (-(s : Positions n))).quasiMeasurePreserving.ae hd
  let g (k : ℕ) := labelledRegularizedOverlapMultiplier T σ (b k) (d k) ε
  let g₀ := labelledRegularizedOverlapMultiplier T σ b₀ d₀ ε
  have hG : ∀ᵐ x ∂volume, Tendsto (fun k => g k x) atTop (𝓝 (g₀ x)) := by
    filter_upwards [hb, (ae_all_iff).2 hShift] with x hx hdx
    refine tendsto_finset_sum T fun s hs => tendsto_const_nhds.mul ?_
    exact ((hdx ⟨s, hs⟩).pow 2).div ((hx.pow 2).add tendsto_const_nhds)
      (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
  have hPerm (q : Equiv.Perm (Fin n)) : ∀ᵐ x ∂volume,
      Tendsto (fun k => g k (x ∘ q)) atTop (𝓝 (g₀ (x ∘ q))) :=
    (measurePreserving_spatialPermutation q).quasiMeasurePreserving.ae hG
  filter_upwards [(ae_all_iff).2 hPerm] with x hx
  exact (tendsto_const_nhds.mul (tendsto_finset_sum Finset.univ fun q _ => hx q)).pow p

/-- Strong convergence of the physical values for the actual quotient
allows the bounded form closure to preserve the supported product. -/
theorem exists_labelledRegularizedOverlapAveragePower_closedDirichletGraph_of_bounded_jets
    {n : ℕ} (Ω : Set (Positions n)) (T : Finset (Positions n)) (σ : Positions n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (p : ℕ)
    (b d : ℕ → Positions n → ℝ) (b₀ d₀ : Positions n → ℝ)
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) (hd : ∀ k, ContDiff ℝ ∞ (d k))
    (hbLim : ∀ᵐ x ∂volume, Tendsto (fun k => b k x) atTop (𝓝 (b₀ x)))
    (hdLim : ∀ᵐ x ∂volume, Tendsto (fun k => d k x) atTop (𝓝 (d₀ x)))
    (hd₀ : ∀ k x, 0 ≤ d k x) (hdb : ∀ k s, s ∈ T → ∀ x, d k (x - s) ≤ b k x)
    (u v : ℕ → sobolevGraphClosure n) (u₀ : sobolevGraphClosure n)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : ∀ k, v k ∈ closedDirichletFormDomain Ω)
    {B : ℝ} (hB : ∀ k, ‖v k‖ ≤ B)
    (hMass : ∀ k t, (v k).val (t, none) =ᵐ[volume] fun x =>
      permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ (b k) (d k) ε) x ^ p •
        (u k).val (t, none) x) :
    ∃ v₀ ∈ closedDirichletFormDomain Ω, ‖v₀‖ ≤ B ∧
      ∀ t : Spins n, v₀.val (t, none) =ᵐ[volume] fun x =>
        permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ b₀ d₀ ε) x ^ p •
          u₀.val (t, none) x := by
  let g (k : ℕ) := permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ (b k) (d k) ε)
  let g₀ := permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ b₀ d₀ ε)
  let a (k : ℕ) (x : Positions n) : ℂ := (g k x ^ p : ℝ)
  let a₀ (x : Positions n) : ℂ := (g₀ x ^ p : ℝ)
  let C := (∑ s ∈ T, |σ s|) ^ p
  have hCnonneg : 0 ≤ ∑ s ∈ T, |σ s| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha (k : ℕ) : AEStronglyMeasurable (a k) volume :=
    (Complex.continuous_ofReal.comp ((contDiff_permutationAverageMultiplier
      (contDiff_labelledRegularizedOverlapMultiplier T σ (hb k) (hd k) hε)).continuous.pow p)).aestronglyMeasurable
  have hAlim : ∀ᵐ x ∂volume, Tendsto (fun k => a k x) atTop (𝓝 (a₀ x)) :=
    (ae_tendsto_labelledRegularizedOverlapAveragePower T σ hε p b d b₀ d₀ hbLim hdLim).mono
      (fun x hx => (Complex.continuous_ofReal.tendsto (g₀ x ^ p)).comp hx)
  have ha₀ : AEStronglyMeasurable a₀ volume := aestronglyMeasurable_of_tendsto_ae _ ha hAlim
  have hC (k : ℕ) (x : Positions n) : ‖a k x‖ ≤ C := by
    simp only [a, Complex.norm_real, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_permutationAverageMultiplier_le _ (fun x =>
      norm_labelledRegularizedOverlapMultiplier_le T σ (fun s _ => hd₀ k (x - s)) (fun s hs => hdb k s hs x)
        hε) x) p
  have hClim : ∀ᵐ x ∂volume, ‖a₀ x‖ ≤ C :=
    hAlim.mono (fun x hx => isClosed_Iic.mem_of_tendsto hx.norm (Eventually.of_forall fun k => hC k x))
  have hCoord (t : Spins n) : Tendsto (fun k => (u k).val (t, none)) atTop (𝓝 (u₀.val (t, none))) :=
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : JetIndex n => SpinorL2 n) (t, none)).continuous.tendsto _).comp
      (continuous_subtype_val.tendsto _ |>.comp hu)
  choose w w₀ hw hwv hw₀ using fun t => exists_strong_L2_mul_of_bounded_ae a a₀
    (fun k => (u k).val (t, none)) (u₀.val (t, none)) ha ha₀ (pow_nonneg hCnonneg p)
    (fun k => Eventually.of_forall (hC k)) hClim hAlim (hCoord t)
  have hEq (k : ℕ) (t : Spins n) : (v k).val (t, none) = w t k := by
    apply Lp.ext
    filter_upwards [hMass k t, hwv t k] with x h1 h2
    rw [h1, h2]
    simp only [a, g, Complex.real_smul]
  let F := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Spins n => SpinorL2 n)
  let y : FermionAmbientL2 n := F.symm w₀
  have hPi : Tendsto (fun k => F (ambientJetValues n (v k).val)) atTop (𝓝 (F y)) := by
    apply tendsto_pi_nhds.2
    intro t
    change Tendsto (fun k => (v k).val (t, none)) atTop (𝓝 (w₀ t))
    simpa only [hEq] using hw t
  have hValue : Tendsto (fun k => ambientJetValues n (v k).val) atTop (𝓝 y) := by
    simpa only [Function.comp_apply, F.symm_apply_apply] using (F.symm.continuous.tendsto _).comp hPi
  obtain ⟨v₀, hv₀, hB₀, hV₀⟩ := exists_closedDirichletFormDomain_of_bounded_jet Ω v hv hB hValue
  refine ⟨v₀, hv₀, hB₀, fun t => ?_⟩
  have he : v₀.val (t, none) = w₀ t := congrArg (fun z : FermionAmbientL2 n => z t) hV₀
  rw [he]
  exact (hw₀ t).mono (fun x hx => by simpa only [a₀, g₀, Complex.real_smul] using hx)

end Isomerization
