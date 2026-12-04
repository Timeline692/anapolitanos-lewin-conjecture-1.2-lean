import Isomerization.PhysicalVaryingOverlapUniformGraph
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

private theorem exists_coreSequence_with_ae_mass_tendsto {n : ℕ} (u : sobolevGraphClosure n) :
    ∃ ψ : ℕ → FermionFormCore n, Tendsto (fun k => formCoreToClosure n (ψ k)) atTop (𝓝 u) ∧
      ∀ t : Spins n, ∀ᵐ x ∂volume, Tendsto (fun k => (ψ k).val t x) atTop (𝓝 (u.val (t, none) x)) := by
  obtain ⟨f, hf, hLim⟩ := mem_closure_iff_seq_limit.mp (formCoreToClosure_denseRange n u)
  choose ψ hψ using hf
  have hStrong : Tendsto (fun k => formCoreToClosure n (ψ k)) atTop (𝓝 u) := by
    rwa [funext hψ]
  have hCoord (t : Spins n) :
      Tendsto (fun k => formCoreGraph n (ψ k) (t, none)) atTop (𝓝 (u.val (t, none))) :=
    ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : JetIndex n => SpinorL2 n) (t, none)).continuous.tendsto _).comp
      ((continuous_subtype_val.tendsto _).comp hStrong)
  classical
  have hSelect (T : Finset (Spins n)) : ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ t ∈ T, ∀ᵐ x ∂volume, Tendsto (fun k => formCoreGraph n (ψ (r k)) (t, none) x)
        atTop (𝓝 (u.val (t, none) x)) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert t T ht ih =>
      obtain ⟨r, hr, hT⟩ := ih
      have hM := tendstoInMeasure_of_tendsto_Lp ((hCoord t).comp hr.tendsto_atTop)
      obtain ⟨q, hq, hSub⟩ := hM.exists_seq_tendsto_ae
      refine ⟨r ∘ q, hr.comp hq, fun s hs => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact hSub
      · exact (hT s hs).mono (fun x hx => hx.comp hq.tendsto_atTop)
  obtain ⟨r, hr, hrLim⟩ := hSelect Finset.univ
  refine ⟨ψ ∘ r, hStrong.comp hr.tendsto_atTop, fun t => ?_⟩
  have hAE (k : ℕ) := formCoreGraph_massEntry (ψ (r k)) t
  filter_upwards [hrLim t (Finset.mem_univ _), (ae_all_iff).2 hAE] with x hx heq
  exact hx.congr (fun k => heq k)

private theorem exists_bounded_coreSequence_with_ae_mass_tendsto {n : ℕ} (u : sobolevGraphClosure n)
    {G : ℝ} (hG : ‖u‖ ≤ G) :
    ∃ ψ : ℕ → FermionFormCore n, Tendsto (fun k => formCoreToClosure n (ψ k)) atTop (𝓝 u) ∧
      (∀ t : Spins n, ∀ᵐ x ∂volume, Tendsto (fun k => (ψ k).val t x) atTop (𝓝 (u.val (t, none) x))) ∧
      ∀ k, ‖formCoreToClosure n (ψ k)‖ ≤ G + 1 := by
  obtain ⟨ψ, hSeq, hMass⟩ := exists_coreSequence_with_ae_mass_tendsto u
  have hBound : ∀ᶠ k in atTop, ‖formCoreToClosure n (ψ k)‖ < G + 1 :=
    hSeq.norm.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨M, hM⟩ := eventually_atTop.1 hBound
  refine ⟨fun k => ψ (k + M), hSeq.comp (tendsto_add_atTop_nat M), fun t => ?_, fun k => ?_⟩
  · exact (hMass t).mono fun x hx => hx.comp (tendsto_add_atTop_nat M)
  · exact (hM (k + M) (by omega)).le

set_option maxHeartbeats 2000000 in
/-- Uniform graph control for the actual closed-state overlap, with varying
centres, shifts, sign weights, and positive regularizations. -/
theorem exists_varyingPhysicalOverlapAveragePower_closedDirichletFormDomain {I : Type*} {n : ℕ}
    {L : ℝ} (hL : 0 < L) (Ω : I → Set (Positions n)) (T : I → Finset (Positions n))
    (hT : ∀ k, (T k).Nonempty) (N : ℕ) (hN : ∀ k, (T k).card ≤ N)
    (σ : I → Positions n → ℝ) (hσ : ∀ k s, |σ k s| ≤ 1) (c : I → Positions n)
    (hθSupp : ∀ k (q : Equiv.Perm (Fin n)) x, labelledPhysicalOverlapCutoff L (c k) (x ∘ q) ≠ 0 → x ∈ Ω k)
    (u : I → sobolevGraphClosure n) {G : ℝ} (hG : ∀ k, ‖u k‖ ≤ G) (p : ℕ) (hp : p ≠ 0) :
    let ψ₀ (k : I) : Spinor n := fun t x => (u k).val (t, none) x
    let b₀ (k : I) := spinMassAmplitude (ψ₀ k)
    let d₀ (k : I) := finiteTranslateOverlap (T k) (hT k) (fun x => labelledPhysicalOverlapCutoff L (c k) x * b₀ k x)
    ∃ D : ℝ, ∀ k ε, 0 < ε →
      ∃ v ∈ closedDirichletFormDomain (Ω k), ‖v‖ ≤ D ∧
        ∀ t : Spins n, v.val (t, none) =ᵐ[volume] fun x =>
          permutationAverageMultiplier (labelledRegularizedOverlapMultiplier (T k) (σ k) (b₀ k) (d₀ k) ε) x ^ p •
            ψ₀ k t x := by
  intro ψ₀ b₀ d₀
  choose ψ hSeq hψLim hNorm using fun k => exists_bounded_coreSequence_with_ae_mass_tendsto (u k) (hG k)
  let θ (k : I) := labelledPhysicalOverlapCutoff L (c k)
  let δ (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)
  have hδ (l : ℕ) : 0 < δ l := Nat.one_div_pos_of_nat
  have hδ₁ (l : ℕ) : δ l ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg l))
  let b (k : I) (l : ℕ) := regularizedSpinAmplitude (δ l) (ψ k l).val
  have hθ (k : I) := contDiff_labelledPhysicalOverlapCutoff L (c k)
  have hθc (k : I) := hasCompactSupport_labelledPhysicalOverlapCutoff hL (c k)
  have hθ₀ (k : I) (x : Positions n) : 0 ≤ θ k x := (labelledPhysicalOverlapCutoff_unit_interval L (c k) x).1
  have hθ₁ (k : I) (x : Positions n) : θ k x ≤ 1 := (labelledPhysicalOverlapCutoff_unit_interval L (c k) x).2
  choose d hSmooth hd₀ hOrder _ hdBound _ hbLim hdLim using fun k =>
    exists_physicalOverlapApproximants (T k) (hT k) (θ k) (hθ k) (hθc k) (hθ₀ k) (hθ₁ k) δ hδ
      tendsto_one_div_add_atTop_nhds_zero_nat (fun l => (ψ k l).val) (ψ₀ k)
      (fun l t => ((ψ k l).property.2 t).1) (hψLim k)
  have hdb (k : I) (l : ℕ) (s : Positions n) (hs : s ∈ T k) (x : Positions n) : d k l (x - s) ≤ b k l x :=
    (hOrder k l s hs x).1.trans (hOrder k l s hs x).2
  have hSupp (k : I) (l : ℕ) (q : Equiv.Perm (Fin n)) (s : Positions n) (hs : s ∈ T k)
      (x : Positions n) (hx : d k l ((x ∘ q) - s) ≠ 0) : x ∈ Ω k := by
    refine hθSupp k q x (fun hZero => ?_)
    have hLe := (hOrder k l s hs (x ∘ q)).1
    change d k l ((x ∘ q) - s) ≤ θ k (x ∘ q) * b k l (x ∘ q) at hLe
    change θ k (x ∘ q) = 0 at hZero
    rw [hZero, zero_mul] at hLe
    exact hx (le_antisymm hLe (hd₀ k l _))
  let J := I × ℕ × {ε : ℝ // 0 < ε}
  let ψ' (k : J) := ψ k.1 k.2.1
  let δ' (k : J) := δ k.2.1
  let d' (k : J) := d k.1 k.2.1
  let ε' (k : J) : ℝ := k.2.2.val
  have hSlopes (i : Fin n) (j : Fin 3) := uniformL2Bound_labelledPhysicalOverlapSlopes hL
    (fun k : J => T k.1) N (fun k => hN k.1) (fun k => c k.1) ψ' (fun k => hNorm k.1 k.2.1)
    δ' (fun k => hδ k.2.1) (fun k => hδ₁ k.2.1) d' (fun k => (hSmooth k.1 k.2.1).2.1)
    (fun k => hdBound k.1 k.2.1) i j
  obtain ⟨D, v, hv, hMass⟩ := exists_varyingLabelledRegularizedOverlapAveragePower_uniformGraph
    (fun k : J => Ω k.1) (fun k => T k.1) N (fun k => hN k.1) (fun k => σ k.1) (fun k => hσ k.1) ψ'
    (fun k => hNorm k.1 k.2.1) δ' (fun k => hδ k.2.1) d'
    (fun k => (hSmooth k.1 k.2.1).2.1) (fun k => (hSmooth k.1 k.2.1).2.2)
    (fun k => hd₀ k.1 k.2.1) (fun k => hdb k.1 k.2.1) (fun i j => (hSlopes i j).1)
    (fun i j => (hSlopes i j).2) (fun k => hSupp k.1 k.2.1) ε' (fun k => k.2.2.property) p hp
  refine ⟨D, fun k ε hε => ?_⟩
  let vε (l : ℕ) := v (k, l, ⟨ε, hε⟩)
  refine exists_labelledRegularizedOverlapAveragePower_closedDirichletGraph_of_bounded_jets
    (Ω k) (T k) (σ k) hε p (b k) (d k) (b₀ k) (d₀ k) (fun l => (hSmooth k l).1)
    (fun l => (hSmooth k l).2.1) (hbLim k) (hdLim k) (hd₀ k) (hdb k)
    (fun l => formCoreToClosure n (ψ k l)) vε (u k) (hSeq k)
    (fun l => (hv (k, l, ⟨ε, hε⟩)).1) (fun l => (hv (k, l, ⟨ε, hε⟩)).2) fun l t => ?_
  exact (hMass (k, l, ⟨ε, hε⟩) t).trans ((formCoreGraph_massEntry (ψ k l) t).symm.mono fun x hx =>
    congrArg (permutationAverageMultiplier (labelledRegularizedOverlapMultiplier (T k) (σ k) (b k l) (d k l) ε) x ^ p • ·) hx)

end Isomerization
