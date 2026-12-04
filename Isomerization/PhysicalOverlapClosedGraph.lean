import Isomerization.PhysicalOverlapUniformGraph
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

set_option maxHeartbeats 1800000 in
/-- The actual finite overlap quotient of the spin norm, averaged over
coordinate permutations and raised to a positive integral power, maps
one physical form vector into the supported Dirichlet form domain.
The resulting vector has a graph bound uniform over all positive
denominator regularizations. -/
theorem exists_physicalOverlapAveragePower_closedDirichletFormDomain {n : ℕ}
    (Ω : Set (Positions n)) (T : Finset (Positions n)) (hT : T.Nonempty)
    (σ θ : Positions n → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1)
    (hθSupp : ∀ (q : Equiv.Perm (Fin n)) x, θ (x ∘ q) ≠ 0 → x ∈ Ω)
    (u : sobolevGraphClosure n) (p : ℕ) (hp : p ≠ 0) :
    let ψ : Spinor n := fun t x => u.val (t, none) x
    let b := spinMassAmplitude ψ
    let d := finiteTranslateOverlap T hT (fun x => θ x * b x)
    ∃ D : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ closedDirichletFormDomain Ω, ‖v‖ ≤ D ∧
        ∀ t : Spins n, v.val (t, none) =ᵐ[volume] fun x =>
          permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ b d ε) x ^ p • ψ t x := by
  intro ψ₀ b₀ d₀
  obtain ⟨ψ, hSeq, hψLim⟩ := exists_coreSequence_with_ae_mass_tendsto u
  obtain ⟨B, hB⟩ :=
    (Metric.isBounded_range_of_tendsto (fun k => formCoreToClosure n (ψ k)) hSeq).exists_norm_le
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := Nat.one_div_pos_of_nat
  have hδ₁ (k : ℕ) : δ k ≤ 1 :=
    (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg k))
  let b (k : ℕ) := regularizedSpinAmplitude (δ k) (ψ k).val
  obtain ⟨d, hSmooth, hd₀, hOrder, _, hdBound, _, hbLim, hdLim⟩ :=
    exists_physicalOverlapApproximants T hT θ hθ hθc hθ₀ hθ₁ δ hδ
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => (ψ k).val) ψ₀
      (fun k t => ((ψ k).property.2 t).1) hψLim
  have hdb (k : ℕ) (s : Positions n) (hs : s ∈ T) (x : Positions n) :
      d k (x - s) ≤ b k x := (hOrder k s hs x).1.trans (hOrder k s hs x).2
  have hSupp (k : ℕ) (q : Equiv.Perm (Fin n)) (s : Positions n) (hs : s ∈ T)
      (x : Positions n) (hx : d k ((x ∘ q) - s) ≠ 0) : x ∈ Ω := by
    refine hθSupp q x (fun hZero => ?_)
    have hLe := (hOrder k s hs (x ∘ q)).1
    change d k ((x ∘ q) - s) ≤ θ (x ∘ q) * b k (x ∘ q) at hLe
    rw [hZero, zero_mul] at hLe
    exact hx (le_antisymm hLe (hd₀ k _))
  let P := {ε : ℝ // 0 < ε}
  let I := ℕ × P
  let ψ' (k : I) := ψ k.1
  let δ' (k : I) := δ k.1
  let d' (k : I) := d k.1
  let ε' (k : I) : ℝ := k.2.val
  obtain ⟨D, v, hv, hMass⟩ := exists_labelledRegularizedOverlapAveragePower_uniformGraph
    Ω T σ θ hθ hθc hθ₀ hθ₁ ψ' (fun k => hB _ ⟨k.1, rfl⟩) δ'
    (fun k => hδ k.1) (fun k => hδ₁ k.1) d' (fun k => (hSmooth k.1).2.1)
    (fun k => (hSmooth k.1).2.2) (fun k => hd₀ k.1) (fun k => hdb k.1)
    (fun k => hdBound k.1) (fun k => hSupp k.1) ε' (fun k => k.2.property) p hp
  refine ⟨D, fun ε hε => ?_⟩
  let vε (k : ℕ) := v (k, ⟨ε, hε⟩)
  refine exists_labelledRegularizedOverlapAveragePower_closedDirichletGraph_of_bounded_jets
    Ω T σ hε p b d b₀ d₀ (fun k => (hSmooth k).1) (fun k => (hSmooth k).2.1)
    hbLim hdLim hd₀ hdb (fun k => formCoreToClosure n (ψ k)) vε u hSeq
    (fun k => (hv (k, ⟨ε, hε⟩)).1) (fun k => (hv (k, ⟨ε, hε⟩)).2) fun k t => ?_
  exact (hMass (k, ⟨ε, hε⟩) t).trans ((formCoreGraph_massEntry (ψ k) t).symm.mono fun x hx =>
    congrArg (permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ (b k) (d k) ε) x ^ p • ·) hx)

end Isomerization
