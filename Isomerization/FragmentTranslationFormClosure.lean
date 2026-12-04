import Isomerization.FormEmbedding
import Mathlib.Analysis.Normed.Operator.Banach

open Filter Function Set
open scoped Topology

noncomputable section
namespace Isomerization

set_option maxHeartbeats 700000 in
/-- A bounded transport of the smooth graph extends to the fermionic form
domain and has exactly the prescribed action on physical L² values. -/
theorem exists_formDomainTransport_of_core_bound {n : ℕ}
    (T : FermionFormCore n →ₗ[ℂ] FermionFormCore n)
    (U : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n) {C : ℝ} (hC : 0 ≤ C)
    (hValues : ∀ ψ, fermionCoreToL2 n (T ψ) = U (fermionCoreToL2 n ψ))
    (hNorm : ∀ ψ, ‖formCoreToClosure n (T ψ)‖ ≤ C * ‖formCoreToClosure n ψ‖) :
    ∃ L : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n,
      (∀ u, formEmbedding n (L u) = U (formEmbedding n u)) ∧
      (∀ ψ, L (formCoreToClosure n ψ) = formCoreToClosure n (T ψ)) ∧
      ∀ u, ‖L u‖ ≤ C * ‖u‖ := by
  have hExists (u : sobolevGraphClosure n) :
      ∃ v : sobolevGraphClosure n, formEmbedding n v = U (formEmbedding n u) ∧ ‖v‖ ≤ C * ‖u‖ := by
    obtain ⟨f, hf, hLim⟩ := mem_closure_iff_seq_limit.mp (formCoreToClosure_denseRange n u)
    choose ψ hψ using hf
    let base (k : ℕ) := formCoreToClosure n (ψ k)
    let moved (k : ℕ) := formCoreToClosure n (T (ψ k))
    have hBase : Tendsto base atTop (𝓝 u) := by
      have h : base = f := funext hψ
      rwa [h]
    have hStep (j k : ℕ) : dist (moved j) (moved k) ≤ C * dist (base j) (base k) := by
      dsimp only [base, moved]
      simp only [dist_eq_norm, ← map_sub]
      exact hNorm (ψ j - ψ k)
    have hMoved : CauchySeq moved := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hPos : 0 < C + 1 := by positivity
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hBase.cauchySeq
        (ε / (C + 1)) (div_pos hε hPos)
      refine ⟨N, fun j hj k hk => ?_⟩
      calc
        _ ≤ C * dist (base j) (base k) := hStep j k
        _ ≤ (C + 1) * dist (base j) (base k) := by gcongr; linarith
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN j hj k hk) hPos
        _ = ε := by rw [mul_comm, div_mul_cancel₀ ε hPos.ne']
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hMoved
    have hLeft : Tendsto (fun k => formEmbedding n (moved k)) atTop (𝓝 (formEmbedding n v)) :=
      (formEmbedding n).continuous.continuousAt.tendsto.comp hv
    have hRight : Tendsto (fun k => U (formEmbedding n (base k))) atTop (𝓝 (U (formEmbedding n u))) :=
      (U.continuous.comp (formEmbedding n).continuous).continuousAt.tendsto.comp hBase
    have hCompat (k : ℕ) : formEmbedding n (moved k) = U (formEmbedding n (base k)) := by
      simp only [moved, base, formEmbedding_core, hValues]
    refine ⟨v, tendsto_nhds_unique hLeft (hRight.congr (fun k => (hCompat k).symm)), ?_⟩
    exact le_of_tendsto_of_tendsto hv.norm (tendsto_const_nhds.mul hBase.norm)
      (.of_forall fun k => hNorm (ψ k))
  let lifted (u : sobolevGraphClosure n) := Classical.choose (hExists u)
  have hLifted (u : sobolevGraphClosure n) :
      formEmbedding n (lifted u) = U (formEmbedding n u) ∧ ‖lifted u‖ ≤ C * ‖u‖ :=
    Classical.choose_spec (hExists u)
  have hComm (u : sobolevGraphClosure n) : formEmbedding n (lifted u) = U (formEmbedding n u) :=
    (hLifted u).1
  let lin : sobolevGraphClosure n →ₗ[ℂ] sobolevGraphClosure n :=
    { toFun := lifted
      map_add' := by
        intro u v
        apply formEmbedding_injective n
        simp only [map_add, hComm]
      map_smul' := by
        intro a u
        apply formEmbedding_injective n
        simp only [map_smul, RingHom.id_apply, hComm] }
  refine ⟨lin.mkContinuous C (fun u => (hLifted u).2), fun u => (hLifted u).1, ?_,
    fun u => (hLifted u).2⟩
  intro ψ
  apply formEmbedding_injective n
  change formEmbedding n (lifted (formCoreToClosure n ψ)) = _
  rw [(hLifted _).1, formEmbedding_core, formEmbedding_core, hValues]

set_option maxHeartbeats 700000 in
/-- Surjectivity on the smooth core and a lower graph bound make the same
transport a continuous linear equivalence of the completed domains. -/
theorem exists_formDomainEquiv_of_core_bounds {n : ℕ}
    (T : FermionFormCore n →ₗ[ℂ] FermionFormCore n) (hSurj : Surjective T)
    (U : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hValues : ∀ ψ, fermionCoreToL2 n (T ψ) = U (fermionCoreToL2 n ψ))
    (hNorm : ∀ ψ, ‖formCoreToClosure n (T ψ)‖ ≤ C * ‖formCoreToClosure n ψ‖)
    (hLower : ∀ ψ, ‖formCoreToClosure n ψ‖ ≤ D * ‖formCoreToClosure n (T ψ)‖) :
    ∃ L : sobolevGraphClosure n ≃L[ℂ] sobolevGraphClosure n,
      (∀ u, formEmbedding n (L u) = U (formEmbedding n u)) ∧
      ∀ ψ, L (formCoreToClosure n ψ) = formCoreToClosure n (T ψ) := by
  obtain ⟨L, hComm, hCore, _⟩ := exists_formDomainTransport_of_core_bound T U hC hValues hNorm
  have hLowerAll (u : sobolevGraphClosure n) : ‖u‖ ≤ D * ‖L u‖ := by
    apply (formCoreToClosure_denseRange n).induction_on
      (p := fun u => ‖u‖ ≤ D * ‖L u‖) u
    · exact isClosed_le continuous_norm (continuous_const.mul L.continuous.norm)
    · intro ψ
      rw [hCore]
      exact hLower ψ
  have hAnti : AntilipschitzWith ⟨D, hD⟩ L := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    simpa only [dist_eq_norm, map_sub] using hLowerAll (u - v)
  have hClosed := hAnti.isClosed_range L.uniformContinuous
  have hDense : Dense (range L) := (formCoreToClosure_denseRange n).mono (by
    rintro _ ⟨ψ, rfl⟩
    obtain ⟨φ, hφ⟩ := hSurj ψ
    exact ⟨formCoreToClosure n φ, (hCore φ).trans (congrArg (formCoreToClosure n) hφ)⟩)
  have hRange : Surjective L := range_eq_univ.mp
    (hClosed.closure_eq.symm.trans hDense.closure_eq)
  refine ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hAnti.injective)
    (LinearMap.range_eq_top.mpr hRange), hComm, hCore⟩

end Isomerization
