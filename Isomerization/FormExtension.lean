import Isomerization.FormMetric
import Mathlib.Analysis.Normed.Operator.Completeness

namespace Isomerization

noncomputable section

open scoped Topology

section DenseSesquilinear

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Extension of a complex continuous linear functional along a dense linear isometry,
as a continuous linear map between the spaces of functionals. -/
private def extendFunctional (j : E →L[ℂ] G) (hd : DenseRange j) (hj : Isometry j) :
    (E →L[ℂ] ℂ) →L[ℂ] (G →L[ℂ] ℂ) := by
  let ext (f : E →L[ℂ] ℂ) := f.extend j hd hj.isUniformInducing
  have heval (f : E →L[ℂ] ℂ) (x : E) : ext f (j x) = f x :=
    ContinuousLinearMap.extend_eq _ _ _ _ _
  have hnorm (x : E) : ‖j x‖ = ‖x‖ := by
    simpa only [map_zero, dist_zero_right] using hj.dist_eq x 0
  refine LinearMap.mkContinuous
    { toFun := ext
      map_add' := fun f g => ?_
      map_smul' := fun c f => ?_ } 1 ?_
  · ext z
    refine hd.induction_on z ?_ ?_
    · exact isClosed_eq (ext (f + g)).continuous
        ((ext f).continuous.add (ext g).continuous)
    · intro x
      change ext (f + g) (j x) = ext f (j x) + ext g (j x)
      rw [heval, heval, heval]
      rfl
  · ext z
    refine hd.induction_on z ?_ ?_
    · exact isClosed_eq (ext (c • f)).continuous
        ((ext f).continuous.const_smul c)
    · intro x
      change ext (c • f) (j x) = c • ext f (j x)
      rw [heval, heval]
      rfl
  · intro f
    change ‖ext f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) (fun z => ?_)
    refine hd.induction_on z ?_ ?_
    · exact isClosed_le (ext f).continuous.norm (continuous_const.mul continuous_norm)
    · intro x
      rw [heval, hnorm]
      exact f.le_opNorm x

/-- Dense isometric extensions preserve bounded sesquilinear forms. -/
def extendSesquilinear (j : E →L[ℂ] G) (hd : DenseRange j) (hj : Isometry j)
    (B : E →SL[starRingEnd ℂ] E →L[ℂ] ℂ) :
    G →SL[starRingEnd ℂ] G →L[ℂ] ℂ :=
  ((extendFunctional j hd hj).comp B).extend j hd hj.isUniformInducing

@[simp] theorem extendSesquilinear_apply (j : E →L[ℂ] G) (hd : DenseRange j)
    (hj : Isometry j) (B : E →SL[starRingEnd ℂ] E →L[ℂ] ℂ) (x y : E) :
    extendSesquilinear j hd hj B (j x) (j y) = B x y := by
  unfold extendSesquilinear
  rw [ContinuousLinearMap.extend_eq]
  change (B x).extend j hd hj.isUniformInducing (j y) = B x y
  exact ContinuousLinearMap.extend_eq _ _ _ _ _

end DenseSesquilinear

section FormCore

abbrev CoreGraphRange (n : ℕ) := LinearMap.range (formCoreGraph n)

private def coreGraphEquiv (n : ℕ) : FermionFormCore n ≃ₗ[ℂ] CoreGraphRange n :=
  LinearEquiv.ofInjective (formCoreGraph n) (formCoreGraph_injective n)

private def coreGraphInclusion (n : ℕ) :
    CoreGraphRange n →L[ℂ] sobolevGraphClosure n :=
  (Submodule.inclusion (LinearMap.range (formCoreGraph n)).le_topologicalClosure).mkContinuous 1
    (fun x => by change ‖x.val‖ ≤ 1 * ‖x.val‖; rw [one_mul])

private theorem coreGraphInclusion_isometry (n : ℕ) : Isometry (coreGraphInclusion n) := by
  intro x y
  rfl

private theorem coreGraphInclusion_dense (n : ℕ) : DenseRange (coreGraphInclusion n) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  have he : Set.range (Subtype.val ∘ coreGraphInclusion n) =
      (LinearMap.range (formCoreGraph n) : Set (SobolevJet n)) := Subtype.range_coe
  rw [he]
  exact x.property

private def boundedCoreForm (n : ℕ)
    (B : FermionFormCore n →ₛₗ[starRingEnd ℂ] FermionFormCore n →ₗ[ℂ] ℂ)
    (K : ℝ) (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖formCoreGraph n x‖ * ‖formCoreGraph n y‖) :
    CoreGraphRange n →SL[starRingEnd ℂ] CoreGraphRange n →L[ℂ] ℂ := by
  let e := coreGraphEquiv n
  have hnorm (x : CoreGraphRange n) : ‖formCoreGraph n (e.symm x)‖ = ‖x‖ := by
    change ‖(e (e.symm x)).val‖ = ‖x.val‖
    rw [e.apply_symm_apply]
  have hxy (x y : CoreGraphRange n) : ‖B (e.symm x) (e.symm y)‖ ≤ K * ‖x‖ * ‖y‖ := by
    simpa only [hnorm] using hB (e.symm x) (e.symm y)
  let B₁ (x : CoreGraphRange n) : CoreGraphRange n →L[ℂ] ℂ :=
    ((B (e.symm x)).comp e.symm.toLinearMap).mkContinuous (K * ‖x‖) (hxy x)
  refine LinearMap.mkContinuous
    { toFun := B₁
      map_add' := fun x y => ?_
      map_smul' := fun c x => ?_ } K (fun x => ?_)
  · ext z
    change B (e.symm (x + y)) (e.symm z) = B (e.symm x) (e.symm z) + B (e.symm y) (e.symm z)
    simp
  · ext z
    change B (e.symm (c • x)) (e.symm z) = (starRingEnd ℂ c) • B (e.symm x) (e.symm z)
    rw [map_smul, LinearMap.map_smulₛₗ]
    rfl
  · exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg x)) (hxy x)

/-- Extend a bounded sesquilinear form on smooth spinors to the closed derivative graph. -/
def extendFormCoreSesquilinear (n : ℕ)
    (B : FermionFormCore n →ₛₗ[starRingEnd ℂ] FermionFormCore n →ₗ[ℂ] ℂ)
    (K : ℝ) (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖formCoreGraph n x‖ * ‖formCoreGraph n y‖) :
    sobolevGraphClosure n →SL[starRingEnd ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  extendSesquilinear (coreGraphInclusion n) (coreGraphInclusion_dense n)
    (coreGraphInclusion_isometry n) (boundedCoreForm n B K hK hB)

@[simp] theorem extendFormCoreSesquilinear_apply (n : ℕ)
    (B : FermionFormCore n →ₛₗ[starRingEnd ℂ] FermionFormCore n →ₗ[ℂ] ℂ)
    (K : ℝ) (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖formCoreGraph n x‖ * ‖formCoreGraph n y‖)
    (x y : FermionFormCore n) :
    extendFormCoreSesquilinear n B K hK hB (formCoreToClosure n x) (formCoreToClosure n y) =
      B x y := by
  change extendSesquilinear _ _ _ _
    (coreGraphInclusion n (coreGraphEquiv n x)) (coreGraphInclusion n (coreGraphEquiv n y)) = _
  rw [extendSesquilinear_apply]
  change B ((coreGraphEquiv n).symm (coreGraphEquiv n x))
    ((coreGraphEquiv n).symm (coreGraphEquiv n y)) = B x y
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem extendFormCoreSesquilinear_bound (n : ℕ)
    (B : FermionFormCore n →ₛₗ[starRingEnd ℂ] FermionFormCore n →ₗ[ℂ] ℂ)
    (K : ℝ) (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖formCoreGraph n x‖ * ‖formCoreGraph n y‖)
    (x y : sobolevGraphClosure n) :
    ‖extendFormCoreSesquilinear n B K hK hB x y‖ ≤ K * ‖x‖ * ‖y‖ := by
  let F := extendFormCoreSesquilinear n B K hK hB
  have hcont : Continuous (fun z : sobolevGraphClosure n × sobolevGraphClosure n =>
      F z.1 z.2) := (F.continuous.comp continuous_fst).clm_apply continuous_snd
  refine (formCoreToClosure_denseRange n).induction_on₂ ?_ ?_ x y
  · exact isClosed_le hcont.norm
      ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)
  · intro a b
    rw [extendFormCoreSesquilinear_apply]
    exact hB a b

/-- Two-sided diagonal estimates on core spinors persist on the completed form domain. -/
theorem extendFormCoreSesquilinear_diagonal_bounds (n : ℕ)
    (B : FermionFormCore n →ₛₗ[starRingEnd ℂ] FermionFormCore n →ₗ[ℂ] ℂ)
    (K : ℝ) (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖formCoreGraph n x‖ * ‖formCoreGraph n y‖)
    (a b : ℝ) (hb : ∀ x, a * ‖formCoreGraph n x‖ ^ 2 ≤ (B x x).re ∧
      (B x x).re ≤ b * ‖formCoreGraph n x‖ ^ 2)
    (x : sobolevGraphClosure n) :
    a * ‖x‖ ^ 2 ≤ (extendFormCoreSesquilinear n B K hK hB x x).re ∧
      (extendFormCoreSesquilinear n B K hK hB x x).re ≤ b * ‖x‖ ^ 2 := by
  let F := extendFormCoreSesquilinear n B K hK hB
  have hcont : Continuous (fun z => (F z z).re) :=
    Complex.continuous_re.comp (F.continuous.clm_apply continuous_id)
  refine (formCoreToClosure_denseRange n).induction_on x ?_ ?_
  · exact (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) hcont).inter
      (isClosed_le hcont (continuous_const.mul (continuous_norm.pow 2)))
  · intro ψ
    rw [extendFormCoreSesquilinear_apply]
    exact hb ψ

theorem extendFormCoreSesquilinear_hermitian (n : ℕ)
    (B : FermionFormCore n →ₛₗ[starRingEnd ℂ] FermionFormCore n →ₗ[ℂ] ℂ)
    (K : ℝ) (hK : 0 ≤ K) (hB : ∀ x y, ‖B x y‖ ≤ K * ‖formCoreGraph n x‖ * ‖formCoreGraph n y‖)
    (hherm : ∀ x y, star (B x y) = B y x) (x y : sobolevGraphClosure n) :
    star (extendFormCoreSesquilinear n B K hK hB x y) =
      extendFormCoreSesquilinear n B K hK hB y x := by
  let F := extendFormCoreSesquilinear n B K hK hB
  change star (F x y) = F y x
  have hcont : Continuous (fun z : sobolevGraphClosure n × sobolevGraphClosure n =>
      F z.1 z.2) := (F.continuous.comp continuous_fst).clm_apply continuous_snd
  have hswap : Continuous (fun z : sobolevGraphClosure n × sobolevGraphClosure n =>
      F z.2 z.1) := (F.continuous.comp continuous_snd).clm_apply continuous_fst
  refine (formCoreToClosure_denseRange n).induction_on₂ ?_ ?_ x y
  · exact isClosed_eq hcont.star hswap
  · intro a b
    dsimp only [F]
    simpa only [extendFormCoreSesquilinear_apply] using hherm a b

end FormCore

end

end Isomerization
