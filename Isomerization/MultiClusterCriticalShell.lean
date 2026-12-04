import Isomerization.NuclearBoundarySublevel
import Isomerization.SpatialBallSubmean
import Isomerization.ExteriorBufferedTrialTrace
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Order

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology Matrix

noncomputable section
namespace Isomerization

open private firstCountable_OnePoint_spatial from Isomerization.NuclearBoundarySublevel in
/-- Along a single subsequence every pair displacement either converges
in physical space or escapes all compact subsets. This simultaneous
extraction also preserves all limits already known along the sequence. -/
theorem exists_subsequence_labelledCentreDisplacement_limit {A : Type*} [Fintype A]
    (c : ℕ → A → Spatial) :
    ∃ (φ : ℕ → ℕ) (d : A × A → OnePoint Spatial), StrictMono φ ∧
      ∀ i j : A,
        (∀ x : Spatial, d (i, j) = ↑x → Tendsto (fun n => c (φ n) j - c (φ n) i) atTop (𝓝 x)) ∧
        (d (i, j) = OnePoint.infty → Tendsto (fun n => c (φ n) j - c (φ n) i) atTop (cocompact Spatial)) := by
  letI := firstCountable_OnePoint_spatial
  let P (n : ℕ) (p : A × A) : OnePoint Spatial := ↑(c n p.2 - c n p.1)
  obtain ⟨d, _, φ, hφ, hLimit⟩ := (isCompact_univ (X := A × A → OnePoint Spatial)).isSeqCompact
    (fun n => mem_univ (P n))
  refine ⟨φ, d, hφ, fun i j => ⟨?_, ?_⟩⟩
  · intro x hx
    have h := (tendsto_pi_nhds.mp hLimit) (i, j)
    rw [hx] at h
    exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.mpr h
  · intro hInf
    have h := (tendsto_pi_nhds.mp hLimit) (i, j)
    rw [hInf] at h
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.mpr h

/-- Stretch a configuration in a common spatial direction while allowing
the stretch variable to vary in all three spatial directions. -/
def stretchLabelledCentres {A : Type*} (e y : Spatial) (c : A → Spatial) : A → Spatial :=
  fun a => c a + ⟪e, c a⟫_ℝ • y

theorem stretchLabelledCentres_sub {A : Type*} (e y : Spatial) (c : A → Spatial) (i j : A) :
    stretchLabelledCentres e y c j - stretchLabelledCentres e y c i =
      (c j - c i) + ⟪e, c j - c i⟫_ℝ • y := by
  simp only [stretchLabelledCentres, inner_sub_right, sub_smul]
  abel

private theorem norm_projection_stretch_sq (e d : Spatial) (t : ℝ) :
    ‖d + (t * ⟪e, d⟫_ℝ) • e‖ ^ 2 =
      ‖d‖ ^ 2 + 2 * t * ⟪e, d⟫_ℝ ^ 2 + (t * ⟪e, d⟫_ℝ) ^ 2 * ‖e‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm d e, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

/-- A uniformly thin tube around the nonnegative stretch ray never
shortens any pair by more than a controlled fraction. This applies also
to pairs whose initial lengths diverge. -/
theorem norm_projection_stretch_lower (e d v : Spatial) {t : ℝ} (ht : 0 ≤ t) :
    (1 - ‖e‖ * ‖v‖) * ‖d‖ ≤ ‖d + ⟪e, d⟫_ℝ • (t • e + v)‖ := by
  let a := ⟪e, d⟫_ℝ
  have h0 : ‖d‖ ≤ ‖d + (t * a) • e‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_projection_stretch_sq]
    change ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 + 2 * t * a ^ 2 + (t * a) ^ 2 * ‖e‖ ^ 2
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * t * a ^ 2)).trans
      (le_add_of_nonneg_right (by positivity))
  have h1 : ‖a • v‖ ≤ ‖e‖ * ‖v‖ * ‖d‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ (‖e‖ * ‖d‖) * ‖v‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm e d) (norm_nonneg _)
      _ = _ := by ring
  have h := norm_sub_le (d + (t * a) • e + a • v) (a • v)
  rw [add_sub_cancel_right] at h
  change (1 - ‖e‖ * ‖v‖) * ‖d‖ ≤ ‖d + a • (t • e + v)‖
  rw [smul_add, smul_smul, mul_comm a t, ← add_assoc]
  linarith only [h, h0, h1]

private theorem spatialLaplacian_eq_trace (f : Spatial → ℝ) (z : Spatial) :
    InnerProductSpace.laplacian f z = (spatialHessianMatrix f z).trace := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [spatialHessianMatrix, Matrix.trace, Matrix.diag, iteratedFDeriv_two_apply]

set_option maxHeartbeats 1600000 in
private theorem trace_spatialHessianMatrix_affine_scale (f : Spatial → ℝ) (d y : Spatial) (a : ℝ) :
    (spatialHessianMatrix (fun z => f (d + a • z)) y).trace =
      a ^ 2 * (spatialHessianMatrix f (d + a • y)).trace := by
  have h : ∀ z : Spatial, fderiv ℝ (fun w => f (d + a • w)) z = a • fderiv ℝ f (d + a • z) := by
    intro z
    let F (u : Spatial) := f (d + u)
    calc
      _ = a • fderiv ℝ F (a • z) := fderiv_comp_smul (f := F) a
      _ = _ := congrArg (a • ·) (fderiv_comp_add_left (f := f) d)
  have h₂ : fderiv ℝ (fderiv ℝ (fun z => f (d + a • z))) y =
      a • a • fderiv ℝ (fderiv ℝ f) (d + a • y) := by
    rw [funext h]
    let F (u : Spatial) := fderiv ℝ f (d + u)
    change fderiv ℝ (a • (fun z => F (a • z))) y = _
    let G (z : Spatial) := F (a • z)
    have ha : fderiv ℝ (a • G) = a • fderiv ℝ G := fderiv_const_smul_of_field (f := G) a
    calc
      _ = a • fderiv ℝ (fun z => F (a • z)) y := congrFun ha y
      _ = a • a • fderiv ℝ F (a • y) := congrArg (a • ·) (fderiv_comp_smul (f := F) a)
      _ = _ := congrArg (fun v => a • a • v) (fderiv_comp_add_left (f := fderiv ℝ f) d)
  simp only [spatialHessianMatrix, Matrix.trace, Matrix.diag, h₂, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A scalar affine precomposition of a harmonic spatial field is harmonic,
including the constant transformation. -/
theorem harmonicAt_spatial_affine_scale {f : Spatial → ℝ} (d y : Spatial) (a : ℝ)
    (hf : InnerProductSpace.HarmonicAt f (d + a • y)) :
    InnerProductSpace.HarmonicAt (fun z => f (d + a • z)) y := by
  have hA : ContDiff ℝ 2 (fun z : Spatial => d + a • z) := contDiff_const.add (contDiff_id.const_smul a)
  refine ⟨hf.1.comp y hA.contDiffAt, ?_⟩
  have h := hf.2.comp_tendsto (hA.continuous.continuousAt (x := y)).tendsto
  filter_upwards [h] with z hz
  change InnerProductSpace.laplacian f (d + a • z) = 0 at hz
  rw [spatialLaplacian_eq_trace, trace_spatialHessianMatrix_affine_scale, ← spatialLaplacian_eq_trace, hz]
  simp

/-- A local minimum of a harmonic spatial field is locally constant. -/
theorem eventuallyEq_const_of_isLocalMin_harmonicAt {f : Spatial → ℝ} {c : Spatial}
    (hMin : IsLocalMin f c) (hHarmonic : InnerProductSpace.HarmonicAt f c) :
    f =ᶠ[𝓝 c] fun _ => f c := by
  let Ω := {z | InnerProductSpace.HarmonicAt f z}
  have hΩ : IsOpen Ω := InnerProductSpace.isOpen_setOf_harmonicAt f
  have hc : c ∈ Ω := hHarmonic
  have hNear : Ω ∩ {z | f c ≤ f z} ∈ 𝓝 c := inter_mem (hΩ.mem_nhds hc) hMin
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let R := r / 2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hClosed : Metric.closedBall c R ⊆ Ω ∩ {z | f c ≤ f z} :=
    (Metric.closedBall_subset_ball (by dsimp only [R]; linarith)).trans hBall
  have hΩBall := hClosed.trans inter_subset_left
  have hf : ContDiffOn ℝ 2 f Ω := fun z hz => hz.1.contDiffWithinAt
  have hTrace (z) (hz : z ∈ Ω) : (spatialHessianMatrix f z).trace = 0 := by
    rw [← spatialLaplacian_eq_trace]
    exact hz.2.self_of_nhds
  have hNegativeTrace (z) (hz : z ∈ Metric.ball c R) :
      0 ≤ (spatialHessianMatrix (-f) z).trace := by
    have hzΩ := hΩBall (Metric.ball_subset_closedBall hz)
    rw [show -f = fun x => (-1 : ℝ) * f x by funext x; simp,
      trace_spatialHessianMatrix_const_mul ((hf z hzΩ).contDiffAt (hΩ.mem_nhds hzΩ)),
      hTrace z hzΩ, mul_zero]
  have hSub := spatial_ball_submean_of_contDiffOn (-f) hΩ hf.neg c R hR hΩBall hNegativeTrace
  have hInt : IntegrableOn f (Metric.ball c R) :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall c R) (hf.continuousOn.mono hΩBall)).mono_set
      Metric.ball_subset_closedBall
  have hCInt : IntegrableOn (fun _ : Spatial => f c) (Metric.ball c R) :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hUpper : (∫ z in Metric.ball c R, f z) ≤ ∫ _ in Metric.ball c R, f c := by
    simp only [Pi.neg_apply, integral_neg, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hSub ⊢
    linarith only [hSub]
  have hNonneg : 0 ≤ᵐ[volume.restrict (Metric.ball c R)] fun z => f z - f c := by
    refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => ?_
    exact sub_nonneg.mpr (hClosed (Metric.ball_subset_closedBall hz)).2
  have hZero : (∫ z in Metric.ball c R, (f z - f c)) = 0 := by
    rw [integral_sub hInt hCInt]
    exact le_antisymm (sub_nonpos.mpr hUpper) (sub_nonneg.mpr (integral_mono_ae hCInt hInt
      (hNonneg.mono fun z hz => sub_nonneg.mp hz)))
  have hAE : f =ᵐ[volume.restrict (Metric.ball c R)] fun _ => f c :=
    ((integral_eq_zero_iff_of_nonneg_ae hNonneg (hInt.sub hCInt)).mp hZero).mono
      fun z hz => sub_eq_zero.mp hz
  have hN : ∀ᶠ z in 𝓝 c, z ∈ Metric.ball c R := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)
  exact hN.mono
    (Measure.eqOn_open_of_ae_eq hAE Metric.isOpen_ball (hf.continuousOn.mono (Metric.ball_subset_closedBall.trans hΩBall))
      continuousOn_const)

private theorem value_eq_of_mem_closure_of_eqOn {f : Spatial → ℝ} {S : Set Spatial} {a : ℝ} {x : Spatial}
    (hX : x ∈ closure S) (hF : ContinuousAt f x) (hEq : EqOn f (fun _ => a) S) : f x = a := by
  haveI : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hX
  have hNear : ∀ᶠ z in 𝓝[S] x, z ∈ S := self_mem_nhdsWithin
  have hE : f =ᶠ[𝓝[S] x] fun _ => a := hNear.mono hEq
  exact tendsto_nhds_unique hF.continuousWithinAt (tendsto_const_nhds.congr' hE.symm)

/-- A minimum on one strict sublevel component of a harmonic field forces
constancy across the connected exterior domain. The energy need not attain
a minimum on the other components. -/
theorem eqOn_const_of_harmonicOnNhd_of_minimum_in_pathComponent
    {f : Spatial → ℝ} {Ω : Set Spatial} (hΩ : IsOpen Ω) (hConn : IsPreconnected Ω)
    (hH : InnerProductSpace.HarmonicOnNhd f Ω) {c : Spatial} (hc : c ∈ Ω) {θ : ℝ} (hθ : f c < θ)
    (hMin : ∀ z ∈ pathComponentIn (Ω ∩ {y | f y < θ}) c, f c ≤ f z) :
    EqOn f (fun _ => f c) Ω := by
  let V := Ω ∩ {y | f y < θ}
  let A := pathComponentIn V c
  have hF (z) (hz : z ∈ Ω) : ContinuousAt f z := (hH z hz).1.continuousAt
  have hV : IsOpen V := by
    exact isOpen_iff_mem_nhds.mpr fun z hz =>
      inter_mem (hΩ.mem_nhds hz.1) ((hF z hz.1).eventually (gt_mem_nhds hz.2))
  have hcV : c ∈ V := ⟨hc, hθ⟩
  have hcA : c ∈ A := mem_pathComponentIn_self hcV
  have hA : IsOpen A := hV.pathComponentIn c
  let S := A ∩ {z | f z = f c}
  have hS : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hNear : ∀ᶠ y in 𝓝 z, y ∈ A := hA.mem_nhds hz.1
    have hMinZ : IsLocalMin f z := hNear.mono fun y hy => (le_of_eq hz.2).trans (hMin y hy)
    have hConst := eventuallyEq_const_of_isLocalMin_harmonicAt hMinZ (hH z (pathComponentIn_subset hz.1).1)
    exact inter_mem (hA.mem_nhds hz.1) (hConst.mono fun y hy => hy.trans hz.2)
  have hConstantA : EqOn f (fun _ => f c) A := by
    have hSub := (isPathConnected_pathComponentIn hcV).isConnected.isPreconnected.subset_of_closure_inter_subset
      hS ⟨c, hcA, hcA, rfl⟩ (fun z hz => ⟨hz.2,
        value_eq_of_mem_closure_of_eqOn hz.1 (hF z (pathComponentIn_subset hz.2).1) (fun t ht => ht.2)⟩)
    exact fun z hz => (hSub hz).2
  have hSub : Ω ⊆ A := by
    apply hConn.subset_of_closure_inter_subset hA ⟨c, hc, hcA⟩
    intro z hz
    have hEq : f z = f c := value_eq_of_mem_closure_of_eqOn hz.1 (hF z hz.2) hConstantA
    have hzV : z ∈ V := ⟨hz.2, hEq.trans_lt hθ⟩
    have hzB : z ∈ pathComponentIn V z := mem_pathComponentIn_self hzV
    obtain ⟨w, hwB, hwA⟩ := mem_closure_iff_nhds.mp hz.1 _ ((hV.pathComponentIn z).mem_nhds hzB)
    exact (show JoinedIn V c w from hwA).trans (show JoinedIn V z w from hwB).symm
  exact hConstantA.mono hSub

/-- A harmonic limit of compact parameter deformations of a minimizing
sequence must be constant when the deformations stay in the geometric
domain. Uniform convergence on compact paths transfers the component
lower bound to the limiting field. -/
theorem eqOn_const_of_harmonic_limit_of_component_lowerBound
    {X : Type*} [TopologicalSpace X] (E : X → ℝ) (G : Set X) (x₀ : X) {θ s : ℝ}
    {Ω : Set Spatial} (hΩ : IsOpen Ω) (hConn : IsPreconnected Ω) (h0 : (0 : Spatial) ∈ Ω)
    (f : Spatial → ℝ) (hH : InnerProductSpace.HarmonicOnNhd f Ω) (hFs : f 0 = s) (hsθ : s < θ)
    (Γ : ℕ → Spatial → X) (hΓ : ∀ n, ContinuousOn (Γ n) Ω) :
    let U := G ∩ {x | E x < θ}
    (∀ n, Γ n 0 ∈ pathComponentIn U x₀) →
    (∀ x ∈ pathComponentIn U x₀, s ≤ E x) →
    (∀ K ⊆ Ω, IsCompact K → ∀ᶠ n in atTop, MapsTo (Γ n) K G) →
    (∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn (fun n => E ∘ Γ n) f atTop K) →
    EqOn f (fun _ => s) Ω := by
  intro U hSource hLow hGeo hUniform
  rw [← hFs]
  refine eqOn_const_of_harmonicOnNhd_of_minimum_in_pathComponent hΩ hConn hH h0 (by rwa [hFs]) ?_
  intro y hy
  let V := Ω ∩ {y | f y < θ}
  have hJoined : JoinedIn V 0 y := hy
  let P := hJoined.somePath
  let K := range P
  have hKJoined : JoinedIn K 0 y := ⟨P, fun t => mem_range_self t⟩
  have hK : IsCompact K := isCompact_range P.continuous
  have hKV : K ⊆ V := range_subset_iff.mpr hJoined.somePath_mem
  have hKΩ : K ⊆ Ω := hKV.trans inter_subset_left
  have hOn : ContinuousOn f Ω := fun z hz => (hH z hz).1.continuousAt.continuousWithinAt
  obtain ⟨z, hzK, hMax⟩ := hK.exists_isMaxOn (range_nonempty _) (hOn.mono hKΩ)
  have hU := hUniform K hKΩ hK
  have hStrict : ∀ᶠ n in atTop, ∀ w ∈ K, E (Γ n w) < θ :=
    hU.eventually_forall_lt (hKV hzK).2 hMax
  have hLowSeq : ∀ᶠ n in atTop, s ≤ E (Γ n y) := by
    filter_upwards [hStrict, hGeo K hKΩ hK] with n hn hGn
    have hPath : JoinedIn U (Γ n 0) (Γ n y) := by
      apply (hKJoined.map_continuousOn ((hΓ n).mono hKΩ)).mono
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hGn hz, hn z hz⟩
    exact hLow (Γ n y) ((show JoinedIn U x₀ (Γ n 0) from hSource n).trans hPath)
  have hyK : y ∈ K := ⟨1, P.target⟩
  rw [hFs]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (hU.tendsto_at hyK) hLowSeq

end Isomerization
