import Isomerization.FormEmbedding
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology InnerProductSpace ContDiff

noncomputable section

namespace Isomerization

section CompactKernels

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Evaluate the inner products of a state with a continuous family of
kernels on a compact window. -/
def kernelWindow (K : C(X, H)) (u : H) : BoundedContinuousFunction X ℂ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => inner ℂ (K x) u, continuous_inner.comp (K.continuous.prodMk continuous_const)⟩

@[simp] theorem kernelWindow_apply (K : C(X, H)) (u : H) (x : X) :
    kernelWindow K u x = inner ℂ (K x) u := rfl

private theorem kernelWindow_dist_le (K : C(X, H)) (u : H) (x y : X) :
    dist (kernelWindow K u x) (kernelWindow K u y) ≤ dist (K x) (K y) * ‖u‖ := by
  rw [kernelWindow_apply, kernelWindow_apply, dist_eq_norm, dist_eq_norm, ← inner_sub_left]
  exact norm_inner_le_norm _ _

/-- At a fixed continuous kernel, bounded vectors give a relatively compact
family of functions in the uniform norm on the compact window. -/
theorem kernelWindow_isCompact_closure (K : C(X, H)) (S : Set H) {R : ℝ}
    (hR : 0 ≤ R) (hS : ∀ u ∈ S, ‖u‖ ≤ R) :
    IsCompact (closure (kernelWindow K '' S)) := by
  refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) (‖K‖ * R))
    (isCompact_closedBall _ _) _ ?_ ?_
  · rintro _ x ⟨u, hu, rfl⟩
    rw [mem_closedBall, dist_zero_right, kernelWindow_apply]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (K.norm_coe_le_norm x) (hS u hu) (norm_nonneg _) (norm_nonneg _))
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    let r := ε / (R + 1)
    have hR' : 0 < R + 1 := by linarith
    have hr : 0 < r := div_pos hε hR'
    have hx : ∀ᶠ y in 𝓝 x, K y ∈ ball (K x) r :=
      K.continuous.continuousAt (ball_mem_nhds (K x) hr)
    filter_upwards [hx] with y hy f
    obtain ⟨f, hf⟩ := f
    obtain ⟨u, hu, rfl⟩ := hf
    have hxy : dist (K x) (K y) < r := by rw [dist_comm]; exact mem_ball.mp hy
    calc
      _ ≤ dist (K x) (K y) * ‖u‖ := kernelWindow_dist_le K u x y
      _ ≤ dist (K x) (K y) * (R + 1) :=
        mul_le_mul_of_nonneg_left ((hS u hu).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg
      _ < r * (R + 1) := mul_lt_mul_of_pos_right hxy hR'
      _ = ε := div_mul_cancel₀ _ hR'.ne'

variable [MeasurableSpace X] [BorelSpace X]

/-- The same fixed-kernel family is totally bounded in local L². -/
theorem kernelWindow_toLp_totallyBounded (μ : Measure X) [IsFiniteMeasure μ]
    (K : C(X, H)) (S : Set H) {R : ℝ} (hR : 0 ≤ R) (hS : ∀ u ∈ S, ‖u‖ ≤ R) :
    TotallyBounded ((fun u => BoundedContinuousFunction.toLp 2 μ ℂ (kernelWindow K u)) '' S) := by
  have hc : TotallyBounded (kernelWindow K '' S) :=
    (kernelWindow_isCompact_closure K S hR hS).totallyBounded.subset subset_closure
  have ht := hc.image (BoundedContinuousFunction.toLp (E := ℂ) 2 μ ℂ).uniformContinuous
  simpa only [Set.image_image, Function.comp_apply] using ht

end CompactKernels

/-- A family that admits arbitrarily close uniform approximation by
totally bounded families is itself totally bounded. -/
theorem totallyBounded_of_uniform_approximation {E : Type*} [PseudoMetricSpace E] (S : Set E)
    (h : ∀ ε > 0, ∃ T : Set E, TotallyBounded T ∧ ∀ x ∈ S, ∃ y ∈ T, dist x y < ε) :
    TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨T, hT, happrox⟩ := h (ε / 2) hhalf
  obtain ⟨U, hU, hcover⟩ := Metric.totallyBounded_iff.mp hT (ε / 2) hhalf
  refine ⟨U, hU, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := happrox x hx
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
  refine mem_iUnion₂.mpr ⟨z, hz, mem_ball.mpr ?_⟩
  exact (dist_triangle x y z).trans_lt ((add_lt_add hxy (mem_ball.mp hyz)).trans_eq (add_halves ε))

/-- Uniform approximation by fixed-kernel smoothings gives total boundedness
in local L². -/
theorem totallyBounded_range_localL2_of_kernel_approximation {X H : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → Lp ℂ 2 μ) (u : ℕ → H) {R : ℝ} (hR : 0 ≤ R) (hu : ∀ n, ‖u n‖ ≤ R)
    (h : ∀ ε > 0, ∃ K : C(X, H), ∀ n, dist (f n)
        (BoundedContinuousFunction.toLp 2 μ ℂ (kernelWindow K (u n))) < ε) :
    TotallyBounded (range f) := by
  apply totallyBounded_of_uniform_approximation
  intro ε hε
  obtain ⟨K, hK⟩ := h ε hε
  let T := (fun v => BoundedContinuousFunction.toLp 2 μ ℂ (kernelWindow K v)) '' range u
  have hS (v : H) (hv : v ∈ range u) : ‖v‖ ≤ R := by
    obtain ⟨n, rfl⟩ := hv
    exact hu n
  refine ⟨T, kernelWindow_toLp_totallyBounded μ K (range u) hR hS, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨_, ⟨u n, mem_range_self n, rfl⟩, hK n⟩

theorem exists_localL2_subsequence_of_kernel_approximation {X H : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μ : Measure X) [IsFiniteMeasure μ]
    (f : ℕ → Lp ℂ 2 μ) (u : ℕ → H) {R : ℝ} (hR : 0 ≤ R) (hu : ∀ n, ‖u n‖ ≤ R)
    (h : ∀ ε > 0, ∃ K : C(X, H), ∀ n, dist (f n)
        (BoundedContinuousFunction.toLp 2 μ ℂ (kernelWindow K (u n))) < ε) :
    ∃ g : Lp ℂ 2 μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 g) := by
  have htot := totallyBounded_range_localL2_of_kernel_approximation μ f u hR hu h
  have hcomp : IsCompact (closure (range f)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htot.closure, isClosed_closure.isComplete⟩
  obtain ⟨g, _, φ, hφ, hfg⟩ := hcomp.isSeqCompact (fun n => subset_closure (mem_range_self n))
  exact ⟨g, φ, hφ, hfg⟩

section TranslatedKernels

variable {n : ℕ}

private theorem memLp_translatedKernel {η : Positions n → ℂ} (hη : Continuous η)
    (hηc : HasCompactSupport η) (x : Positions n) :
    MemLp (fun y => η (y + -x)) 2 volume :=
  (hη.comp (continuous_id.add continuous_const)).memLp_of_hasCompactSupport
    (hηc.comp_homeomorph (Homeomorph.addRight (-x)))

/-- The L² row of a translated smooth compactly supported kernel. -/
def translatedKernelL2 (η : Positions n → ℂ) (hη : Continuous η)
    (hηc : HasCompactSupport η) (x : Positions n) : SpinorL2 n :=
  (memLp_translatedKernel hη hηc x).toLp (fun y => η (y + -x))

theorem translatedKernelL2_ae (η : Positions n → ℂ) (hη : Continuous η)
    (hηc : HasCompactSupport η) (x : Positions n) :
    (translatedKernelL2 η hη hηc x : Positions n → ℂ) =ᵐ[volume] fun y => η (y + -x) :=
  (memLp_translatedKernel hη hηc x).coeFn_toLp

private theorem local_norm_toLp_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (h : MemLp f 2 μ) :
    ‖h.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, h.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  have hn : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  norm_num only [ENNReal.toReal_ofNat, one_div, ENNReal.toReal_ofReal, Real.rpow_nonneg hn]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
  norm_num [Real.rpow_two]

private theorem translatedKernelL2_dist_sq (η : Positions n → ℂ) (hη : Continuous η)
    (hηc : HasCompactSupport η) (x z : Positions n) :
    dist (translatedKernelL2 η hη hηc x) (translatedKernelL2 η hη hηc z) ^ 2 =
      ∫ y, ‖η (y + (z - x)) - η y‖ ^ 2 := by
  rw [dist_eq_norm, translatedKernelL2, translatedKernelL2, ← MemLp.toLp_sub,
    local_norm_toLp_two_sq]
  let g (y : Positions n) := ‖η (y + (z - x)) - η y‖ ^ 2
  calc
    _ = ∫ y, g (y + -z) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change ‖η (y + -x) - η (y + -z)‖ ^ 2 =
          ‖η ((y + -z) + (z - x)) - η (y + -z)‖ ^ 2
        rw [show (y + -z) + (z - x) = y + -x by abel]
    _ = _ := integral_add_right_eq_self g (-z)

/-- A quadratic L² translation estimate yields continuity of the L² kernel
as its center varies. -/
theorem continuous_translatedKernelL2_of_estimate (η : Positions n → ℂ) (hη : Continuous η)
    (hηc : HasCompactSupport η) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, (∫ y, ‖η (y + v) - η y‖ ^ 2) ≤ C * ‖v‖ ^ 2) :
    Continuous (translatedKernelL2 η hη hηc) := by
  let D := Real.sqrt C
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  apply (show LipschitzWith D.toNNReal (translatedKernelL2 η hη hηc) from ?_).continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x z
  rw [Real.coe_toNNReal _ hD]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg hD dist_nonneg)).mp
  rw [translatedKernelL2_dist_sq, mul_pow, show D ^ 2 = C from Real.sq_sqrt hC, dist_comm x z,
    dist_eq_norm z x]
  exact h (z - x)

end TranslatedKernels

section RealMollifiers

variable {n : ℕ}

/-- Embed a continuous compactly supported scalar state in the physical L² space. -/
def compactFunctionL2 (f : Positions n → ℂ) (hf : Continuous f)
    (hfc : HasCompactSupport f) : SpinorL2 n :=
  (hf.memLp_of_hasCompactSupport hfc).toLp f

theorem compactFunctionL2_ae (f : Positions n → ℂ) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    (compactFunctionL2 f hf hfc : Positions n → ℂ) =ᵐ[volume] f :=
  (hf.memLp_of_hasCompactSupport hfc).coeFn_toLp

theorem compactFunctionL2_norm_sq (f : Positions n → ℂ) (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ‖compactFunctionL2 f hf hfc‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  unfold compactFunctionL2
  exact local_norm_toLp_two_sq (hf.memLp_of_hasCompactSupport hfc)

def realTranslatedKernelL2 (η : Positions n → ℝ) (hη : Continuous η)
    (hηc : HasCompactSupport η) (x : Positions n) : SpinorL2 n :=
  translatedKernelL2 (fun y => (η y : ℂ)) (Complex.continuous_ofReal.comp hη)
    (hηc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero) x

theorem continuous_realTranslatedKernelL2_of_estimate (η : Positions n → ℝ) (hη : Continuous η)
    (hηc : HasCompactSupport η) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v, (∫ y, ‖(η (y + v) : ℂ) - (η y : ℂ)‖ ^ 2) ≤ C * ‖v‖ ^ 2) :
    Continuous (realTranslatedKernelL2 η hη hηc) := by
  unfold realTranslatedKernelL2
  exact continuous_translatedKernelL2_of_estimate (fun y => (η y : ℂ))
    (Complex.continuous_ofReal.comp hη)
    (hηc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero) hC h

/-- Convolution with a real compactly supported kernel in translation coordinates. -/
def mollifyWith (η : Positions n → ℝ) (f : Positions n → ℂ) (x : Positions n) : ℂ :=
  ∫ v, (η v : ℂ) * f (x + v)

theorem inner_realTranslatedKernelL2 (η : Positions n → ℝ) (hη : Continuous η)
    (hηc : HasCompactSupport η) (f : Positions n → ℂ) (hf : Continuous f)
    (hfc : HasCompactSupport f) (x : Positions n) :
    inner ℂ (realTranslatedKernelL2 η hη hηc x) (compactFunctionL2 f hf hfc) =
      mollifyWith η f x := by
  have hηae : (realTranslatedKernelL2 η hη hηc x : Positions n → ℂ) =ᵐ[volume]
      fun y => (η (y + -x) : ℂ) :=
    translatedKernelL2_ae _ _ _ _
  rw [MeasureTheory.L2.inner_def]
  let g (v : Positions n) := (η v : ℂ) * f (x + v)
  calc
    _ = ∫ y, (η (y + -x) : ℂ) * f y := by
      apply integral_congr_ae
      filter_upwards [hηae, compactFunctionL2_ae f hf hfc] with y hy hfy
      change inner ℂ ((realTranslatedKernelL2 η hη hηc x : Positions n → ℂ) y)
        ((compactFunctionL2 f hf hfc : Positions n → ℂ) y) = _
      rw [hy, hfy, RCLike.inner_apply', Complex.conj_ofReal]
    _ = ∫ y, g (y + -x) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        change (η (y + -x) : ℂ) * f y = (η (y + -x) : ℂ) * f (x + (y + -x))
        rw [show x + (y + -x) = y by abel]
    _ = _ := integral_add_right_eq_self g (-x)

theorem continuous_mollifyWith (η : Positions n → ℝ) (hη : Continuous η)
    (hηc : HasCompactSupport η) (hrow : Continuous (realTranslatedKernelL2 η hη hηc))
    (f : Positions n → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (mollifyWith η f) := by
  rw [← funext (inner_realTranslatedKernelL2 η hη hηc f hf hfc)]
  exact continuous_inner.comp (hrow.prodMk continuous_const)

/-- Lebesgue measure on the subtype representing a local spatial window. -/
def localWindowVolume (K : Set (Positions n)) : Measure K :=
  (volume : Measure (Positions n)).comap ((↑) : K → Positions n)

theorem localWindowVolume_isFinite {K : Set (Positions n)} (hK : IsCompact K) :
    IsFiniteMeasure (localWindowVolume K) := by
  constructor
  rw [localWindowVolume, comap_subtype_coe_apply hK.isClosed.measurableSet,
    Set.image_univ, Subtype.range_coe]
  exact hK.measure_lt_top

def localWindowL2 {K : Set (Positions n)} (hK : IsCompact K)
    (f : Positions n → ℂ) (hf : Continuous f) : Lp ℂ 2 (localWindowVolume K) := by
  letI := isCompact_iff_compactSpace.mp hK
  letI := localWindowVolume_isFinite hK
  exact ContinuousMap.toLp 2 (localWindowVolume K) ℂ
    ⟨fun x : K => f x, hf.comp continuous_subtype_val⟩

theorem localWindowL2_ae {K : Set (Positions n)} (hK : IsCompact K)
    (f : Positions n → ℂ) (hf : Continuous f) :
    (localWindowL2 hK f hf : K → ℂ) =ᵐ[localWindowVolume K] fun x => f x := by
  letI := isCompact_iff_compactSpace.mp hK
  letI := localWindowVolume_isFinite hK
  exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (μ := localWindowVolume K)
    ⟨fun x : K => f x, hf.comp continuous_subtype_val⟩

def realMollifierWindow (K : Set (Positions n)) (η : Positions n → ℝ)
    (hη : Continuous η) (hηc : HasCompactSupport η)
    (hrow : Continuous (realTranslatedKernelL2 η hη hηc)) : C(K, SpinorL2 n) :=
  ⟨fun x : K => realTranslatedKernelL2 η hη hηc x, hrow.comp continuous_subtype_val⟩

def localWindowKernelL2 {K : Set (Positions n)} (hK : IsCompact K)
    (W : C(K, SpinorL2 n)) (u : SpinorL2 n) : Lp ℂ 2 (localWindowVolume K) := by
  letI := isCompact_iff_compactSpace.mp hK
  letI := localWindowVolume_isFinite hK
  exact BoundedContinuousFunction.toLp 2 (localWindowVolume K) ℂ (kernelWindow W u)

theorem localWindowKernelL2_ae {K : Set (Positions n)} (hK : IsCompact K)
    (W : C(K, SpinorL2 n)) (u : SpinorL2 n) :
    (localWindowKernelL2 hK W u : K → ℂ) =ᵐ[localWindowVolume K] fun x => inner ℂ (W x) u := by
  letI := isCompact_iff_compactSpace.mp hK
  letI := localWindowVolume_isFinite hK
  exact BoundedContinuousFunction.coeFn_toLp 2 (localWindowVolume K) ℂ (kernelWindow W u)

theorem localWindowL2_mollify_eq {K : Set (Positions n)} (hK : IsCompact K)
    (η : Positions n → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hrow : Continuous (realTranslatedKernelL2 η hη hηc))
    (f : Positions n → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    localWindowL2 hK (mollifyWith η f) (continuous_mollifyWith η hη hηc hrow f hf hfc) =
      localWindowKernelL2 hK (realMollifierWindow K η hη hηc hrow) (compactFunctionL2 f hf hfc) := by
  apply Lp.ext
  filter_upwards [localWindowL2_ae hK (mollifyWith η f)
    (continuous_mollifyWith η hη hηc hrow f hf hfc),
    localWindowKernelL2_ae hK (realMollifierWindow K η hη hηc hrow) (compactFunctionL2 f hf hfc)]
      with x hx hx'
  rw [hx, hx']
  exact (inner_realTranslatedKernelL2 η hη hηc f hf hfc x).symm

private theorem local_norm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  let h := Lp.memLp u
  exact (congrArg (fun v : Lp ℂ 2 μ => ‖v‖ ^ 2) (Lp.toLp_coeFn u h).symm).trans
    (local_norm_toLp_two_sq h)

/-- Restriction to a compact window cannot increase the global squared L² error. -/
theorem localWindowL2_dist_sq_le_integral {K : Set (Positions n)} (hK : IsCompact K)
    {f g : Positions n → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : Integrable (fun x => ‖f x - g x‖ ^ 2)) :
    dist (localWindowL2 hK f hf) (localWindowL2 hK g hg) ^ 2 ≤
      ∫ x, ‖f x - g x‖ ^ 2 := by
  let u := localWindowL2 hK f hf
  let v := localWindowL2 hK g hg
  change dist u v ^ 2 ≤ _
  rw [dist_eq_norm, local_norm_sq_Lp]
  calc
    _ = ∫ x : K, ‖f x - g x‖ ^ 2 ∂(localWindowVolume K) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u v, localWindowL2_ae hK f hf, localWindowL2_ae hK g hg] with x hx hx₁ hx₂
      change ‖((u - v : Lp ℂ 2 (localWindowVolume K)) : K → ℂ) x‖ ^ 2 = _
      rw [hx]
      change ‖(u : K → ℂ) x - (v : K → ℂ) x‖ ^ 2 = _
      rw [show (u : K → ℂ) x = f x from hx₁, show (v : K → ℂ) x = g x from hx₂]
    _ = ∫ x in K, ‖f x - g x‖ ^ 2 :=
      integral_subtype_comap hK.isClosed.measurableSet (fun x => ‖f x - g x‖ ^ 2)
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun x => sq_nonneg (‖f x - g x‖)) h

/-- Uniform convolution approximation makes an L²-bounded sequence totally
bounded on each compact window. -/
theorem totallyBounded_range_localWindowL2_of_mollification {K : Set (Positions n)}
    (hK : IsCompact K) (f : ℕ → Positions n → ℂ) (hf : ∀ j, Continuous (f j))
    (hfc : ∀ j, HasCompactSupport (f j)) {R : ℝ} (hR : 0 ≤ R)
    (hBound : ∀ j, ‖compactFunctionL2 (f j) (hf j) (hfc j)‖ ≤ R)
    (hApprox : ∀ ε > 0, ∃ (η : Positions n → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η),
      Continuous (realTranslatedKernelL2 η hη hηc) ∧ ∀ j,
        Integrable (fun x => ‖f j x - mollifyWith η (f j) x‖ ^ 2) ∧
          (∫ x, ‖f j x - mollifyWith η (f j) x‖ ^ 2) < ε ^ 2) :
    TotallyBounded (range fun j => localWindowL2 hK (f j) (hf j)) := by
  letI := isCompact_iff_compactSpace.mp hK
  letI := localWindowVolume_isFinite hK
  refine totallyBounded_range_localL2_of_kernel_approximation (localWindowVolume K)
    (fun j => localWindowL2 hK (f j) (hf j))
    (fun j => compactFunctionL2 (f j) (hf j) (hfc j)) hR hBound ?_
  intro ε hε
  obtain ⟨η, hη, hηc, hrow, hApp⟩ := hApprox ε hε
  let W := realMollifierWindow K η hη hηc hrow
  refine ⟨W, fun j => ?_⟩
  change dist (localWindowL2 hK (f j) (hf j))
    (localWindowKernelL2 hK (realMollifierWindow K η hη hηc hrow)
      (compactFunctionL2 (f j) (hf j) (hfc j))) < ε
  rw [← localWindowL2_mollify_eq hK η hη hηc hrow (f j) (hf j) (hfc j)]
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp
    ((localWindowL2_dist_sq_le_integral hK (hf j)
        (continuous_mollifyWith η hη hηc hrow (f j) (hf j) (hfc j)) (hApp j).1).trans_lt
      (hApp j).2)

/-- The local total boundedness statement in the ambient restricted L² space. -/
theorem totallyBounded_range_restrictL2_of_mollification {K : Set (Positions n)}
    (hK : IsCompact K) (f : ℕ → Positions n → ℂ) (hf : ∀ j, Continuous (f j))
    (hfc : ∀ j, HasCompactSupport (f j)) (hMem : ∀ j, MemLp (f j) 2 volume)
    {R : ℝ} (hR : 0 ≤ R) (hBound : ∀ j, ‖(hMem j).toLp (f j)‖ ≤ R)
    (hApprox : ∀ ε > 0, ∃ (η : Positions n → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η),
      Continuous (realTranslatedKernelL2 η hη hηc) ∧ ∀ j,
        Integrable (fun x => ‖f j x - mollifyWith η (f j) x‖ ^ 2) ∧
          (∫ x, ‖f j x - mollifyWith η (f j) x‖ ^ 2) < ε ^ 2) :
    TotallyBounded (range fun j => ((hMem j).restrict K).toLp (f j)) := by
  let q (j : ℕ) : Lp ℂ 2 ((volume : Measure (Positions n)).restrict K) :=
    ((hMem j).restrict K).toLp (f j)
  have hμ : MeasurePreserving ((↑) : K → Positions n) (localWindowVolume K)
      ((volume : Measure (Positions n)).restrict K) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe hK.isClosed.measurableSet _⟩
  let F := Lp.compMeasurePreserving (E := ℂ) (p := 2) ((↑) : K → Positions n) hμ
  have hF : Isometry F := Lp.isometry_compMeasurePreserving hμ
  have heq : F ∘ q = fun j => localWindowL2 hK (f j) (hf j) := by
    funext j
    change F (((hMem j).restrict K).toLp (f j)) = localWindowL2 hK (f j) (hf j)
    unfold F
    rw [Lp.toLp_compMeasurePreserving ((hMem j).restrict K) hμ]
    apply Lp.ext
    exact (((hMem j).restrict K).comp_measurePreserving hμ).coeFn_toLp.trans
      (localWindowL2_ae hK (f j) (hf j)).symm
  change TotallyBounded (range q)
  rw [← totallyBounded_image_iff hF.isUniformInducing, ← Set.range_comp, heq]
  exact totallyBounded_range_localWindowL2_of_mollification hK f hf hfc hR hBound hApprox

end RealMollifiers

end Isomerization
