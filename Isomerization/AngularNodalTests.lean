import Isomerization.AngularCutoffScalar
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Real

open Set Filter
open scoped NNReal Topology

noncomputable section
namespace Isomerization

variable {Y : Type*} [TopologicalSpace Y]

/-- Clip one positive path component and extend the clipped function by zero. -/
def nodalClip (u : Y → ℝ) (a : Y) (ε : ℝ) : Y → ℝ :=
  (pathComponentIn {y | 0 < u y} a).indicator (eigenfunctionClip ε u)

/-- The quotient test has zero value outside the chosen component. -/
def nodalPiconeTest (u p : Y → ℝ) (a : Y) (ε : ℝ) (x : Y) : ℝ :=
  nodalClip u a ε x ^ 2 / p x

/-- Extend the directional derivative of the clipped test by zero. -/
def nodalClipDerivative (u du : Y → ℝ) (a : Y) (ε : ℝ) : Y → ℝ :=
  (pathComponentIn {y | 0 < u y} a).indicator (eigenfunctionClipGradient ε u du)

/-- Extend the directional derivative of the quotient test by zero. -/
def nodalPiconeDerivative (u p du dp : Y → ℝ) (a : Y) (ε : ℝ) : Y → ℝ :=
  (pathComponentIn {y | 0 < u y} a).indicator (piconeTestGradient ε u p du dp)

theorem nodalClip_eq_zero_off_cutoff {u : Y → ℝ} {a x : Y} {ε : ℝ}
    (hx : x ∉ pathComponentIn {y | 0 < u y} a ∩ {y | ε ≤ u y}) :
    nodalClip u a ε x = 0 := by
  by_cases hc : x ∈ pathComponentIn {y | 0 < u y} a
  · rw [nodalClip, indicator_of_mem hc, eigenfunctionClip, max_eq_right]
    exact sub_nonpos.mpr (le_of_not_ge fun h => hx ⟨hc, h⟩)
  · exact indicator_of_notMem hc _

theorem abs_nodalClip_le {u : Y → ℝ} (a : Y) {ε : ℝ} (hε : 0 ≤ ε) (x : Y) :
    |nodalClip u a ε x| ≤ |u x| := by
  by_cases hx : x ∈ pathComponentIn {y | 0 < u y} a
  · rw [nodalClip, indicator_of_mem hx, eigenfunctionClip, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (sub_le_self _ hε) (le_abs_self _)) (abs_nonneg _)
  · rw [nodalClip, indicator_of_notMem hx, abs_zero]
    exact abs_nonneg _

private theorem nodalClip_guarded {u p : Y → ℝ} {a : Y} {ε δ : ℝ}
    (hGuard : ∀ x ∈ pathComponentIn {y | 0 < u y} a ∩ {y | ε ≤ u y}, δ ≤ p x) (x : Y) :
    nodalPiconeTest u p a ε x = nodalClip u a ε x ^ 2 / max (p x) δ := by
  by_cases hx : x ∈ pathComponentIn {y | 0 < u y} a ∩ {y | ε ≤ u y}
  · rw [nodalPiconeTest, max_eq_left (hGuard x hx)]
  · rw [nodalPiconeTest, nodalClip_eq_zero_off_cutoff hx, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, zero_div]

section Topology

variable [LocPathConnectedSpace Y] [CompactSpace Y] [T2Space Y]
    {u p du dp : Y → ℝ} {a x : Y} {ε : ℝ}

omit [CompactSpace Y] [T2Space Y] in
private theorem eventuallyEq_nodalClip_of_mem (hu : Continuous u)
    (hx : x ∈ pathComponentIn {y | 0 < u y} a) :
    nodalClip u a ε =ᶠ[𝓝 x] eigenfunctionClip ε u := by
  have H : ∀ᶠ y in 𝓝 x, y ∈ pathComponentIn {z | 0 < u z} a :=
    ((isOpen_lt continuous_const hu).pathComponentIn a).mem_nhds hx
  exact H.mono (fun y hy => indicator_of_mem hy _)

private theorem eventuallyEq_nodalClip_zero (hu : Continuous u) (hε : 0 < ε)
    (hx : x ∉ pathComponentIn {y | 0 < u y} a ∩ {y | ε ≤ u y}) :
    nodalClip u a ε =ᶠ[𝓝 x] fun _ => 0 := by
  have H : ∀ᶠ y in 𝓝 x, y ∉ pathComponentIn {z | 0 < u z} a ∩ {z | ε ≤ u z} :=
    (isCompact_nodalComponent_cutoff hu a hε).isClosed.isOpen_compl.mem_nhds hx
  exact H.mono (fun _ hy => nodalClip_eq_zero_off_cutoff hy)

theorem continuous_nodalClip (hu : Continuous u) (hε : 0 < ε) :
    Continuous (nodalClip u a ε) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ pathComponentIn {x | 0 < u x} a
  · exact ((hu.sub continuous_const).max continuous_const).continuousAt.congr_of_eventuallyEq
      (eventuallyEq_nodalClip_of_mem hu hy)
  · exact continuousAt_const.congr_of_eventuallyEq
      (eventuallyEq_nodalClip_zero hu hε (fun h => hy h.1))

theorem continuous_nodalPiconeTest (hu : Continuous u) (hp : Continuous p) (hε : 0 < ε)
    (hPos : ∀ y ∈ pathComponentIn {z | 0 < u z} a, 0 < p y) :
    Continuous (nodalPiconeTest u p a ε) := by
  obtain ⟨δ, hδ, hGuard⟩ := exists_pos_reference_bound_on_nodalComponent_cutoff hu hp a hPos hε
  have hEq : nodalPiconeTest u p a ε = fun y => nodalClip u a ε y ^ 2 / max (p y) δ :=
    funext (nodalClip_guarded hGuard)
  rw [hEq]
  exact ((continuous_nodalClip hu hε).pow 2).div (hp.max continuous_const)
    (fun y => (hδ.trans_le (le_max_right (p y) δ)).ne')

/-- Away from the clipping level, the zero-extended test differentiates
along any continuous curve through the base point. -/
theorem hasDerivAt_nodalClip (hu : Continuous u) (hε : 0 < ε)
    {γ : ℝ → Y} (hγ : Continuous γ) (hγ₀ : γ 0 = x) (hLevel : u x ≠ ε)
    (hDu : HasDerivAt (fun t => u (γ t)) (du x) 0) :
    HasDerivAt (fun t => nodalClip u a ε (γ t)) (nodalClipDerivative u du a ε x) 0 := by
  have hΓ : Tendsto γ (𝓝 0) (𝓝 x) := hγ₀ ▸ hγ.continuousAt
  by_cases hx : x ∈ pathComponentIn {y | 0 < u y} a
  · rw [nodalClipDerivative, indicator_of_mem hx]
    have hD := hasDerivAt_eigenfunctionClip hDu (by simpa only [hγ₀] using hLevel)
    have hE := (eventuallyEq_nodalClip_of_mem (ε := ε) hu hx).comp_tendsto hΓ
    have hD' : HasDerivAt (fun t => eigenfunctionClip ε u (γ t))
        (eigenfunctionClipGradient ε u du x) 0 := by
      simpa only [eigenfunctionClipGradient, hγ₀, eigenfunctionClip] using hD
    exact hD'.congr_of_eventuallyEq hE
  · rw [nodalClipDerivative, indicator_of_notMem hx]
    exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      ((eventuallyEq_nodalClip_zero hu hε (fun h => hx h.1)).comp_tendsto hΓ)

/-- The Picone test uses the original denominator where its clip is
nonzero, and the derivative vanishes on the other components. -/
theorem hasDerivAt_nodalPiconeTest (hu : Continuous u) (hε : 0 < ε)
    (hPos : ∀ y ∈ pathComponentIn {z | 0 < u z} a, 0 < p y)
    {γ : ℝ → Y} (hγ : Continuous γ) (hγ₀ : γ 0 = x) (hLevel : u x ≠ ε)
    (hDu : HasDerivAt (fun t => u (γ t)) (du x) 0)
    (hDp : HasDerivAt (fun t => p (γ t)) (dp x) 0) :
    HasDerivAt (fun t => nodalPiconeTest u p a ε (γ t)) (nodalPiconeDerivative u p du dp a ε x) 0 := by
  have hΓ : Tendsto γ (𝓝 0) (𝓝 x) := hγ₀ ▸ hγ.continuousAt
  by_cases hx : x ∈ pathComponentIn {y | 0 < u y} a
  · rw [nodalPiconeDerivative, indicator_of_mem hx]
    have hD := hasDerivAt_piconeTest hDu hDp
      (by simpa only [hγ₀] using (hPos x hx).ne') (by simpa only [hγ₀] using hLevel)
    have hE : (fun t => nodalPiconeTest u p a ε (γ t)) =ᶠ[𝓝 0]
        fun t => eigenfunctionClip ε u (γ t) ^ 2 / p (γ t) := by
      filter_upwards [(eventuallyEq_nodalClip_of_mem (ε := ε) hu hx).comp_tendsto hΓ] with t ht
      change nodalClip u a ε (γ t) = eigenfunctionClip ε u (γ t) at ht
      rw [nodalPiconeTest, ht]
    have hD' : HasDerivAt (fun t => eigenfunctionClip ε u (γ t) ^ 2 / p (γ t))
        (piconeTestGradient ε u p du dp x) 0 := by
      simpa only [piconeTestGradient, eigenfunctionClipGradient, eigenfunctionClip, hγ₀, smul_eq_mul]
        using hD
    exact hD'.congr_of_eventuallyEq hE
  · rw [nodalPiconeDerivative, indicator_of_notMem hx]
    refine (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(eventuallyEq_nodalClip_zero (ε := ε) hu hε (fun h => hx h.1)).comp_tendsto hΓ]
      with t ht
    change nodalClip u a ε (γ t) = 0 at ht
    simp [nodalPiconeTest, ht]

end Topology

section Measurability

variable [LocPathConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {u p du dp : Y → ℝ} {a : Y} {ε : ℝ}

omit [TopologicalSpace Y] [LocPathConnectedSpace Y] [BorelSpace Y] in
private theorem measurable_eigenfunctionClipGradient_real (hu : Measurable u)
    (hDu : Measurable du) : Measurable (eigenfunctionClipGradient ε u du) := by
  exact Measurable.ite (measurableSet_lt measurable_const hu) hDu measurable_const

theorem measurable_nodalClipDerivative (hu : Continuous u) (hDu : Measurable du) :
    Measurable (nodalClipDerivative u du a ε) :=
  (measurable_eigenfunctionClipGradient_real hu.measurable hDu).indicator
    ((isOpen_lt continuous_const hu).pathComponentIn a).measurableSet

theorem measurable_nodalPiconeDerivative (hu : Continuous u) (hp : Measurable p)
    (hDu : Measurable du) (hDp : Measurable dp) : Measurable (nodalPiconeDerivative u p du dp a ε) := by
  have hClip : Measurable (eigenfunctionClip ε u) :=
    (hu.measurable.sub measurable_const).max measurable_const
  have hGrad := measurable_eigenfunctionClipGradient_real (ε := ε) hu.measurable hDu
  have h : Measurable (piconeTestGradient ε u p du dp) := by
    change Measurable (fun x =>
      (2 * eigenfunctionClip ε u x / p x) * eigenfunctionClipGradient ε u du x -
        (eigenfunctionClip ε u x ^ 2 / p x ^ 2) * dp x)
    exact (((measurable_const.mul hClip).div hp).mul hGrad).sub
      (((hClip.pow_const 2).div (hp.pow_const 2)).mul hDp)
  exact h.indicator ((isOpen_lt continuous_const hu).pathComponentIn a).measurableSet

end Measurability

private theorem exists_nonpos_on_uIcc_of_crossing_component {u : Y → ℝ} {a : Y}
    {γ : ℝ → Y} (hγ : Continuous γ) {s t : ℝ}
    (hs : γ s ∈ pathComponentIn {y | 0 < u y} a)
    (ht : γ t ∉ pathComponentIn {y | 0 < u y} a) :
    ∃ r ∈ uIcc s t, u (γ r) ≤ 0 := by
  by_contra! h
  have hI : IsPathConnected (uIcc s t) :=
    (convex_uIcc (𝕜 := ℝ) (β := ℝ) s t).isPathConnected ⟨s, left_mem_uIcc⟩
  have hJoin := (hI.image hγ).joinedIn (γ s) ⟨s, left_mem_uIcc, rfl⟩
    (γ t) ⟨t, right_mem_uIcc, rfl⟩
  apply ht
  refine (show JoinedIn {y | 0 < u y} a (γ s) from hs).trans (hJoin.mono ?_)
  rintro _ ⟨r, hr, rfl⟩
  exact h r hr

/-- Extending the clip by zero preserves the raw orbital Lipschitz constant.
A curve that exits the component crosses a nonpositive level before its
second endpoint. -/
theorem lipschitzWith_nodalClip {u : Y → ℝ} (a : Y) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : ℝ → Y} (hγ : Continuous γ) {Ku : ℝ≥0}
    (hU : LipschitzWith Ku (fun t => u (γ t))) :
    LipschitzWith Ku (fun t => nodalClip u a ε (γ t)) := by
  have hClip : LipschitzWith Ku (fun t => eigenfunctionClip ε u (γ t)) := by
    simpa only [eigenfunctionClip, add_zero] using
      (hU.sub (LipschitzWith.const ε)).max_const 0
  let C := pathComponentIn {y | 0 < u y} a
  have hCross (s t : ℝ) (hs : γ s ∈ C) (ht : γ t ∉ C) :
      dist (nodalClip u a ε (γ s)) (nodalClip u a ε (γ t)) ≤ (Ku : ℝ) * dist s t := by
    obtain ⟨r, hr, hr₀⟩ := exists_nonpos_on_uIcc_of_crossing_component hγ hs ht
    have hrCut : eigenfunctionClip ε u (γ r) = 0 :=
      max_eq_right (sub_nonpos.mpr (hr₀.trans hε))
    rw [nodalClip, indicator_of_mem hs, indicator_of_notMem ht, ← hrCut]
    exact (hClip.dist_le_mul s r).trans
      (mul_le_mul_of_nonneg_left (Real.dist_left_le_of_mem_uIcc hr) Ku.coe_nonneg)
  apply LipschitzWith.of_dist_le_mul
  intro s t
  by_cases hs : γ s ∈ C
  · by_cases ht : γ t ∈ C
    · rw [nodalClip, indicator_of_mem hs, indicator_of_mem ht]
      exact hClip.dist_le_mul s t
    · exact hCross s t hs ht
  · by_cases ht : γ t ∈ C
    · rw [dist_comm (nodalClip u a ε (γ s)), dist_comm s t]
      exact hCross t s ht hs
    · rw [nodalClip, indicator_of_notMem hs, indicator_of_notMem ht, dist_self]
      positivity

/-- Bounded real functions retain explicit Lipschitz control under
multiplication. This also applies to the product in the Haar test. -/
theorem lipschitzWith_mul_of_abs_le {f g : ℝ → ℝ} {Kf Kg Bf Bg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hBf : ∀ t, |f t| ≤ Bf) (hBg : ∀ t, |g t| ≤ Bg) :
    LipschitzWith (Bf * Kg + Bg * Kf) (fun t => f t * g t) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq, show f s * g s - f t * g t =
     f s * (g s - g t) + g t * (f s - f t) by ring]
  have hs := hf.dist_le_mul s t
  have ht := hg.dist_le_mul s t
  rw [Real.dist_eq (f s)] at hs
  rw [Real.dist_eq (g s)] at ht
  calc
    _ ≤ |f s * (g s - g t)| + |g t * (f s - f t)| := abs_add_le _ _
    _ ≤ (Bf : ℝ) * ((Kg : ℝ) * dist s t) + (Bg : ℝ) * ((Kf : ℝ) * dist s t) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hBf s) ht (abs_nonneg _) Bf.coe_nonneg)
        (mul_le_mul (hBg t) hs (abs_nonneg _) Bg.coe_nonneg)
    _ = _ := by push_cast; ring

private theorem lipschitzWith_inv_of_pos_lower {p : ℝ → ℝ} {Kp δ : ℝ≥0}
    (hδ : 0 < δ) (hp : LipschitzWith Kp p) (hLower : ∀ t, (δ : ℝ) ≤ p t) :
    LipschitzWith (Kp / δ ^ 2) (fun t => (p t)⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have δpos : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hs : 0 < p s := δpos.trans_le (hLower s)
  have ht : 0 < p t := δpos.trans_le (hLower t)
  rw [Real.dist_eq, inv_sub_inv hs.ne' ht.ne', abs_div, abs_of_pos (mul_pos hs ht)]
  calc
    _ ≤ |p t - p s| / (δ : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos δpos)
      rw [pow_two]
      exact mul_le_mul (hLower s) (hLower t) δ.coe_nonneg hs.le
    _ ≤ ((Kp : ℝ) * dist s t) / (δ : ℝ) ^ 2 := by
      rw [← Real.dist_eq, dist_comm (p t)]
      exact div_le_div_of_nonneg_right (hp.dist_le_mul s t) (sq_nonneg _)
    _ = _ := by push_cast; ring

/-- The guarded quotient has a uniform real Lipschitz constant along
any orbital curve with uniform bounds for the two raw functions. -/
theorem lipschitzWith_nodalPiconeTest {u p : Y → ℝ} (a : Y) {ε : ℝ} (hε : 0 ≤ ε)
    {γ : ℝ → Y} (hγ : Continuous γ) {Ku Kp B δ : ℝ≥0} (hδ : 0 < δ)
    (hU : LipschitzWith Ku (fun t => u (γ t))) (hP : LipschitzWith Kp (fun t => p (γ t)))
    (hB : ∀ t, |u (γ t)| ≤ (B : ℝ))
    (hGuard : ∀ x ∈ pathComponentIn {y | 0 < u y} a ∩ {y | ε ≤ u y}, (δ : ℝ) ≤ p x) :
    LipschitzWith (B ^ 2 * (Kp / δ ^ 2) + δ⁻¹ * (B * Ku + B * Ku))
      (fun t => nodalPiconeTest u p a ε (γ t)) := by
  have hClip := lipschitzWith_nodalClip a hε hγ hU
  have hClipB (t : ℝ) : |nodalClip u a ε (γ t)| ≤ (B : ℝ) :=
    (abs_nodalClip_le a hε _).trans (hB t)
  have hMax := hP.max_const (δ : ℝ)
  have hLower (t : ℝ) : (δ : ℝ) ≤ max (p (γ t)) δ := le_max_right _ _
  have hInv := lipschitzWith_inv_of_pos_lower hδ hMax hLower
  have hInvB (t : ℝ) : |(max (p (γ t)) (δ : ℝ))⁻¹| ≤ ((δ⁻¹ : ℝ≥0) : ℝ) := by
    have δpos : 0 < (δ : ℝ) := by exact_mod_cast hδ
    rw [abs_of_pos (inv_pos.mpr (δpos.trans_le (hLower t))), NNReal.coe_inv]
    exact inv_anti₀ δpos (hLower t)
  have hSquareB (t : ℝ) :
      |nodalClip u a ε (γ t) * nodalClip u a ε (γ t)| ≤ ((B ^ 2 : ℝ≥0) : ℝ) := by
    rw [abs_mul, NNReal.coe_pow, pow_two]
    exact mul_le_mul (hClipB t) (hClipB t) (abs_nonneg _) B.coe_nonneg
  have hL := lipschitzWith_mul_of_abs_le
    (lipschitzWith_mul_of_abs_le hClip hClip hClipB hClipB) hInv hSquareB hInvB
  simpa only [pow_two, div_eq_mul_inv, nodalClip_guarded hGuard] using hL

end Isomerization
