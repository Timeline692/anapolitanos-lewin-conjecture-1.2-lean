import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.Compact

namespace Isomerization

open Filter Set
open scoped BigOperators TensorProduct Topology

/-- A strict negative angular path has a uniform negative margin. -/
theorem negativeMarginOnPath {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) {H : X → ℝ} (hH : Continuous H)
    (hneg : ∀ t, H (p t) < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, H (p t) ≤ -δ := by
  have hcomp : IsCompact (range (p : unitInterval → X)) :=
    isCompact_range p.continuous
  have hne : (range (p : unitInterval → X)).Nonempty := ⟨p 0, ⟨0, rfl⟩⟩
  obtain ⟨z, ⟨tmax, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn hne hH.continuousOn
  refine ⟨-H (p tmax), neg_pos.mpr (hneg tmax), ?_⟩
  intro t
  simpa only [neg_neg] using hmax (show p t ∈ range (p : unitInterval → X) from ⟨t, rfl⟩)

/-- Two strict trial bounds of different multipole orders give a path in the true strict sublevel.
The compact angular arcs are chosen before the common separation. -/
theorem joinBelowOfMultipoleBounds {X : Type*} [TopologicalSpace X]
    {x w z : X} {H P : X → ℝ} (hH : Continuous H) (hP : Continuous P)
    (left : JoinedIn {a | H a < 0} x w)
    (right : JoinedIn {a | P a < 0} w z)
    (E : ℝ → X → ℝ) (D C : ℝ) (m n : ℕ)
    (boundH : ∀ r : ℝ, 1 ≤ r → ∀ a, r ^ m * (E r a - D) ≤ H a + C / r)
    (boundP : ∀ r : ℝ, 1 ≤ r → ∀ a, r ^ n * (E r a - D) ≤ P a + C / r) :
    ∃ R : ℝ, ∀ r ≥ R,
      JoinedIn {a | E r a < D} x z ∧ H w + C / r < 0 ∧ P w + C / r < 0 := by
  obtain ⟨p, hp⟩ := left
  obtain ⟨q, hq⟩ := right
  obtain ⟨δH, hδH, marginH⟩ := negativeMarginOnPath p hH hp
  obtain ⟨δP, hδP, marginP⟩ := negativeMarginOnPath q hP hq
  let δ := min δH δP
  have hδ : 0 < δ := lt_min hδH hδP
  have hδ_le_H : δ ≤ δH := min_le_left _ _
  have hδ_le_P : δ ≤ δP := min_le_right _ _
  refine ⟨max 1 (2 * C / δ), ?_⟩
  intro r hr
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hr
  have hrpos : 0 < r := zero_lt_one.trans_le hr₁
  have hrδ : 2 * C ≤ r * δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hr)
  have herr : C / r ≤ δ / 2 := (div_le_iff₀ hrpos).mpr (by nlinarith only [hrδ])
  have hp' (t : unitInterval) : H (p t) + C / r < 0 := by
    linarith [marginH t]
  have hq' (t : unitInterval) : P (q t) + C / r < 0 := by
    linarith [marginP t]
  have hpE : JoinedIn {a | E r a < D} x w := ⟨p, fun t => by
    change E r (p t) < D
    have ht := (boundH r hr₁ (p t)).trans_lt (hp' t)
    exact lt_of_not_ge fun h => (not_lt_of_ge
      (mul_nonneg (pow_nonneg hrpos.le _) (sub_nonneg.mpr h))) ht⟩
  have hqE : JoinedIn {a | E r a < D} w z := ⟨q, fun t => by
    change E r (q t) < D
    have ht := (boundP r hr₁ (q t)).trans_lt (hq' t)
    exact lt_of_not_ge fun h => (not_lt_of_ge
      (mul_nonneg (pow_nonneg hrpos.le _) (sub_nonneg.mpr h))) ht⟩
  exact ⟨hpE.trans hqE, by simpa only [Path.target] using hp' 1,
    by simpa only [Path.source] using hq' 0⟩

/-- The pointwise quadratic identity for the gradients in Picone's comparison. -/
theorem piconePointwise
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u p : ℝ) (hp : p ≠ 0) (du dp : V) :
    inner ℝ du du - inner ℝ dp ((2 * u / p) • du - (u ^ 2 / p ^ 2) • dp) =
      p ^ 2 * inner ℝ ((1 / p) • du - (u / p ^ 2) • dp)
        ((1 / p) • du - (u / p ^ 2) • dp) := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm dp du]
  field_simp [hp]
  ring

/-- Passage to the limit in the strict spectral comparison, once the weak tests
have yielded the displayed Picone inequality and the clipped integrals converge. -/
theorem eigenvalueOrderOfPiconeTests
    (eigenvalue target limitMass limitIntegral : ℝ) (hmass : 0 < limitMass)
    (mass integral cutoff : ℕ → ℝ)
    (hm : Tendsto mass atTop (𝓝 limitMass))
    (hi : Tendsto integral atTop (𝓝 limitIntegral))
    (hc : Tendsto cutoff atTop (𝓝 (0 : ℝ)))
    (test : ∀ n, 0 ≤ (eigenvalue - target) * mass n + eigenvalue * (cutoff n * integral n)) :
    target ≤ eigenvalue := by
  have hlim : Tendsto
      (fun n => (eigenvalue - target) * mass n + eigenvalue * (cutoff n * integral n)) atTop
      (𝓝 ((eigenvalue - target) * limitMass)) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((tendsto_const_nhds (x := eigenvalue - target)).mul hm).add
        ((tendsto_const_nhds (x := eigenvalue)).mul (hc.mul hi))
  have hnonneg := ge_of_tendsto' hlim test
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right hmass).mp hnonneg)

/-- For a positive semidefinite symmetric bilinear form, zero quadratic energy implies
annihilation by its polarized form. This works on any compressed subspace. -/
theorem bilinearNullOfZero
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ v w : V, B v w = B w v)
    (hnonneg : ∀ v : V, 0 ≤ B v v) {v : V} (hv : B v v = 0) :
    B v = 0 := by
  apply LinearMap.ext
  intro w
  change B v w = 0
  by_contra hn
  let t : ℝ := (-(B w w + 1) / 2) / B v w
  have ht : t * B v w = -(B w w + 1) / 2 := div_mul_cancel₀ _ hn
  have hexpand :
      B (w + t • v) (w + t • v) =
        B w w + t * B w v + t * B v w + t * (t * B v v) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h := hnonneg (w + t • v)
  simp only [hexpand, hsymm w v, hv, mul_zero, add_zero, ht] at h
  linarith

/-- In a finite mixture of states, a positive-weight state with zero average energy
for a positive semidefinite form belongs to the nullspace. -/
theorem bilinearNullOnPositiveSupport
    {ι V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ v w : V, B v w = B w v)
    (hnonneg : ∀ v : V, 0 ≤ B v v) (S : Finset ι) (weight : ι → ℝ) (vector : ι → V)
    (hw : ∀ i ∈ S, 0 ≤ weight i)
    (hsum : (∑ i ∈ S, weight i * B (vector i) (vector i)) = 0)
    {j : ι} (hj : j ∈ S) (hp : 0 < weight j) :
    B (vector j) = 0 := by
  have hle := Finset.single_le_sum
    (f := fun i => weight i * B (vector i) (vector i))
    (fun i hi => mul_nonneg (hw i hi) (hnonneg (vector i))) hj
  rw [hsum] at hle
  have hz : B (vector j) (vector j) = 0 := by
    by_contra hne
    exact (not_lt_of_ge hle) (mul_pos hp (lt_of_le_of_ne (hnonneg (vector j)) (Ne.symm hne)))
  exact bilinearNullOfZero B hsymm hnonneg hz

/-- In particular, the compressed Hermitian operator kills a vector of zero expectation. -/
theorem hermitianNullOfZero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A : V →ₗ[ℂ] V) (hsymm : ∀ v w : V, inner ℂ (A v) w = inner ℂ v (A w))
    (hpos : ∀ v : V, 0 ≤ (inner ℂ (A v) v).re) {v : V}
    (hv : (inner ℂ (A v) v).re = 0) : A v = 0 := by
  letI := InnerProductSpace.rclikeToReal ℂ V
  letI : IsScalarTower ℝ ℂ V := RestrictScalars.isScalarTower _ _ _
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    (bilinFormOfRealInner (F := V)).comp (A.restrictScalars ℝ)
  have hform (x y : V) : B x y = (inner ℂ (A x) y).re := rfl
  have hsymmB (x y : V) : B x y = B y x := by
    rw [hform, hform, hsymm x y]
    exact inner_re_symm (𝕜 := ℂ) x (A y)
  have hz : B v = 0 := bilinearNullOfZero B hsymmB (fun x => hpos x) hv
  have hself : (inner ℂ (A v) (A v)).re = 0 := by
    rw [← hform, hz, LinearMap.zero_apply]
  exact (re_inner_self_nonpos (𝕜 := ℂ)).mp hself.le

/-- A nonpositive large-radius upper bound forces the leading normalized
coefficient to be nonpositive. -/
theorem leadingCoefficientNonpositive (coefficient lowerRadius errorConstant : ℝ)
    (normalization : ℝ → ℝ)
    (happrox : ∀ r ≥ lowerRadius, |normalization r - coefficient| ≤ errorConstant / r)
    (htrial : ∀ r ≥ lowerRadius, normalization r ≤ 0) :
    coefficient ≤ 0 := by
  apply le_of_not_gt
  intro hpositive
  let r := max lowerRadius (1 + |errorConstant| / coefficient)
  have hr₀ : lowerRadius ≤ r := le_max_left _ _
  have hcore : 1 + |errorConstant| / coefficient ≤ r := le_max_right _ _
  have hpos : 0 < 1 + |errorConstant| / coefficient :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) hpositive.le)
  have hr : 0 < r := hpos.trans_le hcore
  have hsmall : |errorConstant| / coefficient < r := by linarith only [hcore]
  have hmul : |errorConstant| < r * coefficient := (div_lt_iff₀ hpositive).mp hsmall
  have herror : errorConstant / r < coefficient :=
    (div_lt_iff₀ hr).mpr (by nlinarith only [hmul, le_abs_self errorConstant])
  linarith only [(abs_le.mp (happrox r hr₀)).1, htrial r hr₀, herror]

/-- The dyadic decay from a thin angular support contradicts the sixth-order
lower bound along every sufficiently distant sphere. -/
theorem dyadicDecayContradictsSixthOrder
    (mass : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (lower : ∀ k : ℕ, b ≤ (64 : ℝ) ^ k * mass k)
    (upper : ∀ k : ℕ, 128 * mass (k + 1) ≤ mass k) :
    False := by
  have hbound (k : ℕ) : (128 : ℝ) ^ k * mass k ≤ mass 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (128 : ℝ) ^ (k + 1) * mass (k + 1) =
            (128 : ℝ) ^ k * (128 * mass (k + 1)) := by rw [pow_succ, mul_assoc]
        _ ≤ (128 : ℝ) ^ k * mass k :=
          mul_le_mul_of_nonneg_left (upper k) (pow_nonneg (by norm_num) _)
        _ ≤ mass 0 := ih
  obtain ⟨k, hk⟩ := exists_nat_gt (mass 0 / b)
  have hk' : mass 0 < (k : ℝ) * b := (div_lt_iff₀ hb).mp hk
  have hgrowth : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast (show k < 2 ^ k from Nat.lt_two_pow_self)
  have hlarge : (k : ℝ) * b < (2 : ℝ) ^ k * b := mul_lt_mul_of_pos_right hgrowth hb
  have hsmall : (2 : ℝ) ^ k * b ≤ mass 0 := calc
    _ ≤ (2 : ℝ) ^ k * ((64 : ℝ) ^ k * mass k) :=
      mul_le_mul_of_nonneg_left (lower k) (pow_nonneg (by norm_num) _)
    _ = (128 : ℝ) ^ k * mass k := by rw [← mul_assoc, ← mul_pow]; norm_num
    _ ≤ mass 0 := hbound k
  exact (not_lt_of_ge hsmall) (hk'.trans hlarge)

/-- A common positive functional excludes a negative proportionality between
two joint multipole tensors. -/
theorem notNegativeProportional
    {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] ℝ)
    {v w : V} (hv : 0 < f v) (hw : 0 < f w) (a : ℝ) (ha : 0 < a) :
    v ≠ (-a) • w := by
  intro heq
  rw [heq, map_smul, smul_eq_mul] at hv
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hw.le)) hv

/-- Orthogonal real vectors of the same Euclidean length give a point on the
complex quadratic cone used to factor the multipole coefficient. -/
theorem orthogonalEqualLengthGivesNullPoint
    {ι : Type*} [Fintype ι] (x d : ι → ℝ)
    (horth : ∑ i, x i * d i = 0) (hlen : ∑ i, x i ^ 2 = ∑ i, d i ^ 2) :
    ∑ i, ((x i : ℂ) + Complex.I * (d i : ℂ)) ^ 2 = 0 := by
  have hterm (i : ι) :
      ((x i : ℂ) + Complex.I * (d i : ℂ)) ^ 2 =
        Complex.ofReal (x i ^ 2) - Complex.ofReal (d i ^ 2) +
          (2 * Complex.I) * Complex.ofReal (x i * d i) := by
    calc
      _ = (x i : ℂ) ^ 2 + (2 * Complex.I) * ((x i : ℂ) * (d i : ℂ)) +
          Complex.I ^ 2 * (d i : ℂ) ^ 2 := by ring
      _ = _ := by simp only [Complex.I_sq, Complex.ofReal_pow, Complex.ofReal_mul]; ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, horth, hlen, Complex.ofReal_zero, mul_zero, sub_self, add_zero]

/-- A complex linear pencil at a point with positive definite imaginary part is
injective. In finite dimension this supplies the required invertible pencil value. -/
theorem complexPencilInjective
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (A B : V →ₗ[ℂ] V)
    (hA : ∀ v : V, (inner ℂ v (A v)).im = 0)
    (hB : ∀ v : V, v ≠ 0 → 0 < (inner ℂ v (B v)).re) :
    Function.Injective (A + Complex.I • B) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hzero : A v + Complex.I • B v = 0 := LinearMap.mem_ker.mp hv
  by_contra hne
  have him :
      (inner ℂ v (A v + Complex.I • B v)).im = (inner ℂ v 0).im :=
    congrArg Complex.im (congrArg (inner ℂ v) hzero)
  rw [inner_add_right, inner_smul_right] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, inner_zero_right, Complex.zero_im] at him
  linarith only [hA v, hB v hne, him]

/-- In the finite ground-state space the injective pencil is a linear equivalence. -/
theorem complexPencilInvertible
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (A B : V →ₗ[ℂ] V)
    (hA : ∀ v : V, (inner ℂ v (A v)).im = 0)
    (hB : ∀ v : V, v ≠ 0 → 0 < (inner ℂ v (B v)).re) :
    ∃ e : V ≃ₗ[ℂ] V, (e : V →ₗ[ℂ] V) = A + Complex.I • B := by
  have hi := complexPencilInjective A B hA hB
  exact ⟨LinearEquiv.ofBijective _ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩, rfl⟩

/-- An invertible factor in a pure tensor coefficient can be removed without
requiring invertibility of the other factor. -/
theorem cancelTensorFactor
    {V W U U' : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    (A : V →ₗ[ℂ] W) (B : U ≃ₗ[ℂ] U') (v : V ⊗[ℂ] U)
    (h : TensorProduct.map A (B : U →ₗ[ℂ] U') v = 0) :
    TensorProduct.map A (LinearMap.id : U →ₗ[ℂ] U) v = 0 := by
  let inv : W ⊗[ℂ] U' →ₗ[ℂ] W ⊗[ℂ] U :=
    TensorProduct.map LinearMap.id (B.symm : U' →ₗ[ℂ] U)
  have hcomp :
      inv.comp (TensorProduct.map A (B : U →ₗ[ℂ] U')) =
        TensorProduct.map A (LinearMap.id : U →ₗ[ℂ] U) := by
    apply TensorProduct.ext'
    intro x y
    simp [inv, TensorProduct.map_tmul]
  rw [← hcomp, LinearMap.comp_apply, h, map_zero]

/-- Cancel the second tensor factor wherever it is invertible and extend the
resulting equation from this dense set by continuity. The parameter can be the
complex null cone with its subspace topology. -/
theorem cancelDenseTensorFactor
    {Z V W U U' : Type*} [TopologicalSpace Z]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    [TopologicalSpace (W ⊗[ℂ] U)] [T2Space (W ⊗[ℂ] U)]
    (A : Z → V →ₗ[ℂ] W) (B : Z → U →ₗ[ℂ] U') (v : V ⊗[ℂ] U)
    (hdense : Dense {z | ∃ e : U ≃ₗ[ℂ] U', (e : U →ₗ[ℂ] U') = B z})
    (hcont : Continuous fun z => TensorProduct.map (A z) (LinearMap.id : U →ₗ[ℂ] U) v)
    (hzero : ∀ z, TensorProduct.map (A z) (B z) v = 0) :
    ∀ z, TensorProduct.map (A z) (LinearMap.id : U →ₗ[ℂ] U) v = 0 := by
  let s : Set Z := {z | TensorProduct.map (A z) (LinearMap.id : U →ₗ[ℂ] U) v = 0}
  have hs : IsClosed s := isClosed_eq hcont continuous_const
  have hsub : {z | ∃ e : U ≃ₗ[ℂ] U', (e : U →ₗ[ℂ] U') = B z} ⊆ s := by
    rintro z ⟨e, he⟩
    exact cancelTensorFactor (A z) e v (by rw [he, hzero])
  have hc := hs.closure_subset_iff.mpr hsub
  rw [hdense.closure_eq] at hc
  exact fun z => hc (mem_univ z)

end Isomerization
