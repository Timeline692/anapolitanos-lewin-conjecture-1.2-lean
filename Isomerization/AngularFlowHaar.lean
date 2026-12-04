import Isomerization.AngularFlowEigenfunctions
import Isomerization.AngularHaarTests
import Isomerization.AngularNodalTests
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Filter Set
open scoped NNReal BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

theorem exists_abs_bound_of_continuous_on_compact
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {u : X → ℝ} (hu : Continuous u) :
    ∃ B : ℝ≥0, ∀ x, |u x| ≤ (B : ℝ) := by
  obtain ⟨B, hB⟩ := (isCompact_univ.image hu.nnnorm).bddAbove
  exact ⟨B, fun x => by simpa only [coe_nnnorm, Real.norm_eq_abs] using
    (show ‖u x‖₊ ≤ B from hB ⟨x, mem_univ _, rfl⟩)⟩

/-- Smooth angular eigenfunctions satisfy the Haar weak equation against
continuous tests with uniformly Lipschitz orbits and almost-everywhere
directional derivatives. -/
theorem haar_angular_eigenfunction_test
    {G ι : Type*} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [SecondCountableTopology G] [Fintype ι]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant]
    (flow : ι → ℝ → G) (w : ι → ℝ) {eigenvalue : ℝ} {f : G → ℝ}
    (hf : AngularFlowEigenfunction flow w eigenvalue f)
    (hAdd : ∀ k s t, flow k (s + t) = flow k s * flow k t) (h₀ : ∀ k, flow k 0 = 1)
    (v : G → ℝ) (dv : ι → G → ℝ) (hv : Continuous v)
    (hMeas : ∀ k, AEStronglyMeasurable (dv k) ν)
    (hLip : ∀ k, ∃ K : ℝ≥0, ∀ x, LipschitzWith K (fun t => v (flow k t * x)))
    (hDeriv : ∀ k, ∀ᵐ x ∂ν, HasDerivAt (fun t => v (flow k t * x)) (dv k x) 0) :
    (∀ k, Integrable (fun x => hf.d₁ k x * dv k x) ν) ∧
      (∫ x, ∑ k, w k * (hf.d₁ k x * dv k x) ∂ν) = eigenvalue * ∫ x, f x * v x ∂ν := by
  have hProduct (k) : Integrable (fun x => hf.d₁ k x * v x) ν :=
    ((hf.continuous_d₁ k).mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLap (k) : Integrable (fun x => hf.d₂ k x * v x) ν :=
    ((hf.continuous_d₂ k).mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hParts (k) : Integrable (fun x => hf.d₁ k x * dv k x) ν ∧
      (∫ x, hf.d₁ k x * dv k x ∂ν) = -(∫ x, hf.d₂ k x * v x ∂ν) := by
    obtain ⟨Kd, hKd⟩ := exists_lipschitzWith_leftAngularOrbit (flow k) (hAdd k)
      (hf.d₁ k) (hf.d₂ k) (hf.continuous_d₂ k) (hf.second k)
    obtain ⟨Kv, hKv⟩ := hLip k
    obtain ⟨Bd, hBd⟩ := exists_abs_bound_of_continuous_on_compact (hf.continuous_d₁ k)
    obtain ⟨Bv, hBv⟩ := exists_abs_bound_of_continuous_on_compact hv
    let K : ℝ≥0 := Bd * Kv + Bv * Kd
    have hProductLip (x : G) : LipschitzWith K (fun t => hf.d₁ k (flow k t * x) * v (flow k t * x)) :=
      lipschitzWith_mul_of_abs_le (hKd x) (hKv x) (fun t => hBd _) (fun t => hBv _)
    exact integral_leftAngularDerivative_mul_test ν (flow k) (h₀ k)
      (hf.d₁ k) (hf.d₂ k) v (dv k) (hProduct k) (hLap k)
      ((hf.continuous_d₁ k).aestronglyMeasurable.mul (hMeas k)) one_pos (fun _ => (K : ℝ))
      (integrable_const _) (ae_of_all _ fun x => by simpa only [Real.nnabs_coe] using (hProductLip x).lipschitzOnWith)
      (ae_of_all _ (hf.second k)) (hDeriv k)
  exact ⟨fun k => (hParts k).1, integral_weighted_angular_eigenfunction_test
    ν eigenvalue w f v hf.d₁ hf.d₂ dv (fun k => (hParts k).1) hLap (fun k => (hParts k).2) hf.eigen⟩

/-- Positive weights realize the directional Dirichlet sum as a finite
Euclidean inner product. -/
def weightedAngularGradient {G ι : Type*} [Fintype ι] (w : ι → ℝ) (df : ι → G → ℝ)
    (x : G) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k => Real.sqrt (w k) * df k x

@[simp] theorem weightedAngularGradient_apply {G ι : Type*} [Fintype ι]
    (w : ι → ℝ) (df : ι → G → ℝ) (x : G) (k : ι) :
    weightedAngularGradient w df x k = Real.sqrt (w k) * df k x := rfl

theorem inner_weightedAngularGradient {G ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k) (df dg : ι → G → ℝ) (x : G) :
    ⟪weightedAngularGradient w df x, weightedAngularGradient w dg x⟫_ℝ =
      ∑ k, w k * (df k x * dg k x) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [RCLike.inner_apply]
  change (Real.sqrt (w k) * dg k x) * (Real.sqrt (w k) * df k x) = _
  have h := Real.mul_self_sqrt (hw k)
  calc
    _ = (Real.sqrt (w k) * Real.sqrt (w k)) * (df k x * dg k x) := by ring
    _ = _ := by rw [h]

end Isomerization
