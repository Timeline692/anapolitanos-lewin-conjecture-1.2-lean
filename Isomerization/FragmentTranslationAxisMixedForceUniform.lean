import Isomerization.FragmentTranslationAxisMixedForce

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 900000 in
/-- If the reference state and uncentred perturbation lie in the same
closed form subspace, the mass-centred perturbation stays in the subspace. -/
theorem exists_bounded_cartesian_centered_polarized_force_ge_of_radial_overlap_in_submodule
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c : ι → Spatial)
    (a : ι) (e : Spatial) (he : ‖e‖ = 1) (Ω : Set (Positions m.electrons))
    (u : sobolevGraphClosure m.electrons) (T : Finset (Positions m.electrons)) (hT : T.Nonempty)
    (σ θ : Positions m.electrons → ℝ)
    (hΩ : IsClosed Ω) (hu : closedMass u = 1)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hRigid : ∀ x ∈ Ω, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1)
    (hθSupp : ∀ (q : Equiv.Perm (Fin m.electrons)) x, θ (x ∘ q) ≠ 0 → x ∈ Ω)
    (hCancel : ∑ s ∈ T, σ s = 0)
    (V : Submodule ℂ (sobolevGraphClosure m.electrons))
    (hV : closedDirichletFormDomain Ω ≤ V) (huV : u ∈ V) (B β : ℝ) (hβ : 0 < β) :
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    let d := finiteTranslateOverlap T hT (fun x => θ x * b x)
    (∀ ε : ℝ, 0 < ε → ∃ v : sobolevGraphClosure m.electrons, ‖v‖ ≤ B ∧
      ∀ s : Spins m.electrons, (v.val (s, none) : Positions m.electrons → ℂ) =ᵐ[volume]
        fun x => permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ b d ε) x •
          u.val (s, none) x) →
    β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) T σ d →
    ∃ k : Fin 3, ∃ w ∈ V,
      ‖w‖ ≤ B + (∑ s ∈ T, |σ s|) * ‖u‖ ∧
      (closedMassPair m.electrons u w).re = 0 ∧
      β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) u w) 0| := by
  intro b d hUniform hRadial
  have hb₀ (x : Positions m.electrons) : 0 ≤ b x := Real.sqrt_nonneg _
  have hd : Measurable d := measurable_finiteTranslateOverlap T hT _
    (hθ.continuous.measurable.mul (measurable_closed_spinMassAmplitude u))
  have hd₀ (x : Positions m.electrons) : 0 ≤ d x :=
    Finset.le_inf' _ _ fun s _ => mul_nonneg (hθ₀ (x + s)) (hb₀ (x + s))
  have hdB (s : Positions m.electrons) (hs : s ∈ T) (x : Positions m.electrons) : d (x - s) ≤ b x := by
    have hLe := Finset.inf'_le (f := fun q => θ (x - s + q) * b (x - s + q)) hs
    exact (by simpa only [sub_add_cancel] using hLe : d (x - s) ≤ θ x * b x).trans
      (mul_le_of_le_one_left (hb₀ x) (hθ₁ x))
  obtain ⟨k, hk⟩ := exists_cartesian_axis_forceOverlapLimit_ge_abs m Y r hr c a e he T σ d
    u hd hd₀ hdB β hβ hRadial
  let h := fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))
  obtain ⟨_, hGraph, hL⟩ := exists_closedFragmentTranslation_regularized_centered_force m Y r hr c h Ω u
    T hT σ θ hΩ hu hSep hRigid hθ hθc hθ₀ hθ₁ hθSupp hCancel
  let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
  let J := fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (t • h) u
  let g := fun ε => labelledRegularizedOverlapMultiplier T σ b d ε
  let μ := fun ε => ∫ x, g ε x * b x ^ 2
  let L := fun ε => (∫ x, g ε x * K x * b x ^ 2) - deriv J 0 * μ ε
  let M := fragmentTranslationPhysicalForceOverlapLimit m Y r c h T σ d
  have hL' : Tendsto L (𝓝[Ioi (0 : ℝ)] 0) (𝓝 M) := hL
  have hAbs : Tendsto (fun ε => |L ε|) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 |M|) :=
    continuous_abs.continuousAt.tendsto.comp hL'
  have hM : β / 3 ≤ |M| := hk
  have hlt : β / 6 < |M| := by linarith only [hβ, hM]
  have hNear : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, β / 6 < |L ε| := hAbs.eventually (lt_mem_nhds hlt)
  have hPositive : ∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0, 0 < ε :=
    self_mem_nhdsWithin
  obtain ⟨ε, hε, hSlope⟩ := (hPositive.and hNear).exists
  obtain ⟨v, hv, _, hvMass, hOrth, hDeriv⟩ := hGraph ε hε
  obtain ⟨vB, hvB, hBMass⟩ := hUniform ε hε
  have hvEq : v = vB := closedState_eq_of_massEntry_ae (fun s => (hvMass s).trans (hBMass s).symm)
  have hvNorm : ‖v‖ ≤ B := (congrArg norm hvEq).le.trans hvB
  let w := v - (μ ε : ℂ) • u
  have hSlopeEq : deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (t • h) u w) 0 =
      L ε := hDeriv.deriv
  have hW : ‖w‖ ≤ B + (∑ s ∈ T, |σ s|) * ‖u‖ :=
    (norm_centered_labelledRegularizedOverlapTrial_le u v hu T σ d hd
      (fun s _ x => hd₀ (x - s)) hdB hε).trans (add_le_add_right hvNorm _)
  refine ⟨k, w, V.sub_mem (hV hv) (V.smul_mem _ huV), hW, hOrth, ?_⟩
  change β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (t • h) u w) 0|
  rw [hSlopeEq]
  exact hSlope.le

/-- A positive radial finite-difference integral produces a bounded
mass-orthogonal perturbation with a quantitative Cartesian mixed force. -/
theorem exists_bounded_cartesian_centered_polarized_force_ge_of_radial_overlap
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c : ι → Spatial)
    (a : ι) (e : Spatial) (he : ‖e‖ = 1) (Ω : Set (Positions m.electrons))
    (u : sobolevGraphClosure m.electrons) (T : Finset (Positions m.electrons)) (hT : T.Nonempty)
    (σ θ : Positions m.electrons → ℝ)
    (hΩ : IsClosed Ω) (hu : closedMass u = 1)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hRigid : ∀ x ∈ Ω, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1)
    (hθSupp : ∀ (q : Equiv.Perm (Fin m.electrons)) x, θ (x ∘ q) ≠ 0 → x ∈ Ω)
    (hCancel : ∑ s ∈ T, σ s = 0) (B β : ℝ) (hβ : 0 < β) :
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    let d := finiteTranslateOverlap T hT (fun x => θ x * b x)
    (∀ ε : ℝ, 0 < ε → ∃ v : sobolevGraphClosure m.electrons, ‖v‖ ≤ B ∧
      ∀ s : Spins m.electrons, (v.val (s, none) : Positions m.electrons → ℂ) =ᵐ[volume]
        fun x => permutationAverageMultiplier (labelledRegularizedOverlapMultiplier T σ b d ε) x •
          u.val (s, none) x) →
    β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) T σ d →
    ∃ k : Fin 3, ∃ w : sobolevGraphClosure m.electrons,
      ‖w‖ ≤ B + (∑ s ∈ T, |σ s|) * ‖u‖ ∧
      (closedMassPair m.electrons u w).re = 0 ∧
      β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) u w) 0| := by
  intro b d hUniform hRadial
  obtain ⟨k, w, _, hw⟩ := exists_bounded_cartesian_centered_polarized_force_ge_of_radial_overlap_in_submodule
    m Y r hr c a e he Ω u T hT σ θ hΩ hu hSep hRigid hθ hθc hθ₀ hθ₁ hθSupp hCancel
    ⊤ le_top Submodule.mem_top B β hβ hUniform hRadial
  exact ⟨k, w, hw⟩

end Isomerization
