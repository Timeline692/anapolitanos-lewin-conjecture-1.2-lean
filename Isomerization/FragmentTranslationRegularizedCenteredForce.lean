import Isomerization.FragmentTranslationCenteredForce
import Isomerization.FragmentTranslationForceSymmetry
import Isomerization.LabelledRegularizedForceIntegral
import Isomerization.PhysicalOverlapClosedGraph
import Isomerization.PhysicalOverlapMassBound

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 900000 in
/-- The signed overlap multiplier produces actual mass-orthogonal closed
trial vectors. Their physical mixed energy derivatives converge to the
signed finite difference of the physical Coulomb force. -/
theorem exists_closedFragmentTranslation_regularized_centered_force
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c h : ι → Spatial)
    (Ω : Set (Positions m.electrons)) (u : sobolevGraphClosure m.electrons)
    (T : Finset (Positions m.electrons)) (hT : T.Nonempty) (σ θ : Positions m.electrons → ℝ)
    (hΩ : IsClosed Ω) (hu : closedMass u = 1)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hRigid : ∀ x ∈ Ω, ∀ i : Fin m.electrons, ∃ a, dist (x i) (c a) < r / 8)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ₀ : ∀ x, 0 ≤ θ x) (hθ₁ : ∀ x, θ x ≤ 1)
    (hθSupp : ∀ (q : Equiv.Perm (Fin m.electrons)) x, θ (x ∘ q) ≠ 0 → x ∈ Ω)
    (hCancel : ∑ s ∈ T, σ s = 0) :
    let ψ : Spinor m.electrons := fun s x => u.val (s, none) x
    let b := spinMassAmplitude ψ
    let d := finiteTranslateOverlap T hT (fun x => θ x * b x)
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let J := fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (t • h) u
    let g := fun ε => labelledRegularizedOverlapMultiplier T σ b d ε
    let μ := fun ε => ∫ x, g ε x * b x ^ 2
    let L := fun ε => (∫ x, g ε x * K x * b x ^ 2) - (deriv J 0) * μ ε
    ∃ D : ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ v ∈ closedDirichletFormDomain Ω, ‖v‖ ≤ D ∧
        (∀ s : Spins m.electrons, (v.val (s, none) : Positions m.electrons → ℂ) =ᵐ[volume]
          fun x => permutationAverageMultiplier (g ε) x • ψ s x) ∧
        let w := v - (μ ε : ℂ) • u
        (closedMassPair m.electrons u w).re = 0 ∧
        HasDerivAt (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (t • h) u w) (L ε) 0) ∧
      Tendsto L (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (∫ x, d x ^ 2 * ∑ s ∈ T, σ s * K (x + s))) := by
  intro ψ b d K J g μ L
  have hψ : aeAntisymmetric ψ := (formEmbedding m.electrons u).property
  let ρ := spinMassDensity ψ
  have hρ (x : Positions m.electrons) : b x ^ 2 = ρ x :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb₀ (x : Positions m.electrons) : 0 ≤ b x := Real.sqrt_nonneg _
  have hb : Measurable b := measurable_closed_spinMassAmplitude u
  have hd : Measurable d := measurable_finiteTranslateOverlap T hT _ (hθ.continuous.measurable.mul hb)
  have hK : Measurable K := measurable_fragmentTranslationPhysicalCoulombForce m Y r c 0 h
  have hd₀ (x : Positions m.electrons) : 0 ≤ d x := by
    exact Finset.le_inf' _ _ fun s _ => mul_nonneg (hθ₀ (x + s)) (hb₀ (x + s))
  have hdB (s : Positions m.electrons) (hs : s ∈ T) (x : Positions m.electrons) :
      d (x - s) ≤ b x := by
    have hLe := Finset.inf'_le (f := fun q => θ (x - s + q) * b (x - s + q)) hs
    exact (by simpa only [sub_add_cancel] using hLe : d (x - s) ≤ θ x * b x).trans
      (mul_le_of_le_one_left (hb₀ x) (hθ₁ x))
  have hZero (C : ℝ) (hC : 0 < C) : (∑ a, ‖(0 : ι → Spatial) a‖) < r / (2 * C) := by
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  obtain ⟨C₁, hC₁, hInt⟩ := exists_closedFragmentTranslationCoulombSlope_as_force_integral (ι := ι)
  obtain ⟨C₂, hC₂, hPerm⟩ := exists_fragmentTranslationPhysicalCoulombForce_permute (ι := ι)
  have hFull : Integrable (fun x => |K x| * b x ^ 2) := by
    have hI := (hInt r hr c 0 h (hZero C₁ hC₁).le m Y u).1
    refine hI.abs.congr (Eventually.of_forall fun x => ?_)
    change |K x * ρ x| = |K x| * b x ^ 2
    rw [abs_mul, ← hρ x, abs_of_nonneg (sq_nonneg (b x))]
  have hPerm' (p : Equiv.Perm (Fin m.electrons)) : (fun x => K (x ∘ p)) =ᵐ[volume] K :=
    Eventually.of_forall fun x => hPerm r hr c 0 h (hZero C₂ hC₂) m Y p x
  have hIntTerm (s : Positions m.electrons) (hs : s ∈ T) : Integrable (fun x => |K x| * d (x - s) ^ 2) := by
    have hd' := hd.comp (measurable_id.sub measurable_const : Measurable (fun x => x - s))
    refine hFull.mono' ((continuous_abs.measurable.comp hK).mul (hd'.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have hn : 0 ≤ |K x| * d (x - s) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hd₀ _) (hb₀ _)).mpr (hdB s hs x)) (abs_nonneg _)
  have hMassTerm (s : Positions m.electrons) (hs : s ∈ T) : Integrable (fun x => d (x - s) ^ 2) := by
    have hd' := hd.comp (measurable_id.sub measurable_const : Measurable (fun x => x - s))
    refine (integrable_closed_spinMassAmplitude_sq u).mono' (hd'.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg (d (x - s)))]
    exact (sq_le_sq₀ (hd₀ _) (hb₀ _)).mpr (hdB s hs x)
  have hSupport (s : Positions m.electrons) (hs : s ∈ T) :
      ∀ᵐ x ∂volume, b x = 0 → d (x - s) = 0 :=
    Eventually.of_forall fun x h => le_antisymm (h ▸ hdB s hs x) (hd₀ (x - s))
  obtain ⟨D, hGraph⟩ := exists_physicalOverlapAveragePower_closedDirichletFormDomain Ω T hT σ θ
    hθ hθc hθ₀ hθ₁ hθSupp u 1 one_ne_zero
  refine ⟨D, ?_, tendsto_labelledRegularizedOverlapMultiplier_centered_force T σ b d K hb hd hK
    hSupport hIntTerm hMassTerm hCancel (deriv J 0)⟩
  intro ε hε
  obtain ⟨v, hv, hD, hGraphMass⟩ := hGraph ε hε
  have hvMass (s : Spins m.electrons) : (v.val (s, none) : Positions m.electrons → ℂ) =ᵐ[volume]
      fun x => permutationAverageMultiplier (g ε) x • u.val (s, none) x := by
    simpa only [g, pow_one] using hGraphMass s
  have hGInt : Integrable (fun x => g ε x * K x * ρ x) := by
    simp_rw [← hρ]
    exact (integral_labelledRegularizedOverlapMultiplier_mul_sq T σ b d K hb hd hK hIntTerm hε).1
  have hGI₁ : Integrable (fun x => g ε x * (1 : ℝ) * ρ x) := by
    simp_rw [← hρ]
    exact (integral_labelledRegularizedOverlapMultiplier_mul_sq T σ b d (fun _ => 1) hb hd measurable_const
      (fun s hs => by simpa only [abs_one, one_mul] using hMassTerm s hs) hε).1
  have hMean : (∫ x, permutationAverageMultiplier (g ε) x * ρ x) = μ ε := by
    have h := integral_permutationAverageMultiplier_force_pairing hψ (fun _ => 1) (g ε)
      (fun _ => EventuallyEq.rfl) hGI₁
    simpa only [mul_one, μ, hρ] using h
  have hValue :
      (∫ x, permutationAverageMultiplier (g ε) x * K x * ρ x) = ∫ x, g ε x * K x * b x ^ 2 := by
    simpa only [hρ] using integral_permutationAverageMultiplier_force_pairing hψ K (g ε) hPerm' hGInt
  have hDeriv := hasDerivAt_closedFragmentTranslationEnergyPolarization_centered_real_multiplier
    m Y r hr c h Ω u v (permutationAverageMultiplier (g ε)) hΩ hv hSep hRigid hu hvMass
  let μA : ℝ := ∫ x, permutationAverageMultiplier (g ε) x * ρ x
  change (closedMassPair m.electrons u (v - (μA : ℂ) • u)).re = 0 ∧
      HasDerivAt (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c (t • h) u
        (v - (μA : ℂ) • u))
        ((∫ x, permutationAverageMultiplier (g ε) x * K x * ρ x) - μA * deriv J 0) 0 at hDeriv
  have hMean' : μA = μ ε := hMean
  rw [hMean', hValue, mul_comm (μ ε) (deriv J 0)] at hDeriv
  exact ⟨v, hv, hD, hvMass, hDeriv⟩

end Isomerization
