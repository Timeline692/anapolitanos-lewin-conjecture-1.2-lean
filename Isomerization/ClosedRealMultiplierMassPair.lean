import Isomerization.ClosedJetIntegrals
import Isomerization.SeparatedEnergy

open Filter MeasureTheory
open scoped InnerProductSpace BigOperators

noncomputable section
namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 600000 in
/-- The real mass pairing with a real multiplier is its integral against
the exact spin density of the closed state. -/
theorem closedMassPair_re_eq_integral_real_multiplier (u v : sobolevGraphClosure n)
    (g : Positions n → ℝ)
    (hMass : ∀ s : Spins n, (v.val (s, none) : Positions n → ℂ) =ᵐ[volume]
      fun x => g x • u.val (s, none) x) :
    let ρ := spinMassDensity (fun s x => u.val (s, none) x)
    Integrable (fun x => g x * ρ x) ∧ (closedMassPair n u v).re = ∫ x, g x * ρ x := by
  intro ρ
  let W (s : Spins n) (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  let A (s : Spins n) (x : Positions n) := ⟪u.val (s, none) x, v.val (s, none) x⟫_ℂ
  have hInn (s : Spins n) : Integrable (A s) :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℂ) _ _
  have hAe (s : Spins n) : (fun x => (A s x).re) =ᵐ[volume] fun x => g x * W s x := by
    filter_upwards [hMass s] with x hx
    change (⟪u.val (s, none) x, v.val (s, none) x⟫_ℂ).re = _
    let z := u.val (s, none) x
    have hZ : g x • z = (g x : ℂ) • z := Complex.real_smul
    rw [hx, hZ, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hZ' : (⟪z, z⟫_ℂ).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
    exact congrArg (g x * ·) hZ'
  have hI (s : Spins n) : Integrable (fun x => g x * W s x) := (hInn s).re.congr (hAe s)
  have hDensity : (fun x => g x * ρ x) = fun x => ∑ s : Spins n, g x * W s x := by
    funext x
    exact Finset.mul_sum _ _ _
  refine ⟨?_, ?_⟩
  · rw [hDensity]
    exact integrable_finset_sum _ fun s _ => hI s
  rw [hDensity, integral_finset_sum _ (fun s _ => hI s), closedMassPair_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [MeasureTheory.L2.inner_def]
  change (∫ x, A s x).re = ∫ x, g x * W s x
  exact (integral_re (hInn s)).symm.trans (integral_congr_ae (hAe s))

set_option maxHeartbeats 600000 in
/-- Centring a real multiplier against a mass-one state makes the
corresponding closed vector mass-orthogonal to the original state. -/
theorem closedMassPair_re_centered_real_multiplier (u v : sobolevGraphClosure n)
    (g : Positions n → ℝ) (hu : closedMass u = 1)
    (hMass : ∀ s : Spins n, (v.val (s, none) : Positions n → ℂ) =ᵐ[volume]
      fun x => g x • u.val (s, none) x) :
    let μ := ∫ x, g x * spinMassDensity (fun s z => u.val (s, none) z) x
    (closedMassPair n u (v - (μ : ℂ) • u)).re = 0 := by
  intro μ
  have hMean : (closedMassPair n u v).re = μ :=
    (closedMassPair_re_eq_integral_real_multiplier u v g hMass).2
  have hLin : closedMassPair n u (v - (μ : ℂ) • u) =
      closedMassPair n u v - (μ : ℂ) * closedMassPair n u u := by
    rw [map_sub, map_smul, smul_eq_mul]
  have hDiag : (closedMassPair n u u).re = 1 := hu
  have hProd : ((μ : ℂ) * closedMassPair n u u).re = μ := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hDiag, mul_one, zero_mul, sub_zero]
  calc
    _ = (closedMassPair n u v).re - ((μ : ℂ) * closedMassPair n u u).re :=
      (congrArg Complex.re hLin).trans (Complex.sub_re _ _)
    _ = μ - μ := congrArg₂ (· - ·) hMean hProd
    _ = 0 := sub_self μ

/-- Two closed form-domain states representing the same mass entries
are the same closed state, including their weak derivatives. -/
theorem closedState_eq_of_massEntry_ae {u v : sobolevGraphClosure n}
    (h : ∀ s : Spins n, (u.val (s, none) : Positions n → ℂ) =ᵐ[volume]
      (v.val (s, none) : Positions n → ℂ)) : u = v := by
  apply formEmbedding_injective n
  apply Subtype.ext
  apply PiLp.ext
  intro s
  exact Lp.ext (h s)

end Isomerization
