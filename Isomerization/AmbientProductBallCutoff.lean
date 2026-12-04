import Isomerization.ProductBallCutoffSplit
import Isomerization.SpinorProductTensor

open MeasureTheory Filter

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The concrete product-ball cutoff acting on ambient physical spinors. -/
def ambientScaledProductBallCutoff (c : Positions n) (R : ℝ) : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n :=
  ambientCutoffPhysical (scaledProductBallCutoff c R) (scaledProductBallCutoff_contDiff c R)
    (scaledProductBallCutoff_norm_le_one c R)

theorem ambientScaledProductBallCutoff_ae (c : Positions n) (R : ℝ) (u : FermionAmbientL2 n) (s : Spins n) :
    (ambientScaledProductBallCutoff c R u s : Positions n → ℂ) =ᵐ[volume]
      (fun x => scaledProductBallCutoff c R x • u s x) := by
  simp only [ambientScaledProductBallCutoff, ambientCutoffPhysical_apply]
  exact scalarMultiplierL2_ae _ (scaledProductBallCutoff_contDiff c R).continuous
    (scaledProductBallCutoff_norm_le_one c R) (u s)

theorem norm_ambientScaledProductBallCutoff_apply_le (c : Positions n) (R : ℝ) (u : FermionAmbientL2 n) :
    ‖ambientScaledProductBallCutoff c R u‖ ≤ ‖u‖ := by
  simpa only [ambientScaledProductBallCutoff, one_mul] using norm_ambientCutoffPhysical_le
    (scaledProductBallCutoff c R) (scaledProductBallCutoff_contDiff c R)
    (scaledProductBallCutoff_norm_le_one c R) zero_le_one u

/-- Exact factorization of the physical cutoff on an elementary ambient tensor. -/
theorem ambientScaledProductBallCutoff_spinorAmbientProduct (S : Finset (Fin n)) (c₁ c₂ : Spatial) (R : ℝ)
    (a : FermionAmbientL2 S.card) (b : FermionAmbientL2 (n - S.card)) :
    ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) R (spinorAmbientProduct S a b) =
      spinorAmbientProduct S (ambientScaledProductBallCutoff (fun _ => c₁) R a)
        (ambientScaledProductBallCutoff (fun _ => c₂) R b) := by
  let c (i : Fin n) := if i ∈ S then c₁ else c₂
  let a' := ambientScaledProductBallCutoff (fun _ : Fin S.card => c₁) R a
  let b' := ambientScaledProductBallCutoff (fun _ : Fin (n - S.card) => c₂) R b
  apply PiLp.ext
  intro s
  apply Lp.ext
  let e := electronicClusterFinSplit S
  let se := electronicClusterSpinSplit S s
  have hPres : MeasurePreserving e volume (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact measurePreserving_electronicClusterFinSplit S
  have hA := hPres.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Positions S.card)))
      (ν := (volume : Measure (Positions (n - S.card))))).ae
        (ambientScaledProductBallCutoff_ae (fun _ => c₁) R a se.1))
  have hB := hPres.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Positions S.card)))
      (ν := (volume : Measure (Positions (n - S.card))))).ae
        (ambientScaledProductBallCutoff_ae (fun _ => c₂) R b se.2))
  filter_upwards [ambientScaledProductBallCutoff_ae c R (spinorAmbientProduct S a b) s,
    spinorAmbientProduct_ae S a b s, spinorAmbientProduct_ae S a' b' s, hA, hB] with x hC hProd hProd' ha hb
  rw [hC, hProd, hProd']
  change scaledProductBallCutoff c R x • (a se.1 (e x).1 * b se.2 (e x).2) =
    a' se.1 (e x).1 * b' se.2 (e x).2
  change a' se.1 (e x).1 = _ at ha
  change b' se.2 (e x).2 = _ at hb
  rw [ha, hb, scaledProductBallCutoff_split S c₁ c₂ R x]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

end Isomerization
