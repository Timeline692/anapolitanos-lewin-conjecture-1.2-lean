import Isomerization.FullDecoupledForm
import Isomerization.ClusterCutoffGram

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 1700000 in
/-- On the cutoff low states, shifting the energy changes the decoupled
matrix by the physical Gram matrix. The error from restoring the uncut
Gram matrix is the relative clipping error times the absolute shift. -/
theorem norm_fullDecoupledAtShiftedEnergyPair_cutoff_sub_uncutMass_le
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (E shift : ℝ) (u v uR vR : fullProductFormDomain S) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ‖fullProductAmbientEmbedding S u - fullProductAmbientEmbedding S uR‖ ≤
      δ * ‖fullProductAmbientEmbedding S u‖)
    (hv : ‖fullProductAmbientEmbedding S v - fullProductAmbientEmbedding S vR‖ ≤
      δ * ‖fullProductAmbientEmbedding S v‖) :
    let J := fullProductAmbientEmbedding S
    ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (E + shift) uR vR -
      (-(shift : ℂ)) * inner ℂ (J u) (J v)‖ ≤
      ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E uR vR‖ +
        |shift| * ((2 * δ + δ ^ 2) * ‖J u‖ * ‖J v‖) := by
  let J := fullProductAmbientEmbedding S
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have hMass (x y : fullProductFormDomain S) : fullProductMassPair S x y = inner ℂ (J x) (J y) := rfl
  have hShift : fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (E + shift) uR vR -
      (-(shift : ℂ)) * inner ℂ (J u) (J v) =
      B uR vR - (shift : ℂ) * (inner ℂ (J uR) (J vR) - inner ℂ (J u) (J v)) := by
    change _ = fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E uR vR - _
    simp only [fullDecoupledAtEnergyPair_apply, hMass, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have hGram := norm_inner_sub_inner_le_of_relative_errors (J u) (J v) (J uR) (J vR) hδ hu hv
  have hGram' : ‖inner ℂ (J uR) (J vR) - inner ℂ (J u) (J v)‖ ≤
      (2 * δ + δ ^ 2) * ‖J u‖ * ‖J v‖ := by
    convert hGram using 1
    ring
  change ‖_ - (-(shift : ℂ)) * inner ℂ (J u) (J v)‖ ≤ ‖B uR vR‖ + _
  rw [hShift]
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hGram' (abs_nonneg _)

end Isomerization
