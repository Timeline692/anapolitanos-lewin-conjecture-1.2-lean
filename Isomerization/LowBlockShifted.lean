import Isomerization.ShiftedCutoffLowMatrix
import Isomerization.LowBlockSixthOrder

open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-! ### The centred low block at the shifted energy

`ShiftedCutoffLowMatrix.norm_fullDecoupledAtShiftedEnergyPair_cutoff_sub_uncutMass_le`
already isolates the two pieces of the displacement term: the low block at the
reference threshold, and `shift` times the *untrucated* mass pairing, with the
cutoff defect entering only as `2 * δ + δ ^ 2`. This file turns that algebraic
identity into the rate the sixth-order Schur estimate consumes.

The point of going through that lemma instead of re-deriving the displacement is
that the identification "the energy displacement enters only multiplied by the
cutoff mass" is then *not* a new hypothesis: it is the conclusion of an existing
theorem. -/

/-- `2 * η + η ^ 2 ≤ 3 * η` once `η ≤ 1`, which is what the Gram gap of the
physical cutoff gives at threshold. -/
theorem two_mul_add_sq_le_three_mul {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    2 * η + η ^ 2 ≤ 3 * η := by
  nlinarith only [hη0, hη1]

/-- **The displacement term is one order smaller than the low block.**

With `|shift| ≤ I * r⁻¹` (the two-sided shift bound of
`OccupationGroundEnergyShift`) and cutoff defect `η = K * r⁻¹ ^ 7` (the Gram gap
of `LowBlockSixthOrder`), the product `|shift| * (2 * η + η ^ 2)` is
`O(r⁻⁸)`: the energy displacement and the cutoff mass defect are *multiplicative*,
so they cost one power more than either factor. -/
theorem abs_energyShift_mul_cutoffMassDefect_le_inv_eighth
    {shift I K η r : ℝ} (hr : 1 ≤ r) (hI : 0 ≤ I)
    (hshift : |shift| ≤ I * r⁻¹) (hη : η = K * r⁻¹ ^ 7)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    |shift| * (2 * η + η ^ 2) ≤ (3 * I * K) * r⁻¹ ^ 8 := by
  have hq : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hq0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hq.le
  have hdefect := two_mul_add_sq_le_three_mul hη0 hη1
  have hleft : 0 ≤ 2 * η + η ^ 2 := by nlinarith only [hη0]
  have hright : 0 ≤ I * r⁻¹ := mul_nonneg hI hq0
  calc |shift| * (2 * η + η ^ 2)
      ≤ (I * r⁻¹) * (3 * η) := mul_le_mul hshift hdefect hleft hright
    _ = 3 * I * K * (r⁻¹ * r⁻¹ ^ 7) := by rw [hη]; ring
    _ = (3 * I * K) * r⁻¹ ^ 8 := by ring

/-- **The centred low block at the shifted energy, at seventh order.**

This is the form the Schur threshold consumes: the exact shifted decoupled block,
minus the displacement term `(-(shift)) * ⟨J u, J v⟩`, is bounded by the
reference-threshold block plus `O(r⁻⁸)`. For normalised reference vectors
(`‖J u‖ ≤ 1`, `‖J v‖ ≤ 1`) the two pieces merge into a single `O(r⁻¹ ^ 7)`
bound with constant `Ad + 3 * I * K`.

`hdiag` is the reference-threshold diagonal bound; `LowBlockSixthOrder`
provides it from the physical cutoff for ground-pair tensors. -/
theorem norm_fullDecoupledAtShiftedEnergyPair_cutoff_le_inv_seventh
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (E shift : ℝ) (u v uR vR : fullProductFormDomain S)
    {Ad K I η r : ℝ} (hr : 1 ≤ r) (hI : 0 ≤ I)
    (hη : η = K * r⁻¹ ^ 7) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hu : ‖fullProductAmbientEmbedding S u - fullProductAmbientEmbedding S uR‖ ≤
      η * ‖fullProductAmbientEmbedding S u‖)
    (hv : ‖fullProductAmbientEmbedding S v - fullProductAmbientEmbedding S vR‖ ≤
      η * ‖fullProductAmbientEmbedding S v‖)
    (hnu : ‖fullProductAmbientEmbedding S u‖ ≤ 1)
    (hnv : ‖fullProductAmbientEmbedding S v‖ ≤ 1)
    (hshift : |shift| ≤ I * r⁻¹)
    (hdiag : ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E uR vR‖ ≤ Ad * r⁻¹ ^ 7) :
    ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (E + shift) uR vR -
        (-(shift : ℂ)) * inner ℂ (fullProductAmbientEmbedding S u)
          (fullProductAmbientEmbedding S v)‖ ≤
      (Ad + 3 * I * K) * r⁻¹ ^ 7 := by
  have hq : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hq0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hq.le
  have hq7 : (0 : ℝ) < r⁻¹ ^ 7 := pow_pos (inv_pos.mpr hq) 7
  have hK : 0 ≤ K := by
    have hpos : 0 ≤ K * r⁻¹ ^ 7 := hη ▸ hη0
    rcases lt_or_ge K 0 with h | h
    · exact absurd hpos (not_le.mpr (mul_neg_of_neg_of_pos h hq7))
    · exact h
  have hIK : 0 ≤ 3 * I * K := by nlinarith only [hI, hK]
  have hC8 : 0 ≤ (3 * I * K) * r⁻¹ ^ 8 := mul_nonneg hIK (pow_nonneg hq0 8)
  have hmain := norm_fullDecoupledAtShiftedEnergyPair_cutoff_sub_uncutMass_le
    m₁ Y₁ m₂ Y₂ S E shift u v uR vR hη0 hu hv
  have hscal := abs_energyShift_mul_cutoffMassDefect_le_inv_eighth hr hI hshift hη hη0 hη1
  have hdefect : 0 ≤ 2 * η + η ^ 2 := by nlinarith only [hη0]
  have hnorm : ‖fullProductAmbientEmbedding S u‖ * ‖fullProductAmbientEmbedding S v‖ ≤ 1 := by
    have h₁ : 0 ≤ ‖fullProductAmbientEmbedding S u‖ := norm_nonneg _
    have h₂ : 0 ≤ ‖fullProductAmbientEmbedding S v‖ := norm_nonneg _
    nlinarith only [hnu, hnv, h₁, h₂]
  have hnorm0 : 0 ≤ ‖fullProductAmbientEmbedding S u‖ * ‖fullProductAmbientEmbedding S v‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpow : r⁻¹ ^ 8 ≤ r⁻¹ ^ 7 := by
    have hle1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    have h := pow_le_pow_of_le_one hq0 hle1 (by norm_num : (7 : ℕ) ≤ 8)
    simpa using h
  have hstep : ((3 * I * K) * r⁻¹ ^ 8) *
      (‖fullProductAmbientEmbedding S u‖ * ‖fullProductAmbientEmbedding S v‖) ≤
      (3 * I * K) * r⁻¹ ^ 7 := by
    calc ((3 * I * K) * r⁻¹ ^ 8) *
          (‖fullProductAmbientEmbedding S u‖ * ‖fullProductAmbientEmbedding S v‖)
        ≤ ((3 * I * K) * r⁻¹ ^ 8) * 1 := mul_le_mul_of_nonneg_left hnorm hC8
      _ ≤ (3 * I * K) * r⁻¹ ^ 7 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left hpow hIK
  calc
    _ ≤ ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E uR vR‖ +
          |shift| * ((2 * η + η ^ 2) * ‖fullProductAmbientEmbedding S u‖ *
            ‖fullProductAmbientEmbedding S v‖) := hmain
    _ = ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E uR vR‖ +
          (|shift| * (2 * η + η ^ 2)) *
            (‖fullProductAmbientEmbedding S u‖ * ‖fullProductAmbientEmbedding S v‖) := by ring
    _ ≤ Ad * r⁻¹ ^ 7 + ((3 * I * K) * r⁻¹ ^ 8) *
            (‖fullProductAmbientEmbedding S u‖ * ‖fullProductAmbientEmbedding S v‖) := by
      refine add_le_add hdiag ?_
      exact mul_le_mul_of_nonneg_right hscal hnorm0
    _ ≤ Ad * r⁻¹ ^ 7 + (3 * I * K) * r⁻¹ ^ 7 := add_le_add_left hstep _
    _ = (Ad + 3 * I * K) * r⁻¹ ^ 7 := by ring

end Isomerization
