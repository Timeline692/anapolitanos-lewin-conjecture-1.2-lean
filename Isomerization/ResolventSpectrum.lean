import Isomerization.FormResolvent
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open MeasureTheory ContinuousLinearMap
open scoped BigOperators

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Isomerization

theorem coulombFormResolvent_selfAdjoint (m : Molecule) (Y : Configuration m) (n : ℕ) :
    IsSelfAdjoint (coulombFormResolvent m Y n) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (coulombFormResolvent_inner m Y n)

/-- The weak solution controls the positive resolvent expectation. -/
theorem coulombFormResolvent_inner_lower (m : Molecule) (Y : Configuration m) (n : ℕ)
    (f : FermionHilbertL2 n) :
    ‖coulombWeakSolution m Y n f‖ ^ 2 / 2 ≤
      (inner ℂ (coulombFormResolvent m Y n f) f).re := by
  let u := coulombWeakSolution m Y n f
  change ‖u‖ ^ 2 / 2 ≤ (inner ℂ (formEmbedding n u) f).re
  rw [← coulombWeakSolution_spec m Y n f u]
  exact ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1

theorem coulombFormResolvent_positive (m : Molecule) (Y : Configuration m) (n : ℕ) :
    (coulombFormResolvent m Y n).IsPositive :=
  ⟨coulombFormResolvent_selfAdjoint m Y n,
    fun f => (by positivity : 0 ≤ ‖coulombWeakSolution m Y n f‖ ^ 2 / 2).trans
      (coulombFormResolvent_inner_lower m Y n f)⟩

theorem coulombFormResolvent_nonneg (m : Molecule) (Y : Configuration m) (n : ℕ) :
    0 ≤ coulombFormResolvent m Y n :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (coulombFormResolvent_positive m Y n)

/-- A normalized test state gives a nonzero vector in each physical L²
sector, including the vacuum. -/
theorem fermionHilbertL2_nontrivial (n : ℕ) : Nontrivial (FermionHilbertL2 n) := by
  obtain ⟨ψ, hψ⟩ := testState_nonempty n
  let u : FermionFormCore n := ⟨ψ, hψ.1, hψ.2.1⟩
  refine ⟨⟨fermionCoreToL2 n u, 0, fun hz => ?_⟩⟩
  have hs (s : Spins n) : (∫ x, ‖ψ s x‖ ^ 2) = 0 := by
    have hzero : ψ s =ᵐ[volume] (fun _ => 0) := by
      refine (fermionCoreToL2_coe u s).symm.trans ?_
      rw [hz]
      change ((0 : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] (fun _ => 0)
      exact Lp.coeFn_zero ℂ 2 volume
    calc
      _ = ∫ _ : Positions n, (0 : ℝ) := integral_congr_ae (hzero.mono fun x hx => by simp [hx])
      _ = _ := integral_zero _ _
  have hm := hψ.2.2
  simp only [mass, hs, Finset.sum_const_zero, zero_ne_one] at hm

theorem coulombFormResolvent_norm_pos (m : Molecule) (Y : Configuration m) (n : ℕ) :
    0 < ‖coulombFormResolvent m Y n‖ := by
  letI := fermionHilbertL2_nontrivial n
  have hR : coulombFormResolvent m Y n ≠ 0 := by
    intro h
    obtain ⟨u, v, huv⟩ := exists_pair_ne (FermionHilbertL2 n)
    apply huv
    apply coulombFormResolvent_injective m Y n
    simp [h]
  exact lt_of_le_of_ne' (ContinuousLinearMap.opNorm_nonneg _)
    (fun hn => hR ((ContinuousLinearMap.opNorm_zero_iff _).mp hn))

private theorem positive_operator_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H)
    (hT : T.IsPositive) :
    (spectrum ℝ T ⊆ Set.Icc 0 ‖T‖) ∧
      (spectrum ℂ T ⊆ Complex.ofReal '' Set.Icc 0 ‖T‖) ∧
      ‖T‖ ∈ spectrum ℝ T ∧ (‖T‖ : ℂ) ∈ spectrum ℂ T := by
  have hpos := (ContinuousLinearMap.nonneg_iff_isPositive T).mpr hT
  have hreal : spectrum ℝ T ⊆ Set.Icc 0 ‖T‖ := by
    intro r hr
    exact ⟨spectrum_nonneg_of_nonneg hpos hr,
      (Real.le_norm_self r).trans (spectrum.norm_le_norm_of_mem hr)⟩
  have hnorm := CStarAlgebra.norm_mem_spectrum_of_nonneg hpos
  refine ⟨hreal, ?_, hnorm, spectrum.algebraMap_mem ℂ hnorm⟩
  intro z hz
  have hrestrict : SpectrumRestricts T Complex.reCLM :=
    IsSelfAdjoint.spectrumRestricts hT.isSelfAdjoint
  obtain ⟨r, hr, heq⟩ := hrestrict.algebraMap_image.symm ▸ hz
  exact ⟨r, hreal hr, heq⟩

theorem coulombFormResolvent_spectrum_real_subset (m : Molecule) (Y : Configuration m) (n : ℕ) :
    spectrum ℝ (coulombFormResolvent m Y n) ⊆ Set.Icc 0 ‖coulombFormResolvent m Y n‖ := by
  letI := fermionHilbertL2_nontrivial n
  exact (positive_operator_spectrum (coulombFormResolvent m Y n)
    (coulombFormResolvent_positive m Y n)).1

/-- The complex spectrum lies on the nonnegative real interval bounded by
the operator norm. -/
theorem coulombFormResolvent_spectrum_subset (m : Molecule) (Y : Configuration m) (n : ℕ) :
    spectrum ℂ (coulombFormResolvent m Y n) ⊆
      Complex.ofReal '' Set.Icc 0 ‖coulombFormResolvent m Y n‖ := by
  letI := fermionHilbertL2_nontrivial n
  exact (positive_operator_spectrum (coulombFormResolvent m Y n)
    (coulombFormResolvent_positive m Y n)).2.1

theorem coulombFormResolvent_norm_mem_spectrum_real (m : Molecule) (Y : Configuration m) (n : ℕ) :
    ‖coulombFormResolvent m Y n‖ ∈ spectrum ℝ (coulombFormResolvent m Y n) := by
  letI := fermionHilbertL2_nontrivial n
  exact (positive_operator_spectrum (coulombFormResolvent m Y n)
    (coulombFormResolvent_positive m Y n)).2.2.1

theorem coulombFormResolvent_norm_mem_spectrum (m : Molecule) (Y : Configuration m) (n : ℕ) :
    (‖coulombFormResolvent m Y n‖ : ℂ) ∈ spectrum ℂ (coulombFormResolvent m Y n) := by
  letI := fermionHilbertL2_nontrivial n
  exact (positive_operator_spectrum (coulombFormResolvent m Y n)
    (coulombFormResolvent_positive m Y n)).2.2.2

end Isomerization
