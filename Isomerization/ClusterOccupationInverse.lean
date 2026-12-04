import Isomerization.ClusterOccupationForm
import Isomerization.PhysicalFormInverse

open Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

def restrictOccupationForm (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (B : sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ) :
    OccupationFormSpace R c q →L⋆[ℂ] OccupationFormSpace R c q →L[ℂ] ℂ :=
  let j := (closedDirichletFormDomain (clusterOccupationSector R c q)).subtypeL
  ((B.flip.comp j).flip).comp j

theorem restrictOccupationForm_apply (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (B : sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ) (u v : OccupationFormSpace R c q) :
    restrictOccupationForm R c q B u v = B u.val v.val := rfl

private def completeOccupationFormSpace (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) :
    CompleteSpace (OccupationFormSpace R c q) := by
  let D := closedDirichletFormDomain (clusterOccupationSector R c q)
  have hClosed : IsClosed (D : Set (sobolevGraphClosure n)) := Submodule.isClosed_topologicalClosure _
  exact hClosed.isComplete.completeSpace_coe

private theorem shiftedElectronicPair_diag_add (m : Molecule) (Y : Configuration m)
    (C t : ℝ) (u : sobolevGraphClosure n) :
    (closedShiftedElectronicPair m Y n (C + t) u u).re =
      (closedShiftedElectronicPair m Y n C u u).re + t * closedMass u := by
  simp only [closedShiftedElectronicPair, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    closedMass]
  ring

private theorem coercive_occupationCommonShift (m : Molecule) (Y : Configuration m)
    (δ : ℝ) (u : sobolevGraphClosure n) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 + δ * closedMass u ≤
      (closedShiftedElectronicPair m Y n (coulombFormShift m n + δ) u u).re := by
  have hb := ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1
  change ‖u‖ ^ 2 / 2 ≤ (closedShiftedElectronicPair m Y n (coulombFormShift m n) u u).re at hb
  rw [shiftedElectronicPair_diag_add]
  linarith only [hb]

private theorem exists_commonForm_weakInverseComparison {D H : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : D →L[ℂ] H) (hJ : ‖J‖ ≤ 1) (F F₀ : D →L⋆[ℂ] D →L[ℂ] ℂ)
    (hInter : ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (F v v).re)
    (hDec : ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (F₀ v v).re)
    (hHerm : ∀ u v, conj (F u v) = F v u) (hHerm₀ : ∀ u v, conj (F₀ u v) = F₀ v u)
    {δ : ℝ} (hδ : 0 ≤ δ) (hDiff : ∀ u v, ‖F₀ u v - F u v‖ ≤ δ * ‖u‖ * ‖v‖) :
    ∃ U U₀ : H →L[ℂ] D,
      (∀ f v, F v (U f) = inner ℂ (J v) f) ∧ (∀ f v, F₀ v (U₀ f) = inner ℂ (J v) f) ∧
      ‖J.comp U - J.comp U₀‖ ≤ 4 * δ := by
  have hc : 0 < (1 / 2 : ℝ) := by norm_num
  refine ⟨coerciveWeakSolution J F hc hInter, coerciveWeakSolution J F₀ hc hDec,
    coerciveWeakSolution_spec J F hc hInter hHerm, coerciveWeakSolution_spec J F₀ hc hDec hHerm₀, ?_⟩
  change ‖coercivePhysicalInverse J F hc hInter - coercivePhysicalInverse J F₀ hc hDec‖ ≤ 4 * δ
  have hj2 : ‖J‖ ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hJ 2
  have hprod := mul_le_mul_of_nonneg_right hj2 hδ
  calc
    _ ≤ ‖J‖ ^ 2 * δ / ((1 / 2 : ℝ) * (1 / 2 : ℝ)) :=
      norm_coercivePhysicalInverse_sub_le_of_form_bound J F F₀ hc hc hInter hDec hδ hDiff
    _ ≤ 4 * δ := by norm_num at hprod ⊢; linarith only [hprod]

private theorem occupationShiftedInteraction_coercive (m : Molecule) (Y : Configuration m)
    {δ : ℝ} (hδ : 0 ≤ δ) (u : sobolevGraphClosure n) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      (closedShiftedElectronicPair m Y n (coulombFormShift m n + δ) u u).re := by
  have hm : 0 ≤ closedMass u := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  exact (le_add_of_nonneg_right (mul_nonneg hδ hm)).trans (coercive_occupationCommonShift m Y δ u)

set_option maxHeartbeats 1000000 in
private theorem occupationShiftedDecoupled_coercive (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {R d : ℝ} (hd : 0 < d) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (u : sobolevGraphClosure n) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (closedOccupationDecoupledPair m Y ν hd c q hsep hY
      (coulombFormShift m n + clusterCrossNormBound m n d) u u).re := by
  let δ := clusterCrossNormBound m n d
  let W := closedOccupationCrossPair m Y ν hd c q hsep hY
  have hW : (W u u).re ≤ δ * closedMass u := by
    rw [closedMass_eq_norm_sq_formEmbedding, pow_two, ← mul_assoc]
    exact (Complex.re_le_norm _).trans (norm_closedOccupationCrossPair_apply_le m Y ν hd c q hsep hY u u)
  simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, Complex.sub_re]
  exact (le_sub_iff_add_le).mpr ((add_le_add_left hW ((1 / 2 : ℝ) * ‖u‖ ^ 2)).trans
    (coercive_occupationCommonShift m Y δ u))

private theorem graphDifference_shiftedOccupation (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {R d : ℝ} (hd : 0 < d) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (C : ℝ) (u v : sobolevGraphClosure n) :
    ‖closedOccupationDecoupledPair m Y ν hd c q hsep hY C u v -
      closedShiftedElectronicPair m Y n C u v‖ ≤ clusterCrossNormBound m n d * ‖u‖ * ‖v‖ := by
  simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, sub_sub_cancel_left, norm_neg]
  exact norm_closedOccupationCrossPair_apply_le_graph m Y ν hd c q hsep hY u v

/-- The weak equations and physical norm bound for an interacting and
decoupled inverse pair at the common coercive shift. -/
def occupationShiftedInverseComparison (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {R d : ℝ} (hd : 0 < d) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) : Prop :=
    let δ := clusterCrossNormBound m n d
    let C := coulombFormShift m n + δ
    let J := occupationFormEmbedding R c q
    let F := restrictOccupationForm R c q (closedShiftedElectronicPair m Y n C)
    let F₀ := restrictOccupationForm R c q (closedOccupationDecoupledPair m Y ν hd c q hsep hY C)
    ∃ U U₀ : FermionHilbertL2 n →L[ℂ] OccupationFormSpace R c q,
      (∀ f v, F v (U f) = inner ℂ (J v) f) ∧
      (∀ f v, F₀ v (U₀ f) = inner ℂ (J v) f) ∧
      ‖J.comp U - J.comp U₀‖ ≤ 4 * δ

set_option maxHeartbeats 500000 in
/-- The actual interacting and decoupled weak inverses on the same occupation
domain have physical operator-norm difference at most four times the cross
potential bound, at one common positive shift. -/
theorem exists_occupationShiftedInverse_comparison (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {R d : ℝ} (hd : 0 < d) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) : occupationShiftedInverseComparison m Y ν hd c q hsep hY := by
  let δ := clusterCrossNormBound m n d
  let C := coulombFormShift m n + δ
  let J := occupationFormEmbedding R c q
  let F := restrictOccupationForm R c q (closedShiftedElectronicPair m Y n C)
  let F₀ := restrictOccupationForm R c q (closedOccupationDecoupledPair m Y ν hd c q hsep hY C)
  have hδ : 0 ≤ δ := by dsimp only [δ, clusterCrossNormBound]; positivity
  have hF (v : OccupationFormSpace R c q) : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (F v v).re := by
    simp only [F, restrictOccupationForm_apply]
    exact occupationShiftedInteraction_coercive m Y hδ v.val
  have hF₀ (v : OccupationFormSpace R c q) : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (F₀ v v).re := by
    simp only [F₀, restrictOccupationForm_apply]
    exact occupationShiftedDecoupled_coercive m Y ν hd c q hsep hY v.val
  have hHerm (u v : OccupationFormSpace R c q) : conj (F u v) = F v u := by
    simp only [F, restrictOccupationForm_apply]
    exact closedShiftedElectronicPair_hermitian m Y C u.val v.val
  have hHerm₀ (u v : OccupationFormSpace R c q) : conj (F₀ u v) = F₀ v u := by
    simp only [F₀, restrictOccupationForm_apply]
    exact closedOccupationDecoupledPair_hermitian m Y ν hd c q hsep hY C u.val v.val
  have hDiff (u v : OccupationFormSpace R c q) : ‖F₀ u v - F u v‖ ≤ δ * ‖u‖ * ‖v‖ := by
    simp only [F₀, F, restrictOccupationForm_apply]
    exact graphDifference_shiftedOccupation m Y ν hd c q hsep hY C u.val v.val
  have hJ : ‖J‖ ≤ 1 := norm_occupationFormEmbedding_le R c q
  have hinv := @exists_commonForm_weakInverseComparison (OccupationFormSpace R c q) (FermionHilbertL2 n)
    (inferInstanceAs (NormedAddCommGroup (OccupationFormSpace R c q)))
    (inferInstanceAs (InnerProductSpace ℂ (OccupationFormSpace R c q)))
    (completeOccupationFormSpace R c q)
    (inferInstanceAs (NormedAddCommGroup (FermionHilbertL2 n)))
    (inferInstanceAs (InnerProductSpace ℂ (FermionHilbertL2 n)))
    (inferInstanceAs (CompleteSpace (FermionHilbertL2 n)))
    J hJ F F₀ hF hF₀ hHerm hHerm₀ δ hδ hDiff
  unfold occupationShiftedInverseComparison
  exact hinv

end Isomerization
