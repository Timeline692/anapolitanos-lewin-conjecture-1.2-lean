import Isomerization.PhysicalLowSchur

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

/-- A weak solution for one low vector suffices to identify its Schur diagonal.
In particular, no choice of physical source on the whole low space is needed. -/
theorem physicalSchurDiagonal_eq_sub_of_weakSolution
    {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : D →L[ℂ] H) (K : Submodule ℂ H) (L : K →L[ℂ] D)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (hF : ∀ u v, conj (F u v) = F v u)
    {g : ℝ} (hg : 0 < g) (hG : ∀ w : physicalLowComplementFormDomain J K,
      g * ‖w‖ ^ 2 ≤ (physicalSchurComplementPair J K F w w).re)
    (p : K) (z : physicalLowComplementFormDomain J K)
    (hz : ∀ w : physicalLowComplementFormDomain J K, F w.val z.val = F w.val (L p)) :
    physicalSchurPair J K L F hg hG p p = F (L p) (L p) - F z.val z.val := by
  let Q := physicalLowComplementFormDomain J K
  let v := coerciveFormInverse (physicalSchurComplementPair J K F) hg hG
    (physicalSchurCrossSource J K L F p)
  have hv (w : Q) : F w.val v.val = F w.val (L p) := by
    have h := physicalSchurLift_annihilates_complement J K L F hg hG hF p w
    change F w.val (L p - v.val) = 0 at h
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hvz : v = z := by
    let w : Q := v - z
    have hZero : physicalSchurComplementPair J K F w w = 0 := by
      change F w.val (v.val - z.val) = 0
      rw [map_sub, hv w, hz w, sub_self]
    have hNonpos := hG w
    rw [hZero, Complex.zero_re] at hNonpos
    by_contra hNe
    exact (not_lt_of_ge hNonpos) (mul_pos hg (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hNe)) 2))
  have hCross : F (L p) z.val = F z.val z.val := calc
    _ = conj (F z.val (L p)) := (hF z.val (L p)).symm
    _ = conj (F z.val z.val) := congrArg (starRingEnd ℂ) (hz z).symm
    _ = _ := hF z.val z.val
  rw [physicalSchurPair_eq_form_lift]
  change F (L p) (L p - v.val) = _
  rw [map_sub, hvz, hCross]

end Isomerization
