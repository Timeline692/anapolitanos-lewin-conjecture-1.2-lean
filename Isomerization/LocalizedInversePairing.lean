import Isomerization.PhysicalMassResolvent

open ContinuousLinearMap

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1800000

variable {D E H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Dirichlet graph states whose physical values have zero low projection. -/
def localizedHighDomain (J : D →L[ℂ] H) (P : H →L[ℂ] H) : Submodule ℂ D :=
  LinearMap.ker (P.comp J).toLinearMap

/-- Correct the cutoff state in the graph by subtracting a lift of its low projection. -/
def localizedHighCorrection (J : D →L[ℂ] H) (P : H →L[ℂ] H) (L : H →L[ℂ] D)
    (hP : ∀ x, P (P x) = P x) (hL : ∀ x, J (L x) = P x) (v : D) :
    localizedHighDomain J P := by
  refine ⟨v - L (J v), ?_⟩
  change P (J (v - L (J v))) = 0
  rw [map_sub, hL, map_sub, hP, sub_self]

theorem localizedHighCorrection_physical (J : D →L[ℂ] H) (P : H →L[ℂ] H)
    (L : H →L[ℂ] D) (hP : ∀ x, P (P x) = P x) (hL : ∀ x, J (L x) = P x) (v : D) :
    J (localizedHighCorrection J P L hP hL v).val = J v - P (J v) := by
  change J (v - L (J v)) = _
  rw [map_sub, hL]

/-- A single cutoff tail also controls the source defect after applying the cutoff twice. -/
theorem norm_cutoffSquared_sub_le (T : H →L[ℂ] H) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) (s : H) :
    ‖T (T s) - s‖ ≤ 2 * ‖T s - s‖ := by
  have hsplit : T (T s) - s = T (T s - s) + (T s - s) := by
    rw [map_sub, sub_add_sub_cancel]
  rw [hsplit, two_mul]
  exact (norm_add_le _ _).trans (add_le_add_right (hT _) _)

/-- The low component of a truncated source comes from its cutoff tail
and the change of low projection. -/
theorem norm_lowProjection_cutoff_le_of_projectionDifference (P P₀ T : H →L[ℂ] H)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (s : H) (hs : P₀ s = 0) :
    ‖P (T s)‖ ≤ ‖T s - s‖ + ‖P - P₀‖ * ‖s‖ := by
  have hsplit : P (T s) = P (T s - s) + (P - P₀) s := by
    rw [map_sub, ContinuousLinearMap.sub_apply, hs, sub_zero, sub_add_cancel]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (hP _) ((P - P₀).le_opNorm s))

theorem norm_localizedSourceDefects_le (P P₀ T : H →L[ℂ] H)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {η : ℝ}
    (hη : ‖P₀ - P‖ ≤ η) (s : H) (hs : P₀ s = 0) :
    ‖T (T s) - s‖ + ‖P (T s)‖ ≤ 3 * ‖T s - s‖ + η * ‖s‖ := by
  have hClose : ‖P - P₀‖ ≤ η := by rwa [norm_sub_rev]
  calc
    _ ≤ 2 * ‖T s - s‖ + (‖T s - s‖ + ‖P - P₀‖ * ‖s‖) :=
      add_le_add (norm_cutoffSquared_sub_le T hT s)
        (norm_lowProjection_cutoff_le_of_projectionDifference P P₀ T hP s hs)
    _ ≤ 2 * ‖T s - s‖ + (‖T s - s‖ + η * ‖s‖) :=
      add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right hClose (norm_nonneg s)) _) _
    _ = _ := by ring

private theorem norm_sub_lowProjection_le (P : H →L[ℂ] H)
    (hP : ∀ x, P (P x) = P x)
    (hSym : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) (x : H) :
    ‖x - P x‖ ≤ ‖x‖ := by
  let q := x - P x
  change ‖q‖ ≤ _
  have hq : P q = 0 := by simp only [q, map_sub, hP, sub_self]
  have horth : inner ℂ q (P x) = 0 := by rw [← hSym, hq, inner_zero_left]
  have hi : inner ℂ q q = inner ℂ q x := by
    change inner ℂ q (x - P x) = _
    rw [inner_sub_right, horth, sub_zero]
  have hsq : ‖q‖ ^ 2 ≤ ‖q‖ * ‖x‖ := by
    calc
      ‖q‖ ^ 2 = (inner ℂ q q).re := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
      _ ≤ _ := by rw [hi]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hzero : ‖q‖ = 0
  · simp [hzero]
  have hpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith only [hsq]

private theorem norm_localizedWeakError_le (J : D →L[ℂ] H) (P : H →L[ℂ] H)
    (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {g ε : ℝ} (hg : 0 < g) (hε : 0 ≤ ε)
    (hGap : ∀ w : localizedHighDomain J P, g * ‖J w.val‖ ^ 2 ≤ (B w.val w.val).re)
    (u v : localizedHighDomain J P) (f : H)
    (hSolve : ∀ w : localizedHighDomain J P, B w.val u.val = inner ℂ (J w.val) f)
    (hRes : ∀ w : localizedHighDomain J P,
      ‖B w.val v.val - inner ℂ (J w.val) f‖ ≤ ε * ‖J w.val‖) :
    ‖J u.val - J v.val‖ ≤ ε / g := by
  let d : localizedHighDomain J P := v - u
  let x := J d.val
  have hx : x = J v.val - J u.val := by simp [x, d]
  have hform : B d.val d.val = B d.val v.val - inner ℂ x f := by
    change B d.val (v.val - u.val) = _
    rw [map_sub, hSolve d]
  have hMul : g * ‖x‖ ^ 2 ≤ ε * ‖x‖ := by
    apply (hGap d).trans
    rw [hform]
    exact (Complex.re_le_norm _).trans (hRes d)
  have hbound : ‖x‖ ≤ ε / g := by
    by_cases hzero : ‖x‖ = 0
    · rw [hzero]; exact div_nonneg hε hg.le
    have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    apply (le_div_iff₀ hg).mpr
    apply (mul_le_mul_iff_right₀ hpos).mp
    nlinarith only [hMul]
  rw [norm_sub_rev, ← hx]
  exact hbound

/-- Compare localized and full weak inverses only on the two specified sources.
The two form errors account for the cutoff residual and the graph correction. -/
theorem norm_localizedInversePairing_sub_le_of_physicalBound
    (J : E →L[ℂ] H) (JD : D →L[ℂ] H)
    (BD : D →L⋆[ℂ] D →L[ℂ] ℂ)
    (U : H →L[ℂ] E) (F : E →L[ℂ] D) (T P : H →L[ℂ] H) (L : H →L[ℂ] D)
    (UR : H →L[ℂ] localizedHighDomain JD P)
    {g gR εCut εLow : ℝ} (hgR : 0 < gR)
    (hεCut : 0 ≤ εCut) (hεLow : 0 ≤ εLow)
    (hFull : ‖J.comp U‖ ≤ g⁻¹)
    (hGapR : ∀ w : localizedHighDomain JD P, gR * ‖JD w.val‖ ^ 2 ≤ (BD w.val w.val).re)
    (hSolveR : ∀ f (w : localizedHighDomain JD P), BD w.val (UR f).val = inner ℂ (JD w.val) f)
    (hCut : ∀ x, JD (F x) = T (J x))
    (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hContract : ∀ x, ‖T x‖ ≤ ‖x‖)
    (hP : ∀ x, P (P x) = P x)
    (hPSym : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hL : ∀ x, JD (L x) = P x)
    (s t : H)
    (hRes : ∀ w : localizedHighDomain JD P,
      ‖BD w.val (F (U t)) - inner ℂ (JD w.val) (T t)‖ ≤ εCut * ‖JD w.val‖ * ‖t‖)
    (hLow : ∀ w : localizedHighDomain JD P,
      ‖BD w.val (L (JD (F (U t))))‖ ≤ εLow * ‖JD w.val‖ * ‖t‖) :
    ‖inner ℂ (T s - P (T s)) (JD (UR (T t)).val) - inner ℂ s (J (U t))‖ ≤
      (((εCut + εLow) / gR) * ‖s‖ + (‖T (T s) - s‖ + ‖P (T s)‖) * g⁻¹) * ‖t‖ := by
  let x := J (U t)
  let v := localizedHighCorrection JD P L hP hL (F (U t))
  let q := T s - P (T s)
  have hv : JD v.val = T x - P (T x) := by
    rw [localizedHighCorrection_physical, hCut]
  have hResid (w : localizedHighDomain JD P) :
      ‖BD w.val v.val - inner ℂ (JD w.val) (T t)‖ ≤
        ((εCut + εLow) * ‖t‖) * ‖JD w.val‖ := by
    change ‖BD w.val (F (U t) - L (JD (F (U t)))) - _‖ ≤ _
    rw [map_sub, sub_right_comm]
    calc
      _ ≤ ‖BD w.val (F (U t)) - inner ℂ (JD w.val) (T t)‖ +
        ‖BD w.val (L (JD (F (U t))))‖ := norm_sub_le _ _
      _ ≤ εCut * ‖JD w.val‖ * ‖t‖ + εLow * ‖JD w.val‖ * ‖t‖ :=
        add_le_add (hRes w) (hLow w)
      _ = _ := by ring
  have hErr : ‖JD (UR (T t)).val - JD v.val‖ ≤
      ((εCut + εLow) * ‖t‖) / gR :=
    norm_localizedWeakError_le JD P BD hgR
      (mul_nonneg (add_nonneg hεCut hεLow) (norm_nonneg _))
      (fun w => hGapR w) (UR (T t)) v (T t) (hSolveR (T t)) hResid
  have hqNorm : ‖q‖ ≤ ‖s‖ :=
    (norm_sub_lowProjection_le P hP hPSym (T s)).trans (hContract s)
  have hxNorm : ‖x‖ ≤ g⁻¹ * ‖t‖ :=
    ((J.comp U).le_opNorm t).trans (mul_le_mul_of_nonneg_right hFull (norm_nonneg _))
  have hqP : P q = 0 := by simp only [q, map_sub, hP, sub_self]
  have htransfer :
      inner ℂ q (JD v.val) - inner ℂ s x =
        inner ℂ (T (T s) - s) x - inner ℂ (P (T s)) (T x) := by
    rw [hv, inner_sub_right, ← hPSym, hqP, inner_zero_left, sub_zero]
    rw [show inner ℂ q (T x) =
      inner ℂ (T s) (T x) - inner ℂ (P (T s)) (T x) from inner_sub_left _ _ _]
    rw [← hT, inner_sub_left]
    abel
  have hPairError :
      ‖inner ℂ q (JD (UR (T t)).val) - inner ℂ q (JD v.val)‖ ≤
        ‖s‖ * (((εCut + εLow) * ‖t‖) / gR) := by
    rw [← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul hqNorm hErr (norm_nonneg _) (norm_nonneg _))
  have hTransferBound : ‖inner ℂ q (JD v.val) - inner ℂ s x‖ ≤
      ‖T (T s) - s‖ * (g⁻¹ * ‖t‖) + ‖P (T s)‖ * (g⁻¹ * ‖t‖) := by
    rw [htransfer]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hxNorm (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((hContract x).trans hxNorm) (norm_nonneg _))))
  change ‖inner ℂ q (JD (UR (T t)).val) - inner ℂ s x‖ ≤ _
  rw [← sub_add_sub_cancel (inner ℂ q (JD (UR (T t)).val)) (inner ℂ q (JD v.val)) (inner ℂ s x)]
  refine (norm_add_le _ _).trans ((add_le_add hPairError hTransferBound).trans ?_)
  simp only [div_eq_mul_inv]
  ring_nf
  exact le_rfl

theorem norm_localizedInversePairing_sub_le
    (J : E →L[ℂ] H) (JD : D →L[ℂ] H)
    (B : E →L⋆[ℂ] E →L[ℂ] ℂ) (BD : D →L⋆[ℂ] D →L[ℂ] ℂ)
    (U : H →L[ℂ] E) (F : E →L[ℂ] D) (T P : H →L[ℂ] H) (L : H →L[ℂ] D)
    (UR : H →L[ℂ] localizedHighDomain JD P)
    {g gR εCut εLow a b : ℝ} (hg : 0 < g) (hgR : 0 < gR)
    (hεCut : 0 ≤ εCut) (hεLow : 0 ≤ εLow) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hGap : ∀ u, g * ‖J u‖ ^ 2 ≤ (B u u).re)
    (hGapR : ∀ w : localizedHighDomain JD P, gR * ‖JD w.val‖ ^ 2 ≤ (BD w.val w.val).re)
    (hSolve : ∀ f w, B w (U f) = inner ℂ (J w) f)
    (hSolveR : ∀ f (w : localizedHighDomain JD P), BD w.val (UR f).val = inner ℂ (JD w.val) f)
    (hCut : ∀ x, JD (F x) = T (J x))
    (hT : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hContract : ∀ x, ‖T x‖ ≤ ‖x‖)
    (hP : ∀ x, P (P x) = P x)
    (hPSym : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hL : ∀ x, JD (L x) = P x)
    (s t : H)
    (hRes : ∀ w : localizedHighDomain JD P,
      ‖BD w.val (F (U t)) - inner ℂ (JD w.val) (T t)‖ ≤ εCut * ‖JD w.val‖ * ‖t‖)
    (hLow : ∀ w : localizedHighDomain JD P,
      ‖BD w.val (L (JD (F (U t))))‖ ≤ εLow * ‖JD w.val‖ * ‖t‖)
    (hLowSource : ‖P (T s)‖ ≤ a * ‖s‖) (hTail : ‖T (T s) - s‖ ≤ b * ‖s‖) :
    ‖inner ℂ (T s - P (T s)) (JD (UR (T t)).val) - inner ℂ s (J (U t))‖ ≤
      ((εCut + εLow) / gR + (a + b) / g) * ‖s‖ * ‖t‖ := by
  have hFull := norm_physicalWeakInverse_le_of_massGap J B U hg hGap hSolve
  refine (norm_localizedInversePairing_sub_le_of_physicalBound J JD BD U F T P L UR
    hgR hεCut hεLow hFull hGapR hSolveR hCut hT hContract hP hPSym hL s t hRes hLow).trans ?_
  calc
    _ ≤ (((εCut + εLow) / gR) * ‖s‖ + (b * ‖s‖ + a * ‖s‖) * g⁻¹) * ‖t‖ :=
      mul_le_mul_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_right
        (add_le_add hTail hLowSource) (inv_nonneg.mpr hg.le)) _) (norm_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- Combine inverse-radius bounds on the two residuals and the two source defects. -/
theorem localizedInversePairing_rate {V : Type*} [SeminormedAddCommGroup V] {z : ℂ} (s t : V)
    {R g gR εCut εLow a b CCut CLow CA CB : ℝ}
    (hg : 0 < g) (hgR : 0 < gR)
    (hεCut : εCut ≤ CCut / R) (hεLow : εLow ≤ CLow / R)
    (ha : a ≤ CA / R) (hb : b ≤ CB / R)
    (hEstimate : ‖z‖ ≤ ((εCut + εLow) / gR + (a + b) / g) * ‖s‖ * ‖t‖) :
    ‖z‖ ≤ (((CCut + CLow) / gR + (CA + CB) / g) / R) * ‖s‖ * ‖t‖ := by
  refine hEstimate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _)) (norm_nonneg _))
  calc
    _ ≤ (CCut / R + CLow / R) / gR + (CA / R + CB / R) / g :=
      add_le_add (div_le_div_of_nonneg_right (add_le_add hεCut hεLow) hgR.le)
        (div_le_div_of_nonneg_right (add_le_add ha hb) hg.le)
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- The high-space solve depends only on the high component of its source. -/
theorem localizedWeakInverse_physical_eq_sub_lowProjection (J : D →L[ℂ] H)
    (P : H →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ)
    (U : H →L[ℂ] localizedHighDomain J P) {g : ℝ} (hg : 0 < g)
    (hGap : ∀ w : localizedHighDomain J P, g * ‖J w.val‖ ^ 2 ≤ (B w.val w.val).re)
    (hSolve : ∀ f (w : localizedHighDomain J P), B w.val (U f).val = inner ℂ (J w.val) f)
    (hPSym : ∀ x y, inner ℂ (P x) y = inner ℂ x (P y)) (f : H) :
    J (U (f - P f)).val = J (U f).val := by
  have hNorm := norm_localizedWeakError_le J P B hg (ε := 0) le_rfl
    hGap (U f) (U (f - P f)) f (hSolve f) (fun w => by
      have hw : P (J w.val) = 0 := w.property
      rw [hSolve, inner_sub_right, ← hPSym, hw, inner_zero_left]
      simp)
  exact (sub_eq_zero.mp ((norm_le_zero_iff.mp (by simpa only [zero_div] using hNorm)))).symm

end Isomerization
