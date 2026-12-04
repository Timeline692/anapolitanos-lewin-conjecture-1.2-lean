import Isomerization.FixedComplementSchur
import Isomerization.VariationalEigenstate

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The part of a graph form domain physically orthogonal to the low space. -/
def physicalLowComplementFormDomain (J : D →L[ℂ] H) (K : Submodule ℂ H) : Submodule ℂ D :=
  Kᗮ.comap J.toLinearMap

theorem isClosed_physicalLowComplementFormDomain (J : D →L[ℂ] H) (K : Submodule ℂ H) :
    IsClosed (physicalLowComplementFormDomain J K : Set D) :=
  K.isClosed_orthogonal.preimage J.continuous

instance (J : D →L[ℂ] H) (K : Submodule ℂ H) [CompleteSpace D] :
    CompleteSpace (physicalLowComplementFormDomain J K) :=
  (isClosed_physicalLowComplementFormDomain J K).completeSpace_coe

section Split

variable (J : D →L[ℂ] H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]
  (L : K →L[ℂ] D) (hL : ∀ p : K, J (L p) = p.val)

/-- The graph remainder after removing the lifted physical low projection. -/
def physicalLowGraphRemainder : D →L[ℂ] physicalLowComplementFormDomain J K :=
  (ContinuousLinearMap.id ℂ D - L.comp (K.orthogonalProjection.comp J)).codRestrict _ fun u => by
    change J (u - L (K.orthogonalProjection (J u))) ∈ Kᗮ
    rw [map_sub, hL, Submodule.coe_orthogonalProjection_apply]
    exact K.sub_starProjection_mem_orthogonal (J u)

/-- A continuous graph lift of the physical low space gives a continuous
direct-sum splitting of the graph form domain. -/
def physicalLowGraphSplitting : D ≃L[ℂ] K × physicalLowComplementFormDomain J K := by
  let Q := physicalLowComplementFormDomain J K
  let low := K.orthogonalProjection.comp J
  let left : D →L[ℂ] K × Q := low.prod (physicalLowGraphRemainder J K L hL)
  let right : (K × Q) →L[ℂ] D :=
    L.comp (ContinuousLinearMap.fst ℂ K Q) + Q.subtypeL.comp (ContinuousLinearMap.snd ℂ K Q)
  refine ContinuousLinearEquiv.equivOfInverse left right ?_ ?_
  · intro u
    change L (low u) + (u - L (low u)) = u
    abel
  · rintro ⟨p, q⟩
    have hq : K.orthogonalProjection (J q.val) = 0 :=
      K.orthogonalProjection_eq_zero_iff.mpr q.property
    have hl : low (L p + q.val) = p := by
      change K.orthogonalProjection (J (L p + q.val)) = p
      rw [map_add, map_add, hL, K.orthogonalProjection_mem_subspace_eq_self, hq, add_zero]
    apply Prod.ext
    · exact hl
    · apply Subtype.ext
      change L p + q.val - L (low (L p + q.val)) = q.val
      rw [hl, add_sub_cancel_left]

theorem physicalLowGraphSplitting_symm_apply
    (p : K) (q : physicalLowComplementFormDomain J K) :
    (physicalLowGraphSplitting J K L hL).symm (p, q) = L p + q.val := rfl

end Split

section Schur

variable [CompleteSpace D]
variable (J : D →L[ℂ] H) (K : Submodule ℂ H) (L : K →L[ℂ] D)
  (F : D →L⋆[ℂ] D →L[ℂ] ℂ)

local notation "Q" => (physicalLowComplementFormDomain J K)

def physicalSchurLowPair : K →L⋆[ℂ] K →L[ℂ] ℂ :=
  ((F.flip.comp L).flip).comp L

def physicalSchurComplementPair : Q →L⋆[ℂ] Q →L[ℂ] ℂ :=
  let j := (physicalLowComplementFormDomain J K).subtypeL
  ((F.flip.comp j).flip).comp j

/-- The off-diagonal low-to-complement form, represented as a Riesz source
in the graph Hilbert norm of the complement. -/
def physicalSchurCrossSource : K →L[ℂ] Q :=
  (adjoint (𝕜 := ℂ) (physicalLowComplementFormDomain J K).subtypeL).comp
    ((continuousLinearMapOfBilin F).comp L)

theorem physicalSchurCrossSource_inner (p : K) (q : Q) :
    inner ℂ (physicalSchurCrossSource J K L F p) q = F (L p) q.val := by
  change inner ℂ (adjoint (𝕜 := ℂ) (physicalLowComplementFormDomain J K).subtypeL
    ((continuousLinearMapOfBilin F) (L p))) q = _
  rw [adjoint_inner_left, continuousLinearMapOfBilin_apply]
  rfl

private theorem physicalSchurCrossSource_inner_rev (hF : ∀ u v, conj (F u v) = F v u)
    (p : K) (q : Q) : inner ℂ q (physicalSchurCrossSource J K L F p) = F q.val (L p) := by
  rw [← inner_conj_symm, physicalSchurCrossSource_inner, hF]

omit [CompleteSpace D] in
private theorem physicalSchurComplementPair_hermitian (hF : ∀ u v, conj (F u v) = F v u)
    (p q : Q) : conj (physicalSchurComplementPair J K F p q) = physicalSchurComplementPair J K F q p :=
  hF p.val q.val

variable {g : ℝ} (hg : 0 < g)
  (hG : ∀ q : physicalLowComplementFormDomain J K, g * ‖q‖ ^ 2 ≤ (physicalSchurComplementPair J K F q q).re)

/-- The exact Schur pairing on the physical low space. -/
def physicalSchurPair : K →L⋆[ℂ] K →L[ℂ] ℂ :=
  physicalSchurLowPair K L F - complementPhysicalPair (physicalSchurCrossSource J K L F)
    (coerciveFormInverse (physicalSchurComplementPair J K F) hg hG)

/-- The full vector whose complementary component is obtained by the
coercive complementary inverse. -/
def physicalSchurLift (p : K) : D :=
  L p - (coerciveFormInverse (physicalSchurComplementPair J K F) hg hG
    (physicalSchurCrossSource J K L F p)).val

theorem physicalSchurPair_eq_form_lift (r p : K) :
    physicalSchurPair J K L F hg hG r p = F (L r) (physicalSchurLift J K L F hg hG p) := by
  simp only [physicalSchurPair, ContinuousLinearMap.sub_apply, complementPhysicalPair_apply,
    physicalSchurCrossSource_inner, physicalSchurLift, map_sub]
  rfl

theorem physicalSchurLift_annihilates_complement (hF : ∀ u v, conj (F u v) = F v u)
    (p : K) (q : Q) : F q.val (physicalSchurLift J K L F hg hG p) = 0 := by
  let w := coerciveFormInverse (physicalSchurComplementPair J K F) hg hG
    (physicalSchurCrossSource J K L F p)
  have h : F q.val w.val = inner ℂ q (physicalSchurCrossSource J K L F p) :=
    coerciveFormInverse_weak (physicalSchurComplementPair J K F) hg hG
      (physicalSchurComplementPair_hermitian J K F hF) (physicalSchurCrossSource J K L F p) q
  change F q.val (L p - w.val) = 0
  rw [map_sub]
  rw [h, physicalSchurCrossSource_inner_rev J K L F hF, sub_self]

theorem physicalSchurPair_eq_lift_pair (hF : ∀ u v, conj (F u v) = F v u) (r p : K) :
    physicalSchurPair J K L F hg hG r p =
      F (physicalSchurLift J K L F hg hG r) (physicalSchurLift J K L F hg hG p) := by
  let w := coerciveFormInverse (physicalSchurComplementPair J K F) hg hG
    (physicalSchurCrossSource J K L F r)
  rw [physicalSchurPair_eq_form_lift]
  change F (L r) (physicalSchurLift J K L F hg hG p) =
    F (L r - w.val) (physicalSchurLift J K L F hg hG p)
  rw [map_sub, ContinuousLinearMap.sub_apply,
    physicalSchurLift_annihilates_complement J K L F hg hG hF p w, sub_zero]

theorem physicalSchurPair_hermitian (hF : ∀ u v, conj (F u v) = F v u) (r p : K) :
    conj (physicalSchurPair J K L F hg hG r p) = physicalSchurPair J K L F hg hG p r := by
  rw [physicalSchurPair_eq_lift_pair J K L F hg hG hF r p,
    physicalSchurPair_eq_lift_pair J K L F hg hG hF p r, hF]

private theorem physicalSchurPair_diag_re (p : K) :
    (physicalSchurPair J K L F hg hG p p).re =
      realSchurReduced (physicalSchurLowPair K L F) (physicalSchurCrossSource J K L F)
        (coerciveFormInverse (physicalSchurComplementPair J K F) hg hG) p := by
  simp only [physicalSchurPair, ContinuousLinearMap.sub_apply, complementPhysicalPair_apply,
    realSchurReduced, Complex.sub_re]
  rw [← inner_conj_symm (physicalSchurCrossSource J K L F p), Complex.conj_re]

private theorem physicalSchurBlock_diag (hF : ∀ u v, conj (F u v) = F v u) (p : K) (q : Q) :
    (F (L p + q.val) (L p + q.val)).re =
      realSchurBlock (physicalSchurLowPair K L F) (physicalSchurCrossSource J K L F)
        (physicalSchurComplementPair J K F) p q := by
  have hcross : (F (L p) q.val).re = (inner ℂ q (physicalSchurCrossSource J K L F p)).re := by
    rw [← physicalSchurCrossSource_inner J K L F, ← inner_conj_symm q, Complex.conj_re]
  change (F (L p + q.val) (L p + q.val)).re =
    (F (L p) (L p)).re + 2 * (inner ℂ q (physicalSchurCrossSource J K L F p)).re + (F q.val q.val).re
  simp only [map_add, ContinuousLinearMap.add_apply, Complex.add_re, hcross,
    ← physicalSchurCrossSource_inner_rev J K L F hF p q]
  ring

variable [K.HasOrthogonalProjection] (hL : ∀ p : K, J (L p) = p.val)

include hL

theorem physicalSchurPair_nonneg_iff (hF : ∀ u v, conj (F u v) = F v u) :
    (∀ u, 0 ≤ (F u u).re) ↔ ∀ p, 0 ≤ (physicalSchurPair J K L F hg hG p p).re := by
  have hBlock := realSchurBlock_nonneg_iff (physicalSchurLowPair K L F) (physicalSchurCrossSource J K L F)
    (physicalSchurComplementPair J K F) hg hG (physicalSchurComplementPair_hermitian J K F hF)
  constructor
  · intro h p
    rw [physicalSchurPair_diag_re]
    exact hBlock.mp (fun p q => (physicalSchurBlock_diag J K L F hF p q) ▸ h (L p + q.val)) p
  · intro h u
    obtain ⟨⟨p, q⟩, rfl⟩ := (physicalLowGraphSplitting J K L hL).symm.surjective u
    rw [physicalLowGraphSplitting_symm_apply, physicalSchurBlock_diag J K L F hF]
    exact hBlock.mpr (fun p => (physicalSchurPair_diag_re J K L F hg hG p) ▸ h p) p q

/-- The reduced kernel corresponds exactly to the full weak kernel on
lifted low states. -/
theorem physicalSchurPair_kernel_iff (hF : ∀ u v, conj (F u v) = F v u) (p : K) :
    (∀ r, physicalSchurPair J K L F hg hG r p = 0) ↔
      ∀ v, F v (physicalSchurLift J K L F hg hG p) = 0 := by
  constructor
  · intro h v
    obtain ⟨⟨r, q⟩, rfl⟩ := (physicalLowGraphSplitting J K L hL).symm.surjective v
    rw [physicalLowGraphSplitting_symm_apply, map_add, ContinuousLinearMap.add_apply,
      ← physicalSchurPair_eq_form_lift J K L F hg hG,
      h r, physicalSchurLift_annihilates_complement J K L F hg hG hF, add_zero]
  · intro h r
    rw [physicalSchurPair_eq_form_lift]
    exact h (L r)

set_option maxHeartbeats 1000000 in
/-- A nonnegative shifted form with a normalized zero vector has a
nonnegative Schur pair with nontrivial kernel, and conversely. -/
theorem physicalSchurPair_ground_threshold_iff (hF : ∀ u v, conj (F u v) = F v u) :
    ((∀ u, 0 ≤ (F u u).re) ∧ ∃ u, ‖J u‖ = 1 ∧ (F u u).re = 0) ↔
      (∀ p, 0 ≤ (physicalSchurPair J K L F hg hG p p).re) ∧
        ∃ p : K, p ≠ 0 ∧ ∀ r, physicalSchurPair J K L F hg hG r p = 0 := by
  have hNonneg := physicalSchurPair_nonneg_iff J K L F hg hG hL hF
  constructor
  · rintro ⟨hpos, u, hu, hz⟩
    have hNull (v : D) : F v u = 0 := hermitianForm_pair_eq_zero_of_diag_zero F hF hpos u v hz
    obtain ⟨⟨p, q⟩, rfl⟩ := (physicalLowGraphSplitting J K L hL).symm.surjective u
    simp only [physicalLowGraphSplitting_symm_apply] at hu hNull
    let w := coerciveFormInverse (physicalSchurComplementPair J K F) hg hG
      (physicalSchurCrossSource J K L F p)
    have hq (v : Q) : physicalSchurComplementPair J K F v (q + w) = 0 := by
      have hW := coerciveFormInverse_weak (physicalSchurComplementPair J K F) hg hG
        (physicalSchurComplementPair_hermitian J K F hF) (physicalSchurCrossSource J K L F p) v
      rw [map_add, show physicalSchurComplementPair J K F v w = _ from hW,
        physicalSchurCrossSource_inner_rev J K L F hF]
      change F v.val q.val + F v.val (L p) = 0
      rw [add_comm, ← map_add, hNull]
    have hzero : q + w = 0 := by
      have h := hG (q + w)
      rw [hq (q + w), Complex.zero_re] at h
      by_contra hn
      exact (not_lt_of_ge h) (mul_pos hg (pow_pos (norm_pos_iff.mpr hn) 2))
    have he : L p + q.val = physicalSchurLift J K L F hg hG p := by
      rw [eq_neg_of_add_eq_zero_left hzero]
      change L p + (-w.val) = L p - w.val
      rw [sub_eq_add_neg]
    refine ⟨hNonneg.mp hpos, p, ?_, (physicalSchurPair_kernel_iff J K L F hg hG hL hF p).mpr ?_⟩
    · intro hp
      rw [he, hp] at hu
      simp [physicalSchurLift] at hu
    · intro v
      rw [← he, hNull]
  · rintro ⟨hpos, p, hp, hKernel⟩
    let u := physicalSchurLift J K L F hg hG p
    have huWeak (v : D) : F v u = 0 := (physicalSchurPair_kernel_iff J K L F hg hG hL hF p).mp hKernel v
    have hproj : K.orthogonalProjection (J u) = p := by
      let w := coerciveFormInverse (physicalSchurComplementPair J K F) hg hG
        (physicalSchurCrossSource J K L F p)
      have hw : K.orthogonalProjection (J w.val) = 0 := K.orthogonalProjection_eq_zero_iff.mpr w.property
      change K.orthogonalProjection (J (L p - w.val)) = p
      rw [map_sub, map_sub, hL, K.orthogonalProjection_mem_subspace_eq_self, hw, sub_zero]
    have hJu : J u ≠ 0 := by
      intro h
      rw [h, map_zero] at hproj
      exact hp hproj.symm
    let r : ℝ := ‖J u‖⁻¹
    have hr : 0 ≤ r := inv_nonneg.mpr (norm_nonneg _)
    refine ⟨hNonneg.mpr hpos, (r : ℂ) • u, ?_, ?_⟩
    · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hJu)
    · rw [map_smul, huWeak, smul_zero, Complex.zero_re]

end Schur

end Isomerization
