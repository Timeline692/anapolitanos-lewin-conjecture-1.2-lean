import Isomerization.PhysicalLowSchur

open ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace Isomerization

variable {D H A : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup A] [InnerProductSpace ℂ A]

/-- A physical source evaluated with a weak inverse in equivalent high-space
coordinates gives exactly the Schur correction to the low block. -/
theorem physicalSchurPair_eq_sub_transported_weakInverse
    (J : D →L[ℂ] H) (K : Submodule ℂ H) (L : K →L[ℂ] D)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (hF : ∀ u v, conj (F u v) = F v u)
    {g : ℝ} (hg : 0 < g)
    (hG : ∀ w : physicalLowComplementFormDomain J K,
      g * ‖w‖ ^ 2 ≤ (physicalSchurComplementPair J K F w w).re)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (e : physicalLowComplementFormDomain J K ≃ₗᵢ[ℂ] Q)
    (JA : Q →L[ℂ] A) (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (U : A →L[ℂ] Q) (source : K → A)
    (hB : ∀ v w : physicalLowComplementFormDomain J K, B (e v) (e w) = F v.val w.val)
    (hU : ∀ t v, B v (U t) = inner ℂ (JA v) t)
    (hSource : ∀ (p : K) (v : physicalLowComplementFormDomain J K),
      F v.val (L p) = inner ℂ (JA (e v)) (source p))
    (r p : K) :
    physicalSchurPair J K L F hg hG r p =
      F (L r) (L p) - inner ℂ (source r) (JA (U (source p))) := by
  let w := coerciveFormInverse (physicalSchurComplementPair J K F) hg hG
    (physicalSchurCrossSource J K L F p)
  let z := e.symm (U (source p))
  have hz : e z = U (source p) := e.apply_symm_apply _
  have hZ (v : physicalLowComplementFormDomain J K) : F v.val z.val = F v.val (L p) := by
    calc
      _ = B (e v) (e z) := (hB v z).symm
      _ = inner ℂ (JA (e v)) (source p) := by rw [hz, hU]
      _ = _ := (hSource p v).symm
  have hW (v : physicalLowComplementFormDomain J K) : F v.val w.val = F v.val (L p) := by
    have hc := physicalSchurLift_annihilates_complement J K L F hg hG hF p v
    change F v.val (L p - w.val) = 0 at hc
    rw [map_sub, sub_eq_zero] at hc
    exact hc.symm
  have hEq : w = z := by
    let d := w - z
    have hd : physicalSchurComplementPair J K F d d = 0 := by
      change F d.val (w.val - z.val) = 0
      rw [map_sub, hW d, hZ d, sub_self]
    have h := hG d
    rw [hd, Complex.zero_re] at h
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos hg (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2))
  rw [physicalSchurPair_eq_form_lift]
  change F (L r) (L p - w.val) = _
  rw [map_sub, hEq]
  have hp : F (L r) z.val = inner ℂ (source r) (JA (U (source p))) := by
    rw [← hF z.val (L r), hSource r z, hz, inner_conj_symm]
  rw [hp]

section SubmoduleDomain

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Identify a physical low-space complement with an already specified graph
submodule of the original form domain, without changing its graph norm. -/
def physicalLowComplementFormDomain_equiv_submodule
    (D : Submodule ℂ G) (J : D →L[ℂ] H) (K : Submodule ℂ H) (O : Submodule ℂ G)
    (hO : O ≤ D) (hK : ∀ u : D, u.val ∈ O ↔ J u ∈ Kᗮ) :
    physicalLowComplementFormDomain J K ≃ₗᵢ[ℂ] O := by
  let Q := physicalLowComplementFormDomain J K
  let j := D.subtype.comp Q.subtype
  have hmem (u : Q) : j u ∈ O := (hK u.val).mpr u.property
  let e : Q →ₗᵢ[ℂ] O := ⟨j.codRestrict O hmem, fun _ => rfl⟩
  refine LinearIsometryEquiv.ofSurjective e ?_
  intro w
  let v : D := ⟨w.val, hO w.property⟩
  have hv : v ∈ Q := (hK v).mp w.property
  exact ⟨⟨v, hv⟩, Subtype.ext rfl⟩

theorem physicalLowComplementFormDomain_equiv_submodule_val
    (D : Submodule ℂ G) (J : D →L[ℂ] H) (K : Submodule ℂ H) (O : Submodule ℂ G)
    (hO : O ≤ D) (hK : ∀ u : D, u.val ∈ O ↔ J u ∈ Kᗮ)
    (u : physicalLowComplementFormDomain J K) :
    (physicalLowComplementFormDomain_equiv_submodule D J K O hO hK u).val = u.val.val := rfl

end SubmoduleDomain

/-- Convert a bound on the physical inverse pairing into a bound on the
exact Schur diagonal, without approximating the low block. -/
theorem norm_physicalSchurDiagonal_sub_dipoleModel_le
    {D H A Q : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (J : D →L[ℂ] H) (K : Submodule ℂ H) (L : K →L[ℂ] D)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ) (hF : ∀ u v, conj (F u v) = F v u)
    {g : ℝ} (hg : 0 < g)
    (hG : ∀ w : physicalLowComplementFormDomain J K,
      g * ‖w‖ ^ 2 ≤ (physicalSchurComplementPair J K F w w).re)
    (e : physicalLowComplementFormDomain J K ≃ₗᵢ[ℂ] Q)
    (JA : Q →L[ℂ] A) (B : Q →L⋆[ℂ] Q →L[ℂ] ℂ)
    (U : A →L[ℂ] Q) (source : K → A)
    (hB : ∀ v w : physicalLowComplementFormDomain J K, B (e v) (e w) = F v.val w.val)
    (hU : ∀ t v, B v (U t) = inner ℂ (JA v) t)
    (hSource : ∀ (p : K) (v : physicalLowComplementFormDomain J K),
      F v.val (L p) = inner ℂ (JA (e v)) (source p))
    (p : K) (dipole : ℂ) {r ε : ℝ}
    (hApprox : ‖inner ℂ (source p) (JA (U (source p))) - (r⁻¹ ^ 6 : ℝ) • dipole‖ ≤ ε) :
    ‖physicalSchurPair J K L F hg hG p p -
      (F (L p) (L p) - (r⁻¹ ^ 6 : ℝ) • dipole)‖ ≤ ε := by
  rw [physicalSchurPair_eq_sub_transported_weakInverse J K L F hF hg hG e JA B U source hB hU hSource]
  have hEq : (F (L p) (L p) - inner ℂ (source p) (JA (U (source p)))) -
        (F (L p) (L p) - (r⁻¹ ^ 6 : ℝ) • dipole) =
      (r⁻¹ ^ 6 : ℝ) • dipole - inner ℂ (source p) (JA (U (source p))) := by abel
  rw [hEq, norm_sub_rev]
  exact hApprox

end Isomerization
