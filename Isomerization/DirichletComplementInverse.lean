import Isomerization.ComplementResolventBound
import Isomerization.DirichletSpectralGap

open ContinuousLinearMap
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The positive Dirichlet mass gap controls the graph norm in the physical
ground complement. -/
theorem closedDirichletComplement_graphCoercivity (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A) :
    ∃ c > 0, ∀ v ∈ closedDirichletComplementFormDomain m Y A,
      c * ‖v‖ ^ 2 ≤ (dirichletExcessPair m Y A v v).re := by
  obtain ⟨g, hg, hgap⟩ := closedDirichletComplement_massGap m Y hA
  let β := closedDirichletGroundEnergy m Y A - nuclearEnergyShift m Y n
  let K := max β 0
  have hK : 0 ≤ K := le_max_right _ _
  have hd : 0 < 2 * (1 + K / g) := by positivity
  refine ⟨(2 * (1 + K / g))⁻¹, inv_pos.mpr hd, fun v hv => ?_⟩
  let X := dirichletExcess m Y A v
  have hM : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hMass : closedMass v ≤ X / g :=
    (le_div_iff₀ hg).mpr (by rw [mul_comm]; exact hgap v hv)
  have hshift : (closedShiftedElectronicPair m Y n (coulombFormShift m n) v v).re =
      X + β * closedMass v := by
    dsimp only [X, β]
    rw [dirichletExcess_eq, closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n)]
    unfold nuclearEnergyShift
    ring
  have hHalf : ‖v‖ ^ 2 / 2 ≤ (1 + K / g) * X := by
    calc
      _ ≤ (closedShiftedElectronicPair m Y n (coulombFormShift m n) v v).re :=
        ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y v).1
      _ = X + β * closedMass v := hshift
      _ ≤ X + K * closedMass v :=
        add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) X
      _ ≤ X + K * (X / g) := add_le_add_left (mul_le_mul_of_nonneg_left hMass hK) X
      _ = _ := by ring
  change (2 * (1 + K / g))⁻¹ * ‖v‖ ^ 2 ≤ X
  rw [← div_eq_inv_mul, div_le_iff₀ hd]
  calc
    _ ≤ 2 * ((1 + K / g) * X) := by linarith only [hHalf]
    _ = _ := by ring

private theorem completeSpace_closedDirichletComplementFormDomain (m : Molecule)
    (Y : Configuration m) (A : Set (Positions n)) :
    CompleteSpace (closedDirichletComplementFormDomain m Y A) :=
  (isClosed_closedDirichletComplementFormDomain m Y A).completeSpace_coe

private def dirichletRestrictForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (D : Submodule ℂ X) (B : X →L⋆[ℂ] X →L[ℂ] ℂ) : D →L⋆[ℂ] D →L[ℂ] ℂ :=
  ((compL ℂ D X ℂ).flip D.subtypeL).comp (B.comp D.subtypeL)

/-- Restrict both arguments of the Dirichlet excess form to the graph-domain
physical ground complement. -/
def dirichletComplementExcessForm (m : Molecule) (Y : Configuration m) (A : Set (Positions n)) :
    closedDirichletComplementFormDomain m Y A →L⋆[ℂ]
      closedDirichletComplementFormDomain m Y A →L[ℂ] ℂ := by
  letI : NormedSpace ℂ (sobolevGraphClosure n) :=
    Submodule.normedSpace (𝕜 := ℂ) (sobolevGraphClosure n)
  exact dirichletRestrictForm (X := sobolevGraphClosure n)
    (closedDirichletComplementFormDomain m Y A) (dirichletExcessPair m Y A)

theorem dirichletComplementExcessForm_apply (m : Molecule) (Y : Configuration m)
    (A : Set (Positions n)) (v u : closedDirichletComplementFormDomain m Y A) :
    dirichletComplementExcessForm m Y A v u = dirichletExcessPair m Y A v.val u.val := rfl

set_option maxHeartbeats 1000000 in
private theorem dirichletComplementExcessForm_hermitian (m : Molecule) (Y : Configuration m)
    (A : Set (Positions n)) (v u : closedDirichletComplementFormDomain m Y A) :
    conj (dirichletComplementExcessForm m Y A v u) = dirichletComplementExcessForm m Y A u v := by
  simp only [dirichletComplementExcessForm_apply, dirichletExcessPair, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub, map_mul, Complex.conj_ofReal]
  change star (closedShiftedElectronicPair m Y n (coulombFormShift m n) v.val u.val) -
    _ * star (closedMassPair n v.val u.val) = _
  exact congrArg₂ (fun (p q : ℂ) => p -
    ((closedDirichletGroundEnergy m Y A - nuclearEnergyShift m Y n : ℝ) : ℂ) * q)
    (closedShiftedElectronicPair_hermitian m Y (coulombFormShift m n) v.val u.val)
    (closedMassPair_hermitian v.val u.val)

/-- The embedding of the graph-domain complement into the physical ground complement. -/
def dirichletComplementEmbedding (m : Molecule) (Y : Configuration m) (A : Set (Positions n)) :
    closedDirichletComplementFormDomain m Y A →L[ℂ] (closedDirichletPhysicalGroundSpace m Y A)ᗮ :=
  ((formEmbedding n).comp (closedDirichletComplementFormDomain m Y A).subtypeL).codRestrict _
    (fun v => v.property.2)

set_option maxHeartbeats 1000000 in
private theorem dirichletComplementExcessForm_coercive (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A) :
    ∃ c > 0, ∀ u : closedDirichletComplementFormDomain m Y A,
      c * ‖u‖ ^ 2 ≤ (dirichletComplementExcessForm m Y A u u).re := by
  obtain ⟨c, hc, h⟩ := closedDirichletComplement_graphCoercivity m Y hA
  refine ⟨c, hc, fun u => ?_⟩
  rw [dirichletComplementExcessForm_apply]
  exact h u.val u.property

private def dirichletWeakInverseOfCoerciveForm {D H : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) : H →L[ℂ] D :=
  (coerciveFormInverse B hc hB).comp (adjoint (𝕜 := ℂ) J)

private theorem dirichletWeakInverseOfCoerciveForm_spec {D H : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : D →L[ℂ] H) (B : D →L⋆[ℂ] D →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c)
    (hB : ∀ u, c * ‖u‖ ^ 2 ≤ (B u u).re) (hHerm : ∀ u v, conj (B u v) = B v u)
    (f : H) (v : D) : B v (dirichletWeakInverseOfCoerciveForm J B hc hB f) = inner ℂ (J v) f :=
  (coerciveFormInverse_weak B hc hB hHerm (adjoint (𝕜 := ℂ) J f) v).trans
    (adjoint_inner_right (𝕜 := ℂ) J v f)

local instance complementInnerProductSpace (m : Molecule) (Y : Configuration m)
    (A : Set (Positions n)) : InnerProductSpace ℂ (closedDirichletComplementFormDomain m Y A) :=
  Submodule.innerProductSpace (closedDirichletComplementFormDomain m Y A)

local instance physicalComplementInnerProductSpace (m : Molecule) (Y : Configuration m)
    (A : Set (Positions n)) : InnerProductSpace ℂ (closedDirichletPhysicalGroundSpace m Y A)ᗮ :=
  Submodule.innerProductSpace (closedDirichletPhysicalGroundSpace m Y A)ᗮ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Weak inverse at the Dirichlet ground energy on the orthogonal complement
of the full Dirichlet ground eigenspace. -/
def dirichletComplementWeakInverse (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A) :
    (closedDirichletPhysicalGroundSpace m Y A)ᗮ →L[ℂ] closedDirichletComplementFormDomain m Y A := by
  letI := completeSpace_closedDirichletComplementFormDomain m Y A
  let h := dirichletComplementExcessForm_coercive m Y hA
  exact dirichletWeakInverseOfCoerciveForm (dirichletComplementEmbedding m Y A)
    (dirichletComplementExcessForm m Y A) h.choose_spec.1 h.choose_spec.2

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem dirichletComplementWeakInverse_spec (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A)
    (f : (closedDirichletPhysicalGroundSpace m Y A)ᗮ) (v : closedDirichletComplementFormDomain m Y A) :
    dirichletExcessPair m Y A v.val (dirichletComplementWeakInverse m Y hA f).val =
      inner ℂ (formEmbedding n v.val) f.val := by
  letI := completeSpace_closedDirichletComplementFormDomain m Y A
  let h := dirichletComplementExcessForm_coercive m Y hA
  exact dirichletWeakInverseOfCoerciveForm_spec (dirichletComplementEmbedding m Y A)
    (dirichletComplementExcessForm m Y A) h.choose_spec.1 h.choose_spec.2
    (dirichletComplementExcessForm_hermitian m Y A) f v

set_option maxHeartbeats 1000000 in
theorem dirichletComplementWeakInverse_unique (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A)
    (f : (closedDirichletPhysicalGroundSpace m Y A)ᗮ) (u : closedDirichletComplementFormDomain m Y A)
    (hu : ∀ v : closedDirichletComplementFormDomain m Y A,
      dirichletExcessPair m Y A v.val u.val = inner ℂ (formEmbedding n v.val) f.val) :
    u = dirichletComplementWeakInverse m Y hA f := by
  let w := dirichletComplementWeakInverse m Y hA f
  let d := u - w
  have hzero : dirichletExcessPair m Y A d.val d.val = 0 := by
    change dirichletExcessPair m Y A d.val (u.val - w.val) = 0
    rw [map_sub, hu d, dirichletComplementWeakInverse_spec m Y hA f d, sub_self]
  obtain ⟨c, hc, h⟩ := closedDirichletComplement_graphCoercivity m Y hA
  have hbound := h d.val d.property
  rw [hzero, Complex.zero_re] at hbound
  by_contra hne
  have hd : d.val ≠ 0 := by
    intro h
    apply hne
    exact sub_eq_zero.mp (Subtype.ext h : d = 0)
  exact (not_lt_of_ge hbound) (mul_pos hc (pow_pos (norm_pos_iff.mpr hd) 2))

end Isomerization
