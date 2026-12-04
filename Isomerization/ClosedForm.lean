import Isomerization.FormExtension
import Isomerization.Sesquilinear
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Isomerization

noncomputable section

private def pullbackInner {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (j : E →L[ℂ] F) :
    E →SL[starRingEnd ℂ] E →L[ℂ] ℂ := by
  let l (x : E) := (innerSL ℂ (j x)).comp j
  refine LinearMap.mkContinuous
    { toFun := l
      map_add' := fun x y => ?_
      map_smul' := fun c x => ?_ } (‖j‖ ^ 2) (fun x => ?_)
  · ext z
    change ⟪j (x + y), j z⟫_ℂ = ⟪j x, j z⟫_ℂ + ⟪j y, j z⟫_ℂ
    rw [map_add, inner_add_left]
  · ext z
    change ⟪j (c • x), j z⟫_ℂ = star c • ⟪j x, j z⟫_ℂ
    rw [map_smul, inner_smul_left]
    rfl
  · change ‖(innerSL ℂ (j x)).comp j‖ ≤ _
    calc
      _ ≤ ‖innerSL ℂ (j x)‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖j x‖ * ‖j‖ := by rw [innerSL_apply_norm]
      _ ≤ ‖j‖ ^ 2 * ‖x‖ := by
        nlinarith [mul_le_mul_of_nonneg_right (j.le_opNorm x) (norm_nonneg j)]

private theorem pullbackInner_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (j : E →L[ℂ] F) (x y : E) :
    pullbackInner j x y = ⟪j x, j y⟫_ℂ :=
  rfl

private def massProjection {n : ℕ} (s : Spins n) : sobolevGraphClosure n →L[ℂ] SpinorL2 n :=
  (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : JetIndex n => SpinorL2 n) (s, none)).comp
    (sobolevGraphClosure n).subtypeL

/-- The sum of the physical L² inner products over all spin components. -/
def closedMassPair (n : ℕ) :
    sobolevGraphClosure n →SL[starRingEnd ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  ∑ s : Spins n, pullbackInner (massProjection s)

theorem closedMassPair_apply {n : ℕ} (x y : sobolevGraphClosure n) :
    closedMassPair n x y = ∑ s : Spins n, ⟪x.val (s, none), y.val (s, none)⟫_ℂ := by
  simp only [closedMassPair, ContinuousLinearMap.sum_apply, pullbackInner_apply]
  rfl

theorem closedMassPair_hermitian {n : ℕ} (x y : sobolevGraphClosure n) :
    star (closedMassPair n x y) = closedMassPair n y x := by
  change (starRingEnd ℂ) (closedMassPair n x y) = closedMassPair n y x
  rw [closedMassPair_apply, closedMassPair_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ => inner_conj_symm _ _

theorem closedMassPair_core_self {n : ℕ} (ψ : FermionFormCore n) :
    (closedMassPair n (formCoreToClosure n ψ) (formCoreToClosure n ψ)).re = mass ψ.val := by
  rw [closedMassPair_apply]
  change Complex.re (∑ s : Spins n, ⟪formCoreGraph n ψ (s, none),
    formCoreGraph n ψ (s, none)⟫_ℂ) = _
  rw [Complex.re_sum, mass]
  apply Finset.sum_congr rfl
  intro s _
  let f : SpinorL2 n := formCoreGraph n ψ (s, none)
  change (⟪f, f⟫_ℂ).re = _
  have hre : (∫ x, (⟪f x, f x⟫_ℂ).re) = (∫ x, ⟪f x, f x⟫_ℂ).re :=
    integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)
  rw [MeasureTheory.L2.inner_def, ← hre]
  apply integral_congr_ae
  filter_upwards [formCoreGraph_massEntry ψ s] with x hx
  rw [show f x = ψ.val s x from hx]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (ψ.val s x)

/-- The electronic potential pairing on the completed Coulomb form domain. -/
def closedElectronicPotentialPair (m : Molecule) (Y : Configuration m) (n : ℕ) :
    sobolevGraphClosure n →SL[starRingEnd ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  let hk := electronicPotentialSesquilinear_graph_bound m n
  extendFormCoreSesquilinear n (electronicPotentialSesquilinear m Y)
    hk.choose hk.choose_spec.1 (hk.choose_spec.2 Y)

theorem closedElectronicPotentialPair_core (m : Molecule) (Y : Configuration m)
    {n : ℕ} (x y : FermionFormCore n) :
    closedElectronicPotentialPair m Y n (formCoreToClosure n x) (formCoreToClosure n y) =
      electronicPotentialPair m Y x.val y.val := by
  rw [closedElectronicPotentialPair, extendFormCoreSesquilinear_apply]
  rfl

theorem closedElectronicPotentialPair_hermitian (m : Molecule) (Y : Configuration m)
    {n : ℕ} (x y : sobolevGraphClosure n) :
    star (closedElectronicPotentialPair m Y n x y) = closedElectronicPotentialPair m Y n y x := by
  unfold closedElectronicPotentialPair
  apply extendFormCoreSesquilinear_hermitian
  exact fun a b => electronicPotentialPair_conj_symm m Y a.val b.val

/-- The complete electronic Coulomb form after adding a positive mass shift. -/
def closedShiftedElectronicPair (m : Molecule) (Y : Configuration m) (n : ℕ) (C : ℝ) :
    sobolevGraphClosure n →SL[starRingEnd ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  innerSL ℂ + (C : ℂ) • closedMassPair n + closedElectronicPotentialPair m Y n

theorem closedShiftedElectronicPair_hermitian (m : Molecule) (Y : Configuration m)
    {n : ℕ} (C : ℝ) (x y : sobolevGraphClosure n) :
    star (closedShiftedElectronicPair m Y n C x y) =
      closedShiftedElectronicPair m Y n C y x := by
  simp only [closedShiftedElectronicPair, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply]
  have hC : star (C : ℂ) = (C : ℂ) := Complex.conj_ofReal C
  have hi : star ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := inner_conj_symm y x
  have hm := closedMassPair_hermitian x y
  have hv := closedElectronicPotentialPair_hermitian m Y x y
  simp only [star_add, star_mul', hC, hi, hm, hv]

theorem closedShiftedElectronicPair_core_self (m : Molecule) (Y : Configuration m)
    {n : ℕ} (C : ℝ) (ψ : FermionFormCore n) :
    (closedShiftedElectronicPair m Y n C (formCoreToClosure n ψ) (formCoreToClosure n ψ)).re =
      shiftedElectronicForm m Y n C ψ := by
  simp only [closedShiftedElectronicPair, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, innerSL_apply,
    closedMassPair_core_self, closedElectronicPotentialPair_core,
    electronicPotentialPair_self m Y ψ.val ψ.property.2]
  have hinner : (⟪formCoreToClosure n ψ, formCoreToClosure n ψ⟫_ℂ).re =
      ‖formCoreGraph n ψ‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (formCoreToClosure n ψ)
  rw [hinner, formCoreGraph_norm_sq]
  unfold shiftedElectronicForm
  ring

theorem closedShiftedElectronicPair_energyForm (m : Molecule) (Y : Configuration m)
    (C : ℝ) (ψ : FermionFormCore m.electrons) (hψ : mass ψ.val = 1) :
    (closedShiftedElectronicPair m Y m.electrons C
      (formCoreToClosure m.electrons ψ) (formCoreToClosure m.electrons ψ)).re =
      energyForm m Y ψ.val - nuclearRepulsion m Y + (C + 1) := by
  rw [closedShiftedElectronicPair_core_self, shiftedElectronicForm_energyForm m Y C ψ hψ]

/-- The real diagonal is complete in a uniformly equivalent squared graph norm. -/
theorem closedShiftedElectronicPair_bounds (m : Molecule) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (u : sobolevGraphClosure n),
      ‖u‖ ^ 2 / 2 ≤ (closedShiftedElectronicPair m Y n C u u).re ∧
      (closedShiftedElectronicPair m Y n C u u).re ≤ (2 * C + 2) * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, hCoulomb⟩ := shiftedElectronicForm_bounds m n
  refine ⟨C, hC, fun Y u => ?_⟩
  let B := closedShiftedElectronicPair m Y n C
  have hdiag : Continuous (fun x => (B x x).re) :=
    Complex.continuous_re.comp (B.continuous.clm_apply continuous_id)
  change ‖u‖ ^ 2 / 2 ≤ (B u u).re ∧ (B u u).re ≤ (2 * C + 2) * ‖u‖ ^ 2
  refine (formCoreToClosure_denseRange n).induction_on u ?_ ?_
  · exact (isClosed_le ((continuous_norm.pow 2).div_const 2) hdiag).inter
      (isClosed_le hdiag (continuous_const.mul (continuous_norm.pow 2)))
  · intro ψ
    change ‖formCoreGraph n ψ‖ ^ 2 / 2 ≤
      (closedShiftedElectronicPair m Y n C (formCoreToClosure n ψ) (formCoreToClosure n ψ)).re ∧ _
    rw [closedShiftedElectronicPair_core_self]
    exact hCoulomb Y ψ

end

end Isomerization
