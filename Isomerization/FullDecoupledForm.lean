import Isomerization.DecoupledCorePotential
import Isomerization.FullProductFormDomain
import Isomerization.FormExtension
import Isomerization.FixedComplementSchur

open MeasureTheory InnerProductSpace
open scoped BigOperators ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem decoupledPotentialPair_core_add_right (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (φ ψ χ : FullProductFormCore S) :
    decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val (ψ + χ).val =
      decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val ψ.val +
      decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val χ.val := by
  obtain ⟨_, _, h⟩ := decoupledPotentialPair_infinitesimal m₁ m₂ n zero_lt_one
  unfold decoupledPotentialPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add ((h Y₁ Y₂ S φ.val ψ.val φ.property.2 ψ.property.2).1 s)
    ((h Y₁ Y₂ S φ.val χ.val φ.property.2 χ.property.2).1 s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [decoupledPotentialPairDensity, mul_add]

private theorem decoupledPotentialPair_core_smul_right (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (z : ℂ) (φ ψ : FullProductFormCore S) :
    decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val (z • ψ).val =
      z * decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val ψ.val := by
  unfold decoupledPotentialPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [decoupledPotentialPairDensity, mul_assoc, mul_comm, mul_left_comm]

private def decoupledPotentialCoreSesquilinear (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) :
    FullProductFormCore S →ₛₗ[starRingEnd ℂ] FullProductFormCore S →ₗ[ℂ] ℂ where
  toFun φ :=
    { toFun := fun ψ => decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val ψ.val
      map_add' := decoupledPotentialPair_core_add_right m₁ Y₁ m₂ Y₂ S φ
      map_smul' := fun c ψ => decoupledPotentialPair_core_smul_right m₁ Y₁ m₂ Y₂ S c φ ψ }
  map_add' φ χ := by
    ext ψ
    change decoupledPotentialPair m₁ Y₁ m₂ Y₂ S (φ + χ).val ψ.val =
      decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val ψ.val +
      decoupledPotentialPair m₁ Y₁ m₂ Y₂ S χ.val ψ.val
    rw [← decoupledPotentialPair_conj_symm m₁ Y₁ m₂ Y₂ S ψ.val (φ + χ).val,
      decoupledPotentialPair_core_add_right m₁ Y₁ m₂ Y₂ S ψ φ χ, map_add,
      decoupledPotentialPair_conj_symm, decoupledPotentialPair_conj_symm]
  map_smul' c φ := by
    ext ψ
    change decoupledPotentialPair m₁ Y₁ m₂ Y₂ S (c • φ).val ψ.val =
      conj c * decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val ψ.val
    rw [← decoupledPotentialPair_conj_symm m₁ Y₁ m₂ Y₂ S ψ.val (c • φ).val,
      decoupledPotentialPair_core_smul_right m₁ Y₁ m₂ Y₂ S c ψ φ, map_mul,
      decoupledPotentialPair_conj_symm]

private theorem decoupledPotentialCore_graph_bound (m₁ m₂ : Molecule) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y₁ : Configuration m₁) (Y₂ : Configuration m₂)
      (S : Finset (Fin n)) (φ ψ : FullProductFormCore S),
      ‖decoupledPotentialCoreSesquilinear m₁ Y₁ m₂ Y₂ S φ ψ‖ ≤
        K * ‖fullProductCoreGraph S φ‖ * ‖fullProductCoreGraph S ψ‖ := by
  obtain ⟨C, hC, hbound⟩ := decoupledPotentialPair_infinitesimal m₁ m₂ n zero_lt_one
  let K := C + 1
  have hK : 0 ≤ K := add_nonneg hC zero_le_one
  have h (S : Finset (Fin n)) (u : FullProductFormCore S) :
      Real.sqrt (1 * kineticEnergy u.val + C * mass u.val) ≤
        Real.sqrt K * ‖fullProductCoreGraph S u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (fullProductCoreGraph S u)), ← Real.sqrt_mul hK]
    apply Real.sqrt_le_sqrt
    rw [fullProductCoreGraph_norm_sq]
    have hM : 0 ≤ mass u.val := Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
    dsimp [K]
    nlinarith [mul_nonneg hC (kineticEnergy_nonneg u.val)]
  refine ⟨K, hK, fun Y₁ Y₂ S φ ψ => ?_⟩
  change ‖decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val ψ.val‖ ≤ _
  calc
    _ ≤ Real.sqrt (1 * kineticEnergy φ.val + C * mass φ.val) *
        Real.sqrt (1 * kineticEnergy ψ.val + C * mass ψ.val) :=
      (hbound Y₁ Y₂ S φ.val ψ.val φ.property.2 ψ.property.2).2
    _ ≤ (Real.sqrt K * ‖fullProductCoreGraph S φ‖) * (Real.sqrt K * ‖fullProductCoreGraph S ψ‖) :=
      mul_le_mul (h S φ) (h S ψ) (Real.sqrt_nonneg _) (by positivity)
    _ = K * ‖fullProductCoreGraph S φ‖ * ‖fullProductCoreGraph S ψ‖ := by
      calc
        _ = (Real.sqrt K) ^ 2 * ‖fullProductCoreGraph S φ‖ * ‖fullProductCoreGraph S ψ‖ := by ring
        _ = _ := by rw [Real.sq_sqrt hK]

private abbrev FullProductGraphRange (S : Finset (Fin n)) := LinearMap.range (fullProductCoreGraph S)

private def fullProductGraphEquiv (S : Finset (Fin n)) :
    FullProductFormCore S ≃ₗ[ℂ] FullProductGraphRange S :=
  LinearEquiv.ofInjective (fullProductCoreGraph S) (fullProductCoreGraph_injective S)

private def fullProductGraphInclusion (S : Finset (Fin n)) :
    FullProductGraphRange S →L[ℂ] fullProductFormDomain S :=
  (Submodule.inclusion (LinearMap.range (fullProductCoreGraph S)).le_topologicalClosure).mkContinuous 1
    (fun x => by change ‖x.val‖ ≤ 1 * ‖x.val‖; rw [one_mul])

private theorem fullProductGraphInclusion_isometry (S : Finset (Fin n)) :
    Isometry (fullProductGraphInclusion S) := by
  intro x y
  rfl

private theorem fullProductGraphInclusion_dense (S : Finset (Fin n)) :
    DenseRange (fullProductGraphInclusion S) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  have he : Set.range (Subtype.val ∘ fullProductGraphInclusion S) =
      (LinearMap.range (fullProductCoreGraph S) : Set (SobolevJet n)) := Subtype.range_coe
  rw [he]
  exact x.property

private def boundedFullProductCorePotential (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) :
    FullProductGraphRange S →SL[starRingEnd ℂ] FullProductGraphRange S →L[ℂ] ℂ := by
  let e := fullProductGraphEquiv S
  let B := decoupledPotentialCoreSesquilinear m₁ Y₁ m₂ Y₂ S
  let F : FullProductGraphRange S →ₛₗ[starRingEnd ℂ] FullProductGraphRange S →ₗ[ℂ] ℂ :=
    { toFun := fun x => (B (e.symm x)).comp e.symm.toLinearMap
      map_add' := by
        intro x y
        ext z
        change B (e.symm (x + y)) (e.symm z) = B (e.symm x) (e.symm z) + B (e.symm y) (e.symm z)
        simp
      map_smul' := by
        intro c x
        ext z
        change B (e.symm (c • x)) (e.symm z) = (starRingEnd ℂ c) • B (e.symm x) (e.symm z)
        rw [map_smul, LinearMap.map_smulₛₗ]
        rfl }
  let h := decoupledPotentialCore_graph_bound m₁ m₂ n
  refine F.mkContinuous₂ h.choose (fun x y => ?_)
  have hnorm (u : FullProductGraphRange S) : ‖fullProductCoreGraph S (e.symm u)‖ = ‖u‖ := by
    change ‖(e (e.symm u)).val‖ = ‖u.val‖
    rw [e.apply_symm_apply]
  change ‖B (e.symm x) (e.symm y)‖ ≤ _
  simpa only [hnorm] using h.choose_spec.2 Y₁ Y₂ S (e.symm x) (e.symm y)

/-- The electronic part of the decoupled Coulomb form on the complete two-block graph. -/
def fullDecoupledPotentialPair (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) :
    fullProductFormDomain S →SL[starRingEnd ℂ] fullProductFormDomain S →L[ℂ] ℂ :=
  extendSesquilinear (fullProductGraphInclusion S) (fullProductGraphInclusion_dense S)
    (fullProductGraphInclusion_isometry S) (boundedFullProductCorePotential m₁ Y₁ m₂ Y₂ S)

theorem fullDecoupledPotentialPair_core (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (φ ψ : FullProductFormCore S) :
    fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S (fullProductCoreToClosure S φ)
      (fullProductCoreToClosure S ψ) = decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ.val ψ.val := by
  change extendSesquilinear _ _ _ _
    (fullProductGraphInclusion S (fullProductGraphEquiv S φ))
    (fullProductGraphInclusion S (fullProductGraphEquiv S ψ)) = _
  rw [extendSesquilinear_apply]
  change decoupledPotentialPair m₁ Y₁ m₂ Y₂ S
    ((fullProductGraphEquiv S).symm (fullProductGraphEquiv S φ)).val
    ((fullProductGraphEquiv S).symm (fullProductGraphEquiv S ψ)).val = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem fullDecoupledPotentialPair_hermitian (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (u v : fullProductFormDomain S) :
    star (fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S u v) =
      fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S v u := by
  let F := fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S
  change star (F u v) = F v u
  have hcont : Continuous (fun z : fullProductFormDomain S × fullProductFormDomain S =>
      F z.1 z.2) := (F.continuous.comp continuous_fst).clm_apply continuous_snd
  have hswap : Continuous (fun z : fullProductFormDomain S × fullProductFormDomain S =>
      F z.2 z.1) := (F.continuous.comp continuous_snd).clm_apply continuous_fst
  refine (fullProductCoreToClosure_denseRange S).induction_on₂ ?_ ?_ u v
  · exact isClosed_eq hcont.star hswap
  · intro φ ψ
    dsimp only [F]
    simp only [fullDecoupledPotentialPair_core]
    exact decoupledPotentialPair_conj_symm m₁ Y₁ m₂ Y₂ S φ.val ψ.val

/-- The physical mass pairing on the two-block form domain. -/
def fullProductMassPair (S : Finset (Fin n)) :
    fullProductFormDomain S →SL[starRingEnd ℂ] fullProductFormDomain S →L[ℂ] ℂ :=
  complementPhysicalPair (fullProductFormEmbedding S) (.id ℂ _)

theorem fullProductMassPair_apply (S : Finset (Fin n)) (u v : fullProductFormDomain S) :
    fullProductMassPair S u v = inner ℂ (fullProductFormEmbedding S u) (fullProductFormEmbedding S v) :=
  rfl

theorem fullProductMassPair_diag (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    (fullProductMassPair S u u).re = fullProductFormMass S u := by
  rw [fullProductMassPair_apply, fullProductFormMass_eq_norm_sq_formEmbedding]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (fullProductFormEmbedding S u)

/-- The complete decoupled Coulomb form with physical energy parameter `E`. -/
def fullDecoupledAtEnergyPair (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (E : ℝ) :
    fullProductFormDomain S →SL[starRingEnd ℂ] fullProductFormDomain S →L[ℂ] ℂ :=
  innerSL ℂ + ((nuclearRepulsion m₁ Y₁ + nuclearRepulsion m₂ Y₂ - 1 - E : ℝ) : ℂ) •
    fullProductMassPair S + fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S

theorem fullDecoupledAtEnergyPair_apply (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (E : ℝ)
    (u v : fullProductFormDomain S) :
    fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u v = inner ℂ u v +
      ((nuclearRepulsion m₁ Y₁ + nuclearRepulsion m₂ Y₂ - 1 - E : ℝ) : ℂ) *
        fullProductMassPair S u v + fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S u v := rfl

theorem fullDecoupledAtEnergyPair_hermitian (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (E : ℝ)
    (u v : fullProductFormDomain S) :
    star (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u v) =
      fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v u := by
  have hC : star ((nuclearRepulsion m₁ Y₁ + nuclearRepulsion m₂ Y₂ - 1 - E : ℝ) : ℂ) = _ :=
    Complex.conj_ofReal _
  have hi : star (inner ℂ u v) = inner ℂ v u := inner_conj_symm v u
  have hm : star (fullProductMassPair S u v) = fullProductMassPair S v u := by
    simp only [fullProductMassPair_apply]
    exact inner_conj_symm _ _
  simp only [fullDecoupledAtEnergyPair_apply, star_add, star_mul', hC, hi, hm,
    fullDecoupledPotentialPair_hermitian]

private theorem fullDecoupledAtEnergyPair_diag (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (E : ℝ)
    (u : fullProductFormDomain S) :
    (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u u).re =
      ‖u‖ ^ 2 + (nuclearRepulsion m₁ Y₁ + nuclearRepulsion m₂ Y₂ - 1 - E) * fullProductFormMass S u +
        (fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S u u).re := by
  rw [fullDecoupledAtEnergyPair_apply]
  have hi : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hi, fullProductMassPair_diag]

theorem fullDecoupledAtEnergyPair_core_diag (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (E : ℝ)
    (ψ : FullProductFormCore S) :
    (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (fullProductCoreToClosure S ψ)
      (fullProductCoreToClosure S ψ)).re = decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ.val -
        E * mass ψ.val := by
  rw [fullDecoupledAtEnergyPair_diag, fullProductFormDomain_norm_sq, fullProductFormMass_core,
    fullProductFormKineticEnergy_core, fullDecoupledPotentialPair_core,
    decoupledTwoFragmentEnergy_eq_kinetic_mass_potential m₁ Y₁ m₂ Y₂ S ψ.val ψ.property.2]
  ring

/-- One shift for the two nuclei families and the electron count, independent of their geometry. -/
def fullDecoupledFormShift (m₁ m₂ : Molecule) (n : ℕ) : ℝ :=
  (decoupledTwoFragmentEnergy_graph_lower m₁ m₂ n).choose

theorem fullDecoupledAtEnergyPair_shift_diag (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (E : ℝ)
    (u : fullProductFormDomain S) :
    (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (-(fullDecoupledFormShift m₁ m₂ n + 1)) u u).re =
      (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E u u).re +
        (E + (fullDecoupledFormShift m₁ m₂ n + 1)) * fullProductFormMass S u := by
  simp only [fullDecoupledAtEnergyPair_diag]
  ring

theorem fullDecoupledAtEnergyPair_coercive (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (-(fullDecoupledFormShift m₁ m₂ n + 1)) u u).re := by
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (-(fullDecoupledFormShift m₁ m₂ n + 1))
  have hcont : Continuous (fun v : fullProductFormDomain S => (F v v).re) :=
    Complex.continuous_re.comp (F.continuous.clm_apply continuous_id)
  change (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ (F u u).re
  refine (fullProductCoreToClosure_denseRange S).induction_on u
    (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) hcont) (fun ψ => ?_)
  dsimp only [F]
  rw [fullProductFormDomain_norm_sq, fullProductFormMass_core, fullProductFormKineticEnergy_core,
    fullDecoupledAtEnergyPair_core_diag]
  have hlo := (decoupledTwoFragmentEnergy_graph_lower m₁ m₂ n).choose_spec.2 Y₁ Y₂ S ψ.val ψ.property.2
  change (1 / 2 : ℝ) * kineticEnergy ψ.val - fullDecoupledFormShift m₁ m₂ n * mass ψ.val ≤ _ at hlo
  have hmass : 0 ≤ mass ψ.val := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  linarith only [hlo, hmass]

end Isomerization
