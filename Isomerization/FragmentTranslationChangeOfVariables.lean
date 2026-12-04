import Isomerization.FragmentTranslationGeometry
import Isomerization.ClosedJetIntegrals
import Mathlib.MeasureTheory.Function.Jacobian

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Simultaneously apply the fragment coordinate map to every electron. -/
def fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial) (x : Positions n) : Positions n :=
  fun i => fragmentTranslationMap r c y (x i)

/-- The positive physical volume factor is the product of the one-electron
determinants. -/
def fragmentTranslationJacobian (r : ℝ) (c y : ι → Spatial) (x : Positions n) : ℝ :=
  ∏ i, (fderiv ℝ (fragmentTranslationMap r c y) (x i)).det

theorem fragmentTranslationPositions_bijective (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y)) :
    Bijective (fragmentTranslationPositions (n := n) r c y) := by
  refine ⟨?_, ?_⟩
  · intro x z h
    exact funext fun i => hF.1 (congrFun h i)
  · intro z
    choose x hx using fun i => hF.2 (z i)
    exact ⟨x, funext hx⟩

theorem continuous_fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial) :
    Continuous (fragmentTranslationPositions (n := n) r c y) :=
  continuous_pi fun i => (contDiff_fragmentTranslationMap r c y).continuous.comp (continuous_apply i)

theorem continuous_fragmentTranslationJacobian (r : ℝ) (c y : ι → Spatial) :
    Continuous (fragmentTranslationJacobian (n := n) r c y) := by
  unfold fragmentTranslationJacobian
  exact continuous_finset_prod _ fun i _ => ContinuousLinearMap.continuous_det.comp
    (((contDiff_fragmentTranslationMap r c y).continuous_fderiv (by simp)).comp (continuous_apply i))

private theorem hasFDerivAt_fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial) (x : Positions n) :
    HasFDerivAt (fragmentTranslationPositions r c y) (ContinuousLinearMap.pi
      (fun i => (fderiv ℝ (fragmentTranslationMap r c y) (x i)).comp (ContinuousLinearMap.proj i))) x := by
  refine hasFDerivAt_pi.mpr fun i => ?_
  exact (((contDiff_fragmentTranslationMap r c y).differentiable (by simp) (x i)).hasFDerivAt.comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Spatial) i).hasFDerivAt)

theorem fderiv_fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial) (x : Positions n) :
    fderiv ℝ (fragmentTranslationPositions r c y) x = ContinuousLinearMap.pi
      (fun i => (fderiv ℝ (fragmentTranslationMap r c y) (x i)).comp (ContinuousLinearMap.proj i)) :=
  (hasFDerivAt_fragmentTranslationPositions r c y x).fderiv

private theorem hasFDerivWithinAt_fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial) (x : Positions n) :
    HasFDerivWithinAt (fragmentTranslationPositions r c y)
      (fderiv ℝ (fragmentTranslationPositions r c y) x) univ x :=
  (hasFDerivAt_fragmentTranslationPositions r c y x).differentiableAt.hasFDerivAt.hasFDerivWithinAt

theorem det_fderiv_fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial) (x : Positions n) :
    (fderiv ℝ (fragmentTranslationPositions r c y) x).det = fragmentTranslationJacobian r c y x := by
  rw [fderiv_fragmentTranslationPositions]
  exact ContinuousLinearMap.det_pi _

theorem fragmentTranslationJacobian_pos (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) (x : Positions n) :
    0 < fragmentTranslationJacobian r c y x := Finset.prod_pos fun i _ => hJ (x i)

private theorem fragmentTranslationPositions_image_univ (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y)) :
    fragmentTranslationPositions (n := n) r c y '' univ = univ := by
  rw [image_univ, range_eq_univ]
  exact (fragmentTranslationPositions_bijective r c y hF).2

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The change of variables for the full electron configuration, using the
positive signed determinant and the usual unweighted volume measure. -/
theorem integral_fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) (g : Positions n → V) :
    ∫ z, g z = ∫ x, fragmentTranslationJacobian r c y x • g (fragmentTranslationPositions r c y x) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => hasFDerivWithinAt_fragmentTranslationPositions r c y x)
    (fragmentTranslationPositions_bijective r c y hF).1.injOn g
  simpa only [fragmentTranslationPositions_image_univ r c y hF, Measure.restrict_univ,
    det_fderiv_fragmentTranslationPositions, fun x => abs_of_pos (fragmentTranslationJacobian_pos r c y hJ x)] using h

theorem integrable_fragmentTranslationPositions_iff (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) (g : Positions n → V) :
    Integrable g ↔ Integrable (fun x => fragmentTranslationJacobian r c y x •
      g (fragmentTranslationPositions r c y x)) := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (fun x _ => hasFDerivWithinAt_fragmentTranslationPositions r c y x)
    (fragmentTranslationPositions_bijective r c y hF).1.injOn g
  simpa only [fragmentTranslationPositions_image_univ r c y hF, integrableOn_univ,
    det_fderiv_fragmentTranslationPositions, fun x => abs_of_pos (fragmentTranslationJacobian_pos r c y hJ x)] using h

theorem quasiMeasurePreserving_fragmentTranslationPositions (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) :
    Measure.QuasiMeasurePreserving (fragmentTranslationPositions (n := n) r c y) volume volume := by
  let P := fragmentTranslationPositions (n := n) r c y
  let J := fun x : Positions n => ENNReal.ofReal (fragmentTranslationJacobian r c y x)
  let μ : Measure (Positions n) := volume
  have hMap : Measure.map P (μ.withDensity J) = μ := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar μ MeasurableSet.univ.nullMeasurableSet
      (fun x _ => hasFDerivWithinAt_fragmentTranslationPositions r c y x)
      (fragmentTranslationPositions_bijective r c y hF).1.injOn
    simpa only [P, J, fragmentTranslationPositions_image_univ r c y hF, Measure.restrict_univ,
      det_fderiv_fragmentTranslationPositions, fun x => abs_of_pos (fragmentTranslationJacobian_pos r c y hJ x)] using h
  have hMeas : Measurable P := (continuous_fragmentTranslationPositions r c y).measurable
  have hDensity : μ ≪ μ.withDensity J := withDensity_absolutelyContinuous'
    ((continuous_fragmentTranslationJacobian r c y).measurable.ennreal_ofReal.aemeasurable)
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (fragmentTranslationJacobian_pos r c y hJ x)).ne')
  refine ⟨hMeas, Measure.AbsolutelyContinuous.mk ?_⟩
  intro t ht hz
  rw [Measure.map_apply hMeas ht]
  apply hDensity
  rwa [← Measure.map_apply hMeas ht, hMap]

/-- Pull a laboratory-frame spinor to the reference coordinates with the
Jacobian square-root amplitude. -/
def fragmentTranslationSpinorPullback (r : ℝ) (c y : ι → Spatial) (ψ : Spinor n) : Spinor n :=
  fun s x => Real.sqrt (fragmentTranslationJacobian r c y x) • ψ s (fragmentTranslationPositions r c y x)

private theorem fragmentTranslationSpinorPullback_norm_sq (r : ℝ) (c y : ι → Spatial)
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    (ψ : Spinor n) (s : Spins n) (x : Positions n) :
    ‖fragmentTranslationSpinorPullback r c y ψ s x‖ ^ 2 =
      fragmentTranslationJacobian r c y x • ‖ψ s (fragmentTranslationPositions r c y x)‖ ^ 2 := by
  rw [fragmentTranslationSpinorPullback, norm_smul, mul_pow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (fragmentTranslationJacobian_pos r c y hJ x).le,
    smul_eq_mul]

/-- Pullback preserves the spin-summed mass of every square-integrable spinor. -/
theorem mass_fragmentTranslationSpinorPullback (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) (ψ : Spinor n) :
    mass (fragmentTranslationSpinorPullback r c y ψ) = mass ψ := by
  apply Finset.sum_congr rfl
  intro s _
  simp only [fragmentTranslationSpinorPullback_norm_sq r c y hJ ψ s]
  exact (integral_fragmentTranslationPositions r c y hF hJ (fun z => ‖ψ s z‖ ^ 2)).symm

private theorem memLp_fragmentTranslationSpinorPullback (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    (ψ : FermionAmbientL2 n) (s : Spins n) :
    MemLp (fragmentTranslationSpinorPullback r c y (fun t => ψ t) s) 2 volume := by
  have hSqrt : Continuous (fun x : Positions n => Real.sqrt (fragmentTranslationJacobian r c y x)) :=
    Real.continuous_sqrt.comp (continuous_fragmentTranslationJacobian r c y)
  have hMeas : StronglyMeasurable (fragmentTranslationSpinorPullback r c y (fun t => ψ t) s) :=
    hSqrt.stronglyMeasurable.smul ((Lp.stronglyMeasurable (ψ s)).comp_measurable
      (continuous_fragmentTranslationPositions r c y).measurable)
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
  simp only [fragmentTranslationSpinorPullback_norm_sq r c y hJ]
  exact (integrable_fragmentTranslationPositions_iff r c y hF hJ (fun z => ‖ψ s z‖ ^ 2)).mp
    (spinorL2_integrable_norm_sq (ψ s))

/-- The pointwise Jacobian pullback defines an actual ambient L² spinor. -/
def fragmentTranslationAmbientPullback (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    (ψ : FermionAmbientL2 n) : FermionAmbientL2 n :=
  WithLp.toLp 2 fun s => (memLp_fragmentTranslationSpinorPullback r c y hF hJ ψ s).toLp _

theorem fragmentTranslationAmbientPullback_ae (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    (ψ : FermionAmbientL2 n) (s : Spins n) :
    (fragmentTranslationAmbientPullback r c y hF hJ ψ s : Positions n → ℂ) =ᵐ[volume]
      fragmentTranslationSpinorPullback r c y (fun t => ψ t) s :=
  (memLp_fragmentTranslationSpinorPullback r c y hF hJ ψ s).coeFn_toLp

/-- The ambient L² norm is unchanged by the exact Jacobian pullback. -/
theorem norm_fragmentTranslationAmbientPullback (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) (ψ : FermionAmbientL2 n) :
    ‖fragmentTranslationAmbientPullback r c y hF hJ ψ‖ = ‖ψ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro s _
  rw [spinorL2_norm_sq_eq_integral, spinorL2_norm_sq_eq_integral]
  calc
    _ = ∫ x, ‖fragmentTranslationSpinorPullback r c y (fun t => ψ t) s x‖ ^ 2 :=
      integral_congr_ae ((fragmentTranslationAmbientPullback_ae r c y hF hJ ψ s).mono
        fun _ hx => congrArg (fun a : ℂ => ‖a‖ ^ 2) hx)
    _ = _ := by
      simp only [fragmentTranslationSpinorPullback_norm_sq r c y hJ]
      exact (integral_fragmentTranslationPositions r c y hF hJ (fun z => ‖ψ s z‖ ^ 2)).symm

/-- Independent coordinate change for each electron commutes with the signed
action on simultaneous spatial and spin permutations. -/
theorem antisymmetric_fragmentTranslationSpinorPullback (r : ℝ) (c y : ι → Spatial)
    {ψ : Spinor n} (hψ : antisymmetric ψ) : antisymmetric (fragmentTranslationSpinorPullback r c y ψ) := by
  intro p s x
  have hJ : fragmentTranslationJacobian r c y (x ∘ p) = fragmentTranslationJacobian r c y x :=
    Equiv.prod_comp p fun i => (fderiv ℝ (fragmentTranslationMap r c y) (x i)).det
  simp only [fragmentTranslationSpinorPullback, hJ, Complex.real_smul]
  change (Real.sqrt (fragmentTranslationJacobian r c y x) : ℂ) *
    ψ (s ∘ p) (fragmentTranslationPositions r c y x ∘ p) = _
  rw [hψ p s]
  ring

/-- The physical L² pullback takes the antisymmetric Hilbert subspace into
itself. -/
theorem fragmentTranslationAmbientPullback_mem_fermionL2Submodule (r : ℝ) (c y : ι → Spatial)
    (hF : Bijective (fragmentTranslationMap r c y))
    (hJ : ∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det)
    {ψ : FermionAmbientL2 n} (hψ : ψ ∈ fermionL2Submodule n) :
    fragmentTranslationAmbientPullback r c y hF hJ ψ ∈ fermionL2Submodule n := by
  change aeAntisymmetric (fun s => (ψ s : Positions n → ℂ)) at hψ
  intro p s
  filter_upwards [(measurePreserving_spatialPermutation p).quasiMeasurePreserving.ae
      (fragmentTranslationAmbientPullback_ae r c y hF hJ ψ (s ∘ p)),
      fragmentTranslationAmbientPullback_ae r c y hF hJ ψ s,
      (quasiMeasurePreserving_fragmentTranslationPositions r c y hF hJ).ae (hψ p s)] with x hLeft hRight hPerm
  rw [hLeft, hRight]
  have hEq : fragmentTranslationJacobian r c y (x ∘ p) = fragmentTranslationJacobian r c y x :=
    Equiv.prod_comp p fun i => (fderiv ℝ (fragmentTranslationMap r c y) (x i)).det
  simp only [fragmentTranslationSpinorPullback, hEq, Complex.real_smul]
  change (Real.sqrt (fragmentTranslationJacobian r c y x) : ℂ) *
    ψ (s ∘ p) (fragmentTranslationPositions r c y x ∘ p) = _
  rw [hPerm]
  ring

/-- A single small-displacement scale gives a global change of variables in
every electron number, with preserved mass for the Jacobian pullback. -/
theorem exists_fragmentTranslation_changeOfVariables :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y : ι → Spatial), (∑ a, ‖y a‖) ≤ r / (2 * C) →
      Bijective (fragmentTranslationMap r c y) ∧
      (∀ z, 0 < (fderiv ℝ (fragmentTranslationMap r c y) z).det) ∧
      ∀ {n : ℕ} (ψ : Spinor n), mass (fragmentTranslationSpinorPullback r c y ψ) = mass ψ := by
  obtain ⟨C₁, hC₁, hDiff⟩ := exists_fragmentTranslationMap_smoothHomeomorph (ι := ι)
  obtain ⟨C₂, hC₂, hDet⟩ := exists_fragmentTranslationMap_jacobian_pos (ι := ι)
  let C := max C₁ C₂
  refine ⟨C, hC₁.trans_le (le_max_left _ _), fun r hr c y hy => ?_⟩
  have hSmall₁ := hy.trans (div_le_div_of_nonneg_left hr.le (by positivity : 0 < 2 * C₁)
    (mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (by norm_num : (0 : ℝ) ≤ 2)))
  have hSmall₂ := hy.trans (div_le_div_of_nonneg_left hr.le (by positivity : 0 < 2 * C₂)
    (mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (by norm_num : (0 : ℝ) ≤ 2)))
  obtain ⟨H, hH, _⟩ := hDiff r hr c y hSmall₁
  have hF : Bijective (fragmentTranslationMap r c y) := hH ▸ H.bijective
  have hJ := hDet r hr c y hSmall₂
  exact ⟨hF, hJ, fun ψ => mass_fragmentTranslationSpinorPullback r c y hF hJ ψ⟩

end Isomerization
