import Isomerization.IMSEnergy
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Apply the same spatial orthogonal map to every electron position. -/
def rotatePositions (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) : Positions n ≃L[ℝ] Positions n :=
  ContinuousLinearEquiv.piCongrRight fun _ : Fin n => U.toContinuousLinearEquiv

@[simp] theorem rotatePositions_apply (U : Spatial ≃ₗᵢ[ℝ] Spatial) (x : Positions n) (i : Fin n) :
    rotatePositions n U x i = U (x i) := rfl

theorem measurePreserving_rotatePositions (n : ℕ) (U : Spatial ≃ₗᵢ[ℝ] Spatial) :
    MeasurePreserving (rotatePositions n U) volume volume :=
  volume_preserving_pi fun _ : Fin n => U.measurePreserving

private theorem integral_comp_rotatePositions (U : Spatial ≃ₗᵢ[ℝ] Spatial) (f : Positions n → ℝ) :
    (∫ x, f (rotatePositions n U x)) = ∫ x, f x :=
  (measurePreserving_rotatePositions n U).integral_comp
    (rotatePositions n U).toHomeomorph.measurableEmbedding f

/-- Simultaneously rotate the nuclear configuration. -/
def rotateConfiguration (m : Molecule) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (Y : Configuration m) :
    Configuration m :=
  ⟨rotatePositions m.nuclei U Y.val, U.injective.comp Y.property⟩

@[simp] theorem rotateConfiguration_apply (m : Molecule) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (Y : Configuration m) (a : Fin m.nuclei) : (rotateConfiguration m U Y).val a = U (Y.val a) := rfl

theorem rotateConfiguration_symm_rotate (m : Molecule) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (Y : Configuration m) : rotateConfiguration m U.symm (rotateConfiguration m U Y) = Y := by
  apply Subtype.ext
  funext a
  simp

theorem invDistance_rotate (U : Spatial ≃ₗᵢ[ℝ] Spatial) (x y : Spatial) :
    invDistance (U x) (U y) = invDistance x y := by
  simp only [invDistance, U.isometry.dist_eq]

private theorem totalFragmentPotential_rotate (m : Molecule) (Y : Configuration m)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (x : Positions n) :
    nuclearRepulsion m (rotateConfiguration m U Y) +
      fragmentElectronicPotential m (rotateConfiguration m U Y) (rotatePositions n U x) =
    nuclearRepulsion m Y + fragmentElectronicPotential m Y x := by
  change nuclearRepulsion m (rotateConfiguration m U Y) +
    (repulsionSum (fun _ => 1) (rotatePositions n U x) -
      ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (U (x i)) (U (Y.val a))) =
    nuclearRepulsion m Y + (repulsionSum (fun _ => 1) x -
      ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a))
  simp only [nuclearRepulsion, repulsionSum, rotateConfiguration_apply, rotatePositions_apply, invDistance_rotate]

/-- Rotate each spin component by pullback, with the spin labels fixed. -/
def rotateSpinor (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : Spinor n) : Spinor n :=
  fun s x => ψ s (rotatePositions n U.symm x)

theorem rotateSpinor_symm_rotate (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : Spinor n) :
    rotateSpinor U.symm (rotateSpinor U ψ) = ψ := by
  funext s x
  apply congrArg (ψ s)
  funext i
  simp

theorem rotateSpinor_antisymmetric (U : Spatial ≃ₗᵢ[ℝ] Spatial) {ψ : Spinor n}
    (hψ : antisymmetric ψ) : antisymmetric (rotateSpinor U ψ) := by
  intro p s x
  exact hψ p s (rotatePositions n U.symm x)

theorem rotateSpinor_smooth (U : Spatial ≃ₗᵢ[ℝ] Spatial) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    ∀ s, ContDiff ℝ ∞ (rotateSpinor U ψ s) ∧ HasCompactSupport (rotateSpinor U ψ s) := by
  intro s
  exact ⟨(hψ s).1.comp (rotatePositions n U.symm).toContinuousLinearMap.contDiff,
    (hψ s).2.comp_homeomorph (rotatePositions n U.symm).toHomeomorph⟩

theorem mass_rotateSpinor (U : Spatial ≃ₗᵢ[ℝ] Spatial) (ψ : Spinor n) :
    mass (rotateSpinor U ψ) = mass ψ := by
  unfold mass
  exact Finset.sum_congr rfl fun s _ =>
    integral_comp_rotatePositions U.symm (fun x => ‖ψ s x‖ ^ 2)

theorem rotateSpinor_testState (U : Spatial ≃ₗᵢ[ℝ] Spatial) {ψ : Spinor n}
    (hψ : testState ψ) : testState (rotateSpinor U ψ) :=
  ⟨rotateSpinor_antisymmetric U hψ.1, rotateSpinor_smooth U hψ.2.1,
    (mass_rotateSpinor U ψ).trans hψ.2.2⟩

private theorem sum_sq_apply_orthonormalBasis (L : Spatial →L[ℝ] ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Spatial) :
    (∑ j, (L (b j)) ^ 2) = ‖L.adjoint 1‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_left]
  apply Finset.sum_congr rfl
  intro j _
  rw [L.adjoint_inner_left]
  rw [RCLike.inner_apply, map_one, mul_one, Real.norm_eq_abs, sq_abs]

/- Apply real Parseval to the real and imaginary components of the derivative. -/
private theorem sum_norm_sq_apply_orthonormalBasis (L : Spatial →L[ℝ] ℂ)
    (b : OrthonormalBasis (Fin 3) ℝ Spatial) :
    (∑ j, ‖L (b j)‖ ^ 2) =
      ‖(Complex.reCLM.comp L).adjoint 1‖ ^ 2 + ‖(Complex.imCLM.comp L).adjoint 1‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib]
  rw [← sum_sq_apply_orthonormalBasis (Complex.reCLM.comp L) b,
    ← sum_sq_apply_orthonormalBasis (Complex.imCLM.comp L) b]
  rfl

private theorem rotatePositions_coordinateDirection (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (i : Fin n) (j : Fin 3) :
    rotatePositions n U (coordinateDirection i j) =
      (ContinuousLinearMap.single ℝ (fun _ : Fin n => Spatial) i)
        (U (EuclideanSpace.single j 1)) := by
  funext a
  by_cases h : a = i
  · subst a
    simp [coordinateDirection, ContinuousLinearMap.single]
  · simp [coordinateDirection, ContinuousLinearMap.single, Pi.single_eq_of_ne h]

theorem rotateSpinor_directional_norm_sq (U : Spatial ≃ₗᵢ[ℝ] Spatial) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s)) (s : Spins n) (x : Positions n) (i : Fin n) :
    (∑ j, ‖fderiv ℝ (rotateSpinor U ψ s) x (coordinateDirection i j)‖ ^ 2) =
      ∑ j, ‖fderiv ℝ (ψ s) (rotatePositions n U.symm x) (coordinateDirection i j)‖ ^ 2 := by
  let F := rotatePositions n U.symm
  let T := fderiv ℝ (ψ s) (F x)
  have hd : fderiv ℝ (rotateSpinor U ψ s) x = T.comp F.toContinuousLinearMap :=
    (((hψ s).differentiable (by simp) (F x)).hasFDerivAt.comp x
      F.toContinuousLinearMap.hasFDerivAt).fderiv
  let L := T.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Spatial) i)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have h₁ (j : Fin 3) : fderiv ℝ (rotateSpinor U ψ s) x (coordinateDirection i j) =
      L ((b.map U.symm) j) := by
    rw [hd]
    change T (rotatePositions n U.symm (coordinateDirection i j)) = _
    rw [rotatePositions_coordinateDirection]
    simp only [L, b, OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply]
  have h₂ (j : Fin 3) : fderiv ℝ (ψ s) (rotatePositions n U.symm x) (coordinateDirection i j) =
      L (b j) := by
    simp only [L, b, EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply]
    rfl
  simp only [h₁, h₂, sum_norm_sq_apply_orthonormalBasis]

theorem kineticEnergy_rotateSpinor (U : Spatial ≃ₗᵢ[ℝ] Spatial) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s)) : kineticEnergy (rotateSpinor U ψ) = kineticEnergy ψ := by
  unfold kineticEnergy electronKineticEnergy
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [rotateSpinor_directional_norm_sq U hψ]
  exact integral_comp_rotatePositions U.symm
    (fun x => ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2)

theorem unnormalizedFragmentEnergyForm_rotate (m : Molecule) (Y : Configuration m)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    unnormalizedFragmentEnergyForm m (rotateConfiguration m U Y) n (rotateSpinor U ψ) =
      unnormalizedFragmentEnergyForm m Y n ψ := by
  rw [unnormalizedFragmentEnergyForm_eq_integral_density m _ _ (rotateSpinor_smooth U hψ),
    unnormalizedFragmentEnergyForm_eq_integral_density m Y _ hψ]
  have hpot (x : Positions n) : nuclearRepulsion m (rotateConfiguration m U Y) +
      fragmentElectronicPotential m (rotateConfiguration m U Y) x =
      nuclearRepulsion m Y + fragmentElectronicPotential m Y (rotatePositions n U.symm x) := by
    simpa only [rotateConfiguration_symm_rotate] using
      (totalFragmentPotential_rotate m (rotateConfiguration m U Y) U.symm x).symm
  apply Finset.sum_congr rfl
  intro s _
  change (∫ x, fragmentFormDensity m (rotateConfiguration m U Y) (rotateSpinor U ψ) s x) = _
  unfold fragmentFormDensity
  simp only [rotateSpinor_directional_norm_sq U (fun s => (hψ s).1), hpot]
  exact integral_comp_rotatePositions U.symm (fragmentFormDensity m Y ψ s)

theorem fragmentEnergyForm_rotate (m : Molecule) (Y : Configuration m)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) {ψ : Spinor n} (hψ : testState ψ) :
    fragmentEnergyForm m (rotateConfiguration m U Y) n (rotateSpinor U ψ) =
      fragmentEnergyForm m Y n ψ := by
  rw [← unnormalizedFragmentEnergyForm_of_testState m _ (rotateSpinor_testState U hψ),
    ← unnormalizedFragmentEnergyForm_of_testState m Y hψ]
  exact unnormalizedFragmentEnergyForm_rotate m Y U hψ.2.1

theorem fragmentGroundEnergy_rotate (m : Molecule) (Y : Configuration m)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (n : ℕ) :
    fragmentGroundEnergy m (rotateConfiguration m U Y) n = fragmentGroundEnergy m Y n := by
  unfold fragmentGroundEnergy
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨rotateSpinor U.symm ψ, rotateSpinor_testState U.symm hψ, by
      simpa only [rotateConfiguration_symm_rotate] using
        fragmentEnergyForm_rotate m (rotateConfiguration m U Y) U.symm hψ⟩
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨rotateSpinor U ψ, rotateSpinor_testState U hψ, fragmentEnergyForm_rotate m Y U hψ⟩

end Isomerization
