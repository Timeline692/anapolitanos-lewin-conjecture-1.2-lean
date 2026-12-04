import Isomerization.ClusterComplementSplit
import Isomerization.DecoupledFragmentEnergy

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

private def particleCoordinatesCast {A : Type*} {a b : ℕ} (h : a = b) (x : Fin a → A) : Fin b → A :=
  x ∘ Fin.cast h.symm

private def particleSpinorCast {a b : ℕ} (h : a = b) (ψ : Spinor a) : Spinor b :=
  fun s x => ψ (particleCoordinatesCast h.symm s) (particleCoordinatesCast h.symm x)

private theorem particleSpinorCast_mass {a b : ℕ} (h : a = b) (ψ : Spinor a) :
    mass (particleSpinorCast h ψ) = mass ψ := by
  cases h
  rfl

private theorem particleSpinorCast_energy {a b : ℕ} (h : a = b) (m : Molecule) (Y : Configuration m)
    (ψ : Spinor a) : unnormalizedFragmentEnergyForm m Y b (particleSpinorCast h ψ) =
      unnormalizedFragmentEnergyForm m Y a ψ := by
  cases h
  rfl

private theorem particleSpinorCast_smooth {a b : ℕ} (h : a = b) (ψ : Spinor a)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    ∀ s, ContDiff ℝ ∞ (particleSpinorCast h ψ s) ∧ HasCompactSupport (particleSpinorCast h ψ s) := by
  cases h
  simpa [particleSpinorCast, particleCoordinatesCast] using hψ

private theorem particleSpinorCast_antisymmetric {a b : ℕ} (h : a = b) (ψ : Spinor a)
    (hψ : antisymmetric ψ) : antisymmetric (particleSpinorCast h ψ) := by
  cases h
  simpa [particleSpinorCast, particleCoordinatesCast] using hψ

private theorem integrable_particleCoordinatesCast {a b : ℕ} (h : a = b) (f : Positions b → ℝ)
    (hf : Integrable f) : Integrable (fun x : Positions a => f (particleCoordinatesCast h x)) := by
  cases h
  simpa [particleCoordinatesCast] using hf

private theorem sum_integrals_particleCoordinatesCast {a b : ℕ} (h : a = b) (f : Spins b → Positions b → ℝ) :
    (∑ s : Spins a, ∫ x : Positions a, f (particleCoordinatesCast h s) (particleCoordinatesCast h x)) =
      ∑ s : Spins b, ∫ x : Positions b, f s x := by
  cases h
  simp [particleCoordinatesCast]

/-- The frozen slice on the right with the product-space indexing of `S`. -/
def rightSliceClusterSpinor (S : Finset (Fin n)) (ψ : Spinor n) (s : Spins S.card) (x : Positions S.card) :
    Spinor (n - S.card) :=
  fun t y => ψ ((electronicClusterSpinSplit S).symm (s, t))
    ((electronicClusterFinSplit S).symm (x, y))

private theorem spinSplit_symm_compl_cast (S : Finset (Fin n)) (s : Spins S.card)
    (t : Spins (n - S.card)) :
    (electronicClusterSpinSplit Sᶜ).symm
      (particleCoordinatesCast (clusterComplementCard S).symm t,
        particleCoordinatesCast (clusterComplementRemainder S).symm s) =
      (electronicClusterSpinSplit S).symm (s, t) := by
  apply (electronicClusterSpinSplit Sᶜ).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · rw [electronicClusterSpinSplit_compl_fst, Equiv.apply_symm_apply]
    rfl
  · rw [electronicClusterSpinSplit_compl_snd, Equiv.apply_symm_apply]
    rfl

private theorem spatialSplit_symm_compl_cast (S : Finset (Fin n)) (x : Positions S.card)
    (y : Positions (n - S.card)) :
    (electronicClusterFinSplit Sᶜ).symm
      (particleCoordinatesCast (clusterComplementCard S).symm y,
        particleCoordinatesCast (clusterComplementRemainder S).symm x) =
      (electronicClusterFinSplit S).symm (x, y) := by
  apply (electronicClusterFinSplit Sᶜ).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [electronicClusterFinSplit_compl_fst, MeasurableEquiv.apply_symm_apply]
    rfl
  · rw [electronicClusterFinSplit_compl_snd, MeasurableEquiv.apply_symm_apply]
    rfl

private theorem rightSliceClusterSpinor_eq_cast (S : Finset (Fin n)) (ψ : Spinor n)
    (s : Spins S.card) (x : Positions S.card) :
    rightSliceClusterSpinor S ψ s x = particleSpinorCast (clusterComplementCard S)
      (sliceClusterSpinor Sᶜ ψ (particleCoordinatesCast (clusterComplementRemainder S).symm s)
        (particleCoordinatesCast (clusterComplementRemainder S).symm x)) := by
  funext t y
  unfold rightSliceClusterSpinor particleSpinorCast sliceClusterSpinor
  rw [spinSplit_symm_compl_cast, spatialSplit_symm_compl_cast]

theorem rightSliceClusterSpinor_smooth (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (s : Spins S.card) (x : Positions S.card) :
    ∀ t, ContDiff ℝ ∞ (rightSliceClusterSpinor S ψ s x t) ∧
      HasCompactSupport (rightSliceClusterSpinor S ψ s x t) := by
  rw [rightSliceClusterSpinor_eq_cast]
  exact particleSpinorCast_smooth _ _ (sliceClusterSpinor_smooth Sᶜ hψ _ _)

theorem rightSliceClusterSpinor_antisymmetric (S : Finset (Fin n)) (ψ : Spinor n)
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ ψ t y)) (s : Spins S.card) (x : Positions S.card) :
    antisymmetric (rightSliceClusterSpinor S ψ s x) := by
  rw [rightSliceClusterSpinor_eq_cast]
  exact particleSpinorCast_antisymmetric _ _ (hanti _ _)

theorem integrable_rightSliceClusterSpinor_energy (m : Molecule) (Y : Configuration m) (S : Finset (Fin n))
    (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (s : Spins S.card) :
    Integrable (fun x : Positions S.card =>
      unnormalizedFragmentEnergyForm m Y (n - S.card) (rightSliceClusterSpinor S ψ s x)) := by
  simp_rw [rightSliceClusterSpinor_eq_cast, particleSpinorCast_energy]
  exact integrable_particleCoordinatesCast (clusterComplementRemainder S).symm _
    (integrable_sliceClusterSpinor_energy m Y Sᶜ ψ hψ
      (particleCoordinatesCast (clusterComplementRemainder S).symm s))

theorem integrable_rightSliceClusterSpinor_mass (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (s : Spins S.card) :
    Integrable (fun x : Positions S.card => mass (rightSliceClusterSpinor S ψ s x)) := by
  simp_rw [rightSliceClusterSpinor_eq_cast, particleSpinorCast_mass]
  exact integrable_particleCoordinatesCast (clusterComplementRemainder S).symm _
    (integrable_sliceClusterSpinor_mass Sᶜ ψ hψ (particleCoordinatesCast (clusterComplementRemainder S).symm s))

/-- The true complement restricted energy is the right partial energy in
the product indexing of the original assignment. -/
theorem restrictedFragmentEnergy_eq_integral_rightSlices (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    restrictedFragmentEnergy m Y Sᶜ ψ = ∑ s : Spins S.card, ∫ x : Positions S.card,
      unnormalizedFragmentEnergyForm m Y (n - S.card) (rightSliceClusterSpinor S ψ s x) := by
  rw [restrictedFragmentEnergy_eq_integral_slices m Y Sᶜ ψ hψ]
  simp_rw [rightSliceClusterSpinor_eq_cast, particleSpinorCast_energy]
  exact (sum_integrals_particleCoordinatesCast (clusterComplementRemainder S).symm
    (fun t y => unnormalizedFragmentEnergyForm m Y (Sᶜ : Finset (Fin n)).card (sliceClusterSpinor Sᶜ ψ t y))).symm

theorem mass_eq_integral_rightSlices (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    mass ψ = ∑ s : Spins S.card, ∫ x : Positions S.card, mass (rightSliceClusterSpinor S ψ s x) := by
  rw [mass_eq_integral_slices Sᶜ ψ hψ]
  simp_rw [rightSliceClusterSpinor_eq_cast, particleSpinorCast_mass]
  exact (sum_integrals_particleCoordinatesCast (clusterComplementRemainder S).symm
    (fun t y => mass (sliceClusterSpinor Sᶜ ψ t y))).symm

end Isomerization
