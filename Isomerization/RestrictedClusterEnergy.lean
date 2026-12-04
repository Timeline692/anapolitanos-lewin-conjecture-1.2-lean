import Isomerization.ClusterSectorEnergy

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The energy density from the selected electrons and a specified nuclear fragment. -/
def restrictedFragmentFormDensity (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n) (s : Spins n) (x : Positions n) : ℝ :=
  (∑ i ∈ S, ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2) +
    (nuclearRepulsion m Y + restrictedElectronicPotential m Y S x) * ‖ψ s x‖ ^ 2

theorem restrictedFragmentFormDensity_integrable (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (s : Spins n) :
    Integrable (restrictedFragmentFormDensity m Y S ψ s) := by
  obtain ⟨hd, hc⟩ := hψ s
  have hT : Integrable (fun x => ∑ i ∈ S, ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2) :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
      continuous_compact_mass_integrable
        ((hd.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hc.fderiv_apply ℝ (coordinateDirection i j)))
  let w (x : Positions n) := ‖ψ s x‖ ^ 2
  have hw : Continuous w := hd.continuous.norm.pow 2
  have hwc : HasCompactSupport w := hc.norm.mono (by simp [w])
  have hN : Integrable (fun x => nuclearRepulsion m Y * w x) :=
    (continuous_compact_mass_integrable hd.continuous hc).const_mul _
  have hP : Integrable (fun x =>
      (∑ i ∈ S, ∑ j ∈ S, if i < j then invDistance (x i) (x j) else 0) * w x) := by
    simp only [Finset.sum_mul]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    by_cases h : i < j
    · simpa only [if_pos h] using integrable_weighted_electron_electron i j hw hwc
    · simp [h]
  have hA : Integrable (fun x =>
      (∑ i ∈ S, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)) * w x) := by
    simp only [Finset.sum_mul, mul_assoc]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun a _ =>
      (integrable_weighted_electron_nucleus i (Y.val a) hw hwc).const_mul _
  unfold restrictedFragmentFormDensity restrictedElectronicPotential
  simp only [add_mul, sub_mul]
  exact hT.add (hN.add (hP.sub hA))

theorem restrictedFragmentFormDensity_eq_slice (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n) (hψ : ∀ s, Differentiable ℝ (ψ s))
    (s : Spins S.card) (t : Spins (n - S.card)) (x : Positions S.card) (y : Positions (n - S.card)) :
    restrictedFragmentFormDensity m Y S ψ ((electronicClusterSpinSplit S).symm (s, t))
        ((electronicClusterFinSplit S).symm (x, y)) =
      fragmentFormDensity m Y (sliceClusterSpinor S ψ t y) s x := by
  unfold restrictedFragmentFormDensity fragmentFormDensity
  simp_rw [sliceClusterSpinor_directionalDerivative S ψ hψ s t x y]
  let T (i : Fin n) := ∑ j, ‖fderiv ℝ (ψ ((electronicClusterSpinSplit S).symm (s, t)))
    ((electronicClusterFinSplit S).symm (x, y)) (coordinateDirection i j)‖ ^ 2
  change (∑ i ∈ S, T i) + _ = (∑ i : Fin S.card, T ((clusterInsideIndex S).symm i)) + _
  rw [sum_clusterInside S T, restrictedElectronicPotential_eq_cluster, MeasurableEquiv.apply_symm_apply]
  rfl

/-- The energy attributable to one assigned group bounds its isolated
fragment ground energy times the mass of the full sector. -/
theorem restrictedFragmentEnergy_ge (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hanti : ∀ t y, antisymmetric (sliceClusterSpinor S ψ t y)) :
    fragmentGroundEnergy m Y S.card * mass ψ ≤
      ∑ s, ∫ x, restrictedFragmentFormDensity m Y S ψ s x := by
  let e := electronicClusterSpinSplit S
  let p := electronicClusterFinSplit S
  let f := restrictedFragmentFormDensity m Y S ψ
  let w (s : Spins n) (x : Positions n) := ‖ψ s x‖ ^ 2
  let F (s : Spins S.card) (t : Spins (n - S.card)) (xy : Positions S.card × Positions (n - S.card)) :=
    f (e.symm (s, t)) (p.symm xy)
  let W (s : Spins S.card) (t : Spins (n - S.card)) (xy : Positions S.card × Positions (n - S.card)) :=
    w (e.symm (s, t)) (p.symm xy)
  have hf := restrictedFragmentFormDensity_integrable m Y S ψ hψ
  have hw (s : Spins n) : Integrable (w s) :=
    continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2
  have hF s t : Integrable (F s t) :=
    (integrable_electronicClusterFinSplit_iff S _).mpr (hf (e.symm (s, t)))
  have hW s t : Integrable (W s t) :=
    (integrable_electronicClusterFinSplit_iff S _).mpr (hw (e.symm (s, t)))
  have hmass : mass ψ = ∑ t, ∫ y, ∑ s, ∫ x, W s t (x, y) := clusterSpinIntegral S w hw
  have hform : (∑ s, ∫ x, f s x) = ∑ t, ∫ y, ∑ s, ∫ x, F s t (x, y) :=
    clusterSpinIntegral S f hf
  change _ ≤ ∑ s, ∫ x, f s x
  rw [hmass, hform, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← integral_const_mul]
  refine integral_mono ((integrable_finset_sum _ fun s _ => (hW s t).integral_prod_right).const_mul _)
    (integrable_finset_sum _ fun s _ => (hF s t).integral_prod_right) ?_
  intro y
  let u : FermionFormCore S.card := ⟨sliceClusterSpinor S ψ t y, hanti t y,
    sliceClusterSpinor_smooth S hψ t y⟩
  change fragmentGroundEnergy m Y S.card * mass u.val ≤ ∑ s, ∫ x, F s t (x, y)
  refine (rawFragmentEnergy_ge_ground_mul_mass m Y u).trans_eq ?_
  rw [unnormalizedFragmentEnergyForm_eq_integral_density m Y u.val u.property.2]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact (restrictedFragmentFormDensity_eq_slice m Y S ψ
    (fun s => (hψ s).1.differentiable (by simp)) s t x y).symm

end Isomerization
