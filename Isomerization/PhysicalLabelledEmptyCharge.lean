import Isomerization.PhysicalLabelledOccupationMass
import Isomerization.NuclearFragments

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} {n : ℕ}

/-- Occupation number obtained by assigning each physical electron to its
spatial label. -/
def spatialLabelOccupation (label : Spatial → ι) (a : ι) (x : Positions n) : ℕ := by
  classical
  exact ∑ i : Fin n, if label (x i) = a then 1 else 0

/-- The event that a given label receives no electron. -/
def spatialLabelEmptyRegion (label : Spatial → ι) (a : ι) : Set (Positions n) :=
  ⋂ i : Fin n, {x | label (x i) ≠ a}

theorem spatialLabelEmptyRegion_measurableSet (label : Spatial → ι) (a : ι)
    (hLabel : MeasurableSet {z | label z = a}) :
    MeasurableSet (spatialLabelEmptyRegion (n := n) label a) :=
  MeasurableSet.iInter fun i => hLabel.compl.preimage (measurable_pi_apply i)

theorem spatialLabelOccupation_eq_zero_of_mem (label : Spatial → ι) (a : ι) (x : Positions n)
    (hx : x ∈ spatialLabelEmptyRegion label a) : spatialLabelOccupation label a x = 0 := by
  classical
  simp only [spatialLabelEmptyRegion, mem_iInter, mem_setOf_eq] at hx
  unfold spatialLabelOccupation
  exact Finset.sum_eq_zero fun i _ => if_neg (hx i)

private theorem spatialLabelOccupation_le (label : Spatial → ι) (a : ι) (x : Positions n) :
    spatialLabelOccupation label a x ≤ n := by
  classical
  unfold spatialLabelOccupation
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = _ := by simp

private theorem measurable_spatialLabelOccupation_real (label : Spatial → ι) (a : ι)
    (hLabel : MeasurableSet {z | label z = a}) :
    Measurable (fun x : Positions n => (spatialLabelOccupation label a x : ℝ)) := by
  classical
  have hTerm (i : Fin n) : Measurable (fun x : Positions n => if label (x i) = a then (1 : ℝ) else 0) :=
    Measurable.ite (hLabel.preimage (measurable_pi_apply i)) measurable_const measurable_const
  have hEq (x : Positions n) : (spatialLabelOccupation label a x : ℝ) = ∑ i : Fin n,
      if label (x i) = a then (1 : ℝ) else 0 := by
    unfold spatialLabelOccupation
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
  simpa only [hEq] using (Finset.measurable_sum Finset.univ fun i _ => hTerm i)

/-- Physical net charge of a fragment after the electronic labels are
read from the electron positions. -/
def spatialLabelNetCharge [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (label : Spatial → ι) (a : ι) (x : Positions m.electrons) : ℝ :=
  ((nuclearFragment m ν a).electrons : ℝ) - (spatialLabelOccupation label a x : ℝ)

theorem abs_spatialLabelNetCharge_le [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → ι)
    (label : Spatial → ι) (a : ι) (x : Positions m.electrons) :
    |spatialLabelNetCharge m ν label a x| ≤ (m.electrons : ℝ) := by
  classical
  have hN : (nuclearFragment m ν a).electrons ≤ m.electrons := by
    rw [← sum_nuclearFragment_electrons m ν]
    exact Finset.single_le_sum (f := fun j => (nuclearFragment m ν j).electrons)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hA : ((nuclearFragment m ν a).electrons : ℝ) ≤ m.electrons := by exact_mod_cast hN
  have hE : (spatialLabelOccupation label a x : ℝ) ≤ m.electrons := by
    exact_mod_cast spatialLabelOccupation_le label a x
  unfold spatialLabelNetCharge
  exact abs_le.mpr ⟨by linarith only [hE, Nat.cast_nonneg (α := ℝ) (nuclearFragment m ν a).electrons],
    by linarith only [hA, Nat.cast_nonneg (α := ℝ) (spatialLabelOccupation label a x)]⟩

set_option maxHeartbeats 2200000 in
/-- The expected product of two fragment charges, in the actual normalized
spin density, is bounded from below by the mass of the double-empty event
minus (N^2) times its complementary mass. -/
theorem spatialLabelNetChargeProduct_integral_ge_of_both_empty [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (label : Spatial → ι)
    (hLabel : ∀ a, MeasurableSet {z | label z = a}) (a b : ι)
    (ha : 1 ≤ (nuclearFragment m ν a).electrons) (hb : 1 ≤ (nuclearFragment m ν b).electrons)
    (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1) {δ : ℝ}
    (hEmpty : 1 - δ ≤ closedMassOn (spatialLabelEmptyRegion label a ∩ spatialLabelEmptyRegion label b) u) :
    1 - (1 + (m.electrons : ℝ) ^ 2) * δ ≤ ∫ x,
      spatialLabelNetCharge m ν label a x * spatialLabelNetCharge m ν label b x *
        spinMassDensity (fun s x => u.val (s, none) x) x := by
  let A := spatialLabelEmptyRegion (n := m.electrons) label a ∩ spatialLabelEmptyRegion label b
  let ρ (x : Positions m.electrons) := spinMassDensity (fun s x => u.val (s, none) x) x
  let g (x : Positions m.electrons) := spatialLabelNetCharge m ν label a x * spatialLabelNetCharge m ν label b x
  let M := (m.electrons : ℝ) ^ 2
  have hA : MeasurableSet A := (spatialLabelEmptyRegion_measurableSet label a (hLabel a)).inter
    (spatialLabelEmptyRegion_measurableSet label b (hLabel b))
  have hρ : Integrable ρ := integrable_finset_sum Finset.univ fun s _ => spinorL2_integrable_norm_sq (u.val (s, none))
  have hρ₀ (x : Positions m.electrons) : 0 ≤ ρ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρMass : (∫ x, ρ x) = 1 := by
    change (∫ x, ∑ s : Spins m.electrons, ‖u.val (s, none) x‖ ^ 2) = 1
    rw [integral_finset_sum _ (fun s _ => spinorL2_integrable_norm_sq (u.val (s, none))), ← closedMass_eq_integral, hu]
  have hρA : (∫ x in A, ρ x) = closedMassOn A u := by
    rw [closedMassOn_eq_integral_spinMassAmplitude_sq]
    exact integral_congr_ae (Eventually.of_forall fun x => (Real.sq_sqrt (hρ₀ x)).symm)
  have hMeas (j : ι) : Measurable (spatialLabelNetCharge m ν label j) :=
    measurable_const.sub (measurable_spatialLabelOccupation_real label j (hLabel j))
  have hgMeas : Measurable g := (hMeas a).mul (hMeas b)
  have hg (x : Positions m.electrons) : |g x| ≤ M := by
    dsimp only [g, M]
    rw [abs_mul, pow_two]
    exact mul_le_mul (abs_spatialLabelNetCharge_le m ν label a x)
      (abs_spatialLabelNetCharge_le m ν label b x) (abs_nonneg _) (Nat.cast_nonneg _)
  have hG : Integrable (fun x => g x * ρ x) := by
    refine (hρ.const_mul M).mono' (hgMeas.aestronglyMeasurable.mul hρ.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      change ‖g x * ρ x‖ ≤ M * ρ x
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hρ₀ x)]
      exact mul_le_mul_of_nonneg_right (hg x) (hρ₀ x)
  have hGood (x : Positions m.electrons) (hx : x ∈ A) : 1 ≤ g x := by
    have ha' : (1 : ℝ) ≤ (nuclearFragment m ν a).electrons := by exact_mod_cast ha
    have hb' : (1 : ℝ) ≤ (nuclearFragment m ν b).electrons := by exact_mod_cast hb
    simp only [g, spatialLabelNetCharge, spatialLabelOccupation_eq_zero_of_mem label a x hx.1,
      spatialLabelOccupation_eq_zero_of_mem label b x hx.2, Nat.cast_zero, sub_zero]
    exact one_le_mul_of_one_le_of_one_le ha' hb'
  have hIntA : (∫ x in A, ρ x) ≤ ∫ x in A, g x * ρ x := by
    apply integral_mono_ae hρ.integrableOn hG.integrableOn
    exact (ae_restrict_mem hA).mono fun x hx => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hGood x hx) (hρ₀ x)
  have hIntAc : (∫ x in Aᶜ, -M * ρ x) ≤ ∫ x in Aᶜ, g x * ρ x := by
    apply integral_mono_ae ((hρ.const_mul (-M)).integrableOn) hG.integrableOn
    exact Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (abs_le.mp (hg x)).1 (hρ₀ x)
  have hSplitρ : (∫ x in A, ρ x) + (∫ x in Aᶜ, ρ x) = 1 :=
    (integral_add_compl hA hρ).trans hρMass
  have hSplitG := integral_add_compl hA hG
  have hProb : 1 - δ ≤ ∫ x in A, ρ x := hρA.symm ▸ hEmpty
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  rw [integral_const_mul] at hIntAc
  have hLoss := mul_le_mul_of_nonneg_left (show (∫ x in Aᶜ, ρ x) ≤ δ by linarith only [hSplitρ, hProb]) hM
  change 1 - (1 + M) * δ ≤ ∫ x, g x * ρ x
  nlinarith only [hIntA, hIntAc, hSplitG, hProb, hLoss]

end Isomerization
