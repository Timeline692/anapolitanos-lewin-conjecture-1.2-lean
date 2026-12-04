import Isomerization.CoulombExteriorPoleAverage
import Isomerization.MultiClusterIonicFieldChange

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The Coulomb field of one shifted fragment in the original correlated
representative. Its argument is the displacement of the fragment, and the
sum over assignments supplies the physical normalization. -/
def representativeIonicShiftField (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (a : ι)
    (q : ElectronAllocation ι n) (v : FermionAmbientL2 n) (z : Spatial) : ℝ :=
  (occupationAssignmentCellCount q : ℝ) *
    ∑ s : Spins n, ∑ i ∈ assignedCoulombParticleIndices m ν σ a,
      ∑ j ∈ (assignedCoulombParticleIndices m ν σ a)ᶜ,
        (moleculeCoulombParticleCharge m n i * moleculeCoulombParticleCharge m n j) *
          ∫ x, ‖v s x‖ ^ 2 * invDistance z
            (moleculeCoulombPosition m Y j x - moleculeCoulombPosition m Y i x)

omit [DecidableEq ι] in
set_option maxHeartbeats 3000000 in
/-- The correlated physical shift field obeys the local ball mean identity
outside the spectator exclusion balls. The representative need not be a
tensor product. The margin `ε` keeps all contributing Coulomb poles away
from the averaging ball. -/
theorem integral_ball_representativeIonicShiftField_eq
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) (q : ElectronAllocation ι n)
    {r : ℝ} (c : ι → Spatial) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (z : Spatial) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hSep : ∀ b ≠ a, R + ε + 2 * r ≤ dist z (c b - c a)) :
    let F := representativeIonicShiftField m Y ν σ a q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val))
    (∫ y in ball z R, F y) = (volume : Measure Spatial).real (ball z R) * F z := by
  intro F
  let v := occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)
  let I := assignedCoulombParticleIndices m ν σ a
  let p (i : Fin m.nuclei ⊕ Fin n) := moleculeCoulombPosition m Y i (n := n)
  let l (i : Fin m.nuclei ⊕ Fin n) := i.elim ν σ
  let w (i : Fin m.nuclei ⊕ Fin n) := moleculeCoulombParticleCharge m n i
  let g (s : Spins n) (i j : Fin m.nuclei ⊕ Fin n) (y : Spatial) :=
    (w i * w j) * ∫ x, ‖v s x‖ ^ 2 * invDistance y (p j x - p i x)
  let L := (volume : Measure Spatial).real (ball z R)
  have hMeas (i : Fin m.nuclei ⊕ Fin n) : Measurable (p i) := by
    cases i
    · exact measurable_const
    · exact measurable_pi_apply _
  have hOff (s : Spins n) : ∀ᵐ x : Positions n ∂volume, x ∉ clusterAssignmentCell r c σ → v s x = 0 :=
    (occupationAssignmentPhysicalComponent_ae r c σ (formEmbedding n u.val) s).mono fun x hx hx' =>
      hx.trans (indicator_of_notMem hx' _)
  have hPoint (x : Positions n) (h : x ∈ clusterAssignmentCell r c σ)
      (i : Fin m.nuclei ⊕ Fin n) : dist (p i x) (c (l i)) ≤ r := by
    cases i with
    | inl i => exact hY i
    | inr i => exact (h i).le
  have hPole (s : Spins n) (i : Fin m.nuclei ⊕ Fin n) (hi : i ∈ I)
      (j : Fin m.nuclei ⊕ Fin n) (hj : j ∈ Iᶜ) :
      ∀ᵐ x : Positions n ∂volume, ‖v s x‖ ^ 2 ≠ 0 → R + ε ≤ dist z (p j x - p i x) := by
    have hi' : l i = a := (mem_assignedCoulombParticleIndices m ν σ a i).mp hi
    have hj' : l j ≠ a := fun h => (Finset.mem_compl.mp hj)
      ((mem_assignedCoulombParticleIndices m ν σ a j).mpr h)
    filter_upwards [hOff s] with x hx hMass
    have hx' : x ∈ clusterAssignmentCell r c σ := by
      by_contra h
      exact hMass (by simp [hx h])
    have hiR := hPoint x hx' i
    have hjR := hPoint x hx' j
    have hClose : dist (p j x - p i x) (c (l j) - c a) ≤ 2 * r := by
      rw [dist_eq_norm, show p j x - p i x - (c (l j) - c a) =
        (p j x - c (l j)) - (p i x - c a) by abel]
      rw [hi', dist_eq_norm] at hiR
      rw [dist_eq_norm] at hjR
      exact (norm_sub_le _ _).trans (by linarith only [hiR, hjR])
    linarith only [hSep (l j) hj', hClose, dist_triangle z (p j x - p i x) (c (l j) - c a)]
  have hAvg (s : Spins n) (i : Fin m.nuclei ⊕ Fin n) (hi : i ∈ I)
      (j : Fin m.nuclei ⊕ Fin n) (hj : j ∈ Iᶜ) :
      IntegrableOn (g s i j) (ball z R) ∧
        (∫ y in ball z R, g s i j y) = L * g s i j z := by
    have h := integral_ball_weighted_poles_eq volume (fun x => p j x - p i x) ((hMeas j).sub (hMeas i))
      (fun x => ‖v s x‖ ^ 2) (spinorL2_integrable_norm_sq (v s))
      ((Lp.stronglyMeasurable (v s)).measurable.norm.pow measurable_const) z hR hε (hPole s i hi j hj)
    refine ⟨h.1.const_mul _, ?_⟩
    dsimp only [g, L]
    rw [integral_const_mul, h.2]
    ring
  change (∫ y in ball z R, (occupationAssignmentCellCount q : ℝ) *
    ∑ s : Spins n, ∑ i ∈ I, ∑ j ∈ Iᶜ, g s i j y) =
      L * ((occupationAssignmentCellCount q : ℝ) * ∑ s : Spins n, ∑ i ∈ I, ∑ j ∈ Iᶜ, g s i j z)
  rw [integral_const_mul, integral_finset_sum _ (fun s _ =>
    integrable_finset_sum _ fun i hi => integrable_finset_sum _ fun j hj => (hAvg s i hi j hj).1)]
  rw [mul_left_comm L]
  apply congrArg ((occupationAssignmentCellCount q : ℝ) * ·)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finset_sum _ (fun i hi => integrable_finset_sum _ fun j hj => (hAvg s i hi j hj).1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ (fun j hj => (hAvg s i hi j hj).1)]
  exact Finset.sum_congr rfl fun j hj => (hAvg s i hi j hj).2

open private assignedFragmentCoulombField_eq_compl from Isomerization.MultiClusterIonicFieldChange in
set_option maxHeartbeats 2200000 in
/-- The pole representation is exactly the representative expectation of
the literal physical field at a shifted, separated nuclear layout. -/
theorem representativeIonicShiftField_eq_physical_expectation
    (m : Molecule) (Y W : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) (q : ElectronAllocation ι n)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (z : Spatial) (hSep : ∀ b ≠ a, 4 * r ≤ dist z (c b - c a))
    (hN : ∀ j, W.val j = Y.val j + if ν j = a then z else 0) :
    let v := occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)
    representativeIonicShiftField m Y ν σ a q v z =
      (occupationAssignmentCellCount q : ℝ) * ∑ s : Spins n, ∫ x,
        assignedFragmentCoulombField m W ν σ (x + fun i => if σ i = a then z else 0) a *
          ‖v s x‖ ^ 2 := by
  intro v
  let I := assignedCoulombParticleIndices m ν σ a
  let w := moleculeCoulombParticleCharge m n
  let p (i : Fin m.nuclei ⊕ Fin n) := moleculeCoulombPosition m Y i (n := n)
  let l (i : Fin m.nuclei ⊕ Fin n) := i.elim ν σ
  let g (s : Spins n) (i j : Fin m.nuclei ⊕ Fin n) (x : Positions n) :=
    (w i * w j) * (‖v s x‖ ^ 2 * invDistance z (p j x - p i x))
  have hField (x : Positions n) :
      assignedFragmentCoulombField m W ν σ (x + fun i => if σ i = a then z else 0) a =
        ∑ i ∈ I, ∑ j ∈ Iᶜ, w i * w j * invDistance z (p j x - p i x) := by
    rw [assignedFragmentCoulombField_eq_compl]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hP (k : Fin m.nuclei ⊕ Fin n) :
        moleculeCoulombPosition m W k (x + fun t => if σ t = a then z else 0) =
          p k x + if l k = a then z else 0 := by
      cases k with
      | inl k => exact hN k
      | inr k => rfl
    have hi' : l i = a := (mem_assignedCoulombParticleIndices m ν σ a i).mp hi
    have hj' : l j ≠ a := fun h => (Finset.mem_compl.mp hj)
      ((mem_assignedCoulombParticleIndices m ν σ a j).mpr h)
    rw [hP i, hP j, if_pos hi', if_neg hj', add_zero, invDistance, invDistance, dist_eq_norm, dist_eq_norm]
    congr 2
    abel_nf
  have hOff (s : Spins n) : ∀ᵐ x : Positions n ∂volume, x ∉ clusterAssignmentCell r c σ → v s x = 0 :=
    (occupationAssignmentPhysicalComponent_ae r c σ (formEmbedding n u.val) s).mono fun x hx hx' =>
      hx.trans (indicator_of_notMem hx' _)
  have hPoint (x : Positions n) (h : x ∈ clusterAssignmentCell r c σ)
      (i : Fin m.nuclei ⊕ Fin n) : dist (p i x) (c (l i)) ≤ r := by
    cases i with
    | inl i => exact hY i
    | inr i => exact (h i).le
  have hMeas (i : Fin m.nuclei ⊕ Fin n) : Measurable (p i) := by
    cases i
    · exact measurable_const
    · exact measurable_pi_apply _
  have hInt (s : Spins n) (i : Fin m.nuclei ⊕ Fin n) (hi : i ∈ I)
      (j : Fin m.nuclei ⊕ Fin n) (hj : j ∈ Iᶜ) : Integrable (g s i j) := by
    apply Integrable.const_mul
    refine ((spinorL2_integrable_norm_sq (v s)).mul_const (2 * r)⁻¹).mono' ?_ ?_
    · exact ((Lp.aestronglyMeasurable (v s)).norm.pow 2).mul
        (measurable_const.dist ((hMeas j).sub (hMeas i))).inv.aestronglyMeasurable
    have hi' : l i = a := (mem_assignedCoulombParticleIndices m ν σ a i).mp hi
    have hj' : l j ≠ a := fun h => (Finset.mem_compl.mp hj)
      ((mem_assignedCoulombParticleIndices m ν σ a j).mpr h)
    filter_upwards [hOff s] with x hx
    by_cases hCell : x ∈ clusterAssignmentCell r c σ
    · have hiR := hPoint x hCell i
      have hjR := hPoint x hCell j
      have hClose : dist (p j x - p i x) (c (l j) - c a) ≤ 2 * r := by
        rw [dist_eq_norm, show p j x - p i x - (c (l j) - c a) =
          (p j x - c (l j)) - (p i x - c a) by abel]
        rw [hi', dist_eq_norm] at hiR
        rw [dist_eq_norm] at hjR
        exact (norm_sub_le _ _).trans (by linarith only [hiR, hjR])
      have hGap : 2 * r ≤ dist z (p j x - p i x) := by
        linarith only [hSep (l j) hj', hClose, dist_triangle z (p j x - p i x) (c (l j) - c a)]
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _), invDistance,
        Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg)]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2 * r) hGap)
        (sq_nonneg _)
    · simp [hx hCell]
  unfold representativeIonicShiftField
  apply congrArg ((occupationAssignmentCellCount q : ℝ) * ·)
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [hField, Finset.sum_mul, mul_assoc, mul_comm (invDistance z _) (‖v s _‖ ^ 2)]
  simp only [g, mul_assoc] at hInt
  rw [integral_finset_sum _ (fun i hi => integrable_finset_sum _ fun j hj => hInt s i hi j hj)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finset_sum _ (fun j hj => hInt s i hi j hj)]
  exact Finset.sum_congr rfl fun j _ => by simp only [integral_const_mul, w, p]

end Isomerization
