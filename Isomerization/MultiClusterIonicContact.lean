import Isomerization.ClosedFragmentTranslationCoulombTrace
import Isomerization.ClusterOccupationGeometry

open Filter MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Nuclear charges are positive and electronic charges are minus one. -/
def moleculeCoulombParticleCharge (m : Molecule) (n : ℕ) : (Fin m.nuclei ⊕ Fin n) → ℝ
  | .inl i => m.charge i
  | .inr _ => -1

/-- All particles assigned to a given fragment, including its nuclei. -/
def assignedCoulombParticleIndices (m : Molecule) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) : Finset (Fin m.nuclei ⊕ Fin n) := by
  classical
  exact Finset.univ.filter fun i => i.elim ν σ = a

omit [Fintype ι] in
@[simp] theorem mem_assignedCoulombParticleIndices (m : Molecule) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) (i : Fin m.nuclei ⊕ Fin n) :
    i ∈ assignedCoulombParticleIndices m ν σ a ↔ i.elim ν σ = a := by
  classical
  simp [assignedCoulombParticleIndices]

/-- The total signed charge of the literal particle list is the nuclear
charge minus the assigned electron occupation. -/
theorem sum_assignedCoulombParticleCharge (m : Molecule) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) :
    (∑ i ∈ assignedCoulombParticleIndices m ν σ a, moleculeCoulombParticleCharge m n i) =
      ((nuclearFragment m ν a).electrons : ℝ) - (clusterAssignmentAllocation σ).val a := by
  classical
  rw [assignedCoulombParticleIndices, Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, moleculeCoulombParticleCharge]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_neg_one, ← sub_eq_add_neg, clusterAssignmentAllocation_apply, nuclearFragment_electrons_eq,
    Nat.cast_sum]
  rfl

/-- The absolute charge sum on a fragment has the same two contributions
with the electronic term taken positively. -/
theorem sum_abs_assignedCoulombParticleCharge (m : Molecule) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) :
    (∑ i ∈ assignedCoulombParticleIndices m ν σ a, |moleculeCoulombParticleCharge m n i|) =
      ((nuclearFragment m ν a).electrons : ℝ) + (clusterAssignmentAllocation σ).val a := by
  classical
  rw [assignedCoulombParticleIndices, Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, moleculeCoulombParticleCharge, Nat.abs_cast, abs_neg, abs_one]
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, clusterAssignmentAllocation_apply, nuclearFragment_electrons_eq, Nat.cast_sum]
  rfl

/-- The actual interfragment Coulomb sum for two labelled clusters, using
their nuclear labels and the supplied assignment of electronic labels. -/
def assignedFragmentCrossCoulomb (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (x : Positions n) (a b : ι) : ℝ :=
  ∑ i ∈ assignedCoulombParticleIndices m ν σ a,
    ∑ j ∈ assignedCoulombParticleIndices m ν σ b,
      moleculeCoulombParticleCharge m n i * moleculeCoulombParticleCharge m n j *
        (dist (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x))⁻¹

/-- Exterior cross-distance errors are bounded by the sum of position
offsets divided by the square of the centre separation. -/
theorem abs_inv_dist_sub_inv_centre_dist_le_of_offsets
    (p q c d : Spatial) (h : 0 < dist c d)
    (hNear : dist p c + dist q d ≤ dist c d / 2) :
    |(dist p q)⁻¹ - (dist c d)⁻¹| ≤
      2 * (dist p c + dist q d) / dist c d ^ (2 : ℕ) := by
  have hDiff : |dist p q - dist c d| ≤ dist p c + dist q d := by
    simpa only [Real.dist_eq] using dist_dist_dist_le p q c d
  have hHalf : dist c d / 2 ≤ dist p q := by
    linarith only [neg_abs_le (dist p q - dist c d), hDiff, hNear]
  have hPos : 0 < dist p q := (half_pos h).trans_le hHalf
  rw [inv_sub_inv hPos.ne' h.ne', abs_div, abs_of_pos (mul_pos hPos h), abs_sub_comm]
  calc
    _ ≤ (dist p c + dist q d) / ((dist c d / 2) * dist c d) :=
      div_le_div₀ (by positivity) hDiff (by positivity) (mul_le_mul_of_nonneg_right hHalf h.le)
    _ = _ := by field_simp

/-- The actual signed cross potential has the monopole value up to an
explicit quadratic decay bound, with no independence of positions assumed. -/
theorem abs_assignedFragmentCrossCoulomb_sub_monopole_le
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (x : Positions n) (c : ι → Spatial) (a b : ι)
    {R : ℝ} (hr : 0 < dist (c a) (c b)) (hFar : 4 * R ≤ dist (c a) (c b))
    (hSupp : ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - (clusterAssignmentAllocation σ).val j
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    |assignedFragmentCrossCoulomb m Y ν σ x a b - Q a * Q b / dist (c a) (c b)| ≤
      (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b := by
  intro Q A
  let I := assignedCoulombParticleIndices m ν σ a
  let J := assignedCoulombParticleIndices m ν σ b
  let p (i : Fin m.nuclei ⊕ Fin n) := moleculeCoulombPosition m Y i x
  let w := moleculeCoulombParticleCharge m n
  let d := dist (c a) (c b)
  have hConst : (∑ i ∈ I, ∑ j ∈ J, w i * w j * d⁻¹) = Q a * Q b / d := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, I, J, w,
      sum_assignedCoulombParticleCharge, div_eq_mul_inv, Q]
  have hAbs : ∀ i ∈ I, ∀ j ∈ J, |(dist (p i) (p j))⁻¹ - d⁻¹| ≤ 4 * R / d ^ (2 : ℕ) := by
    intro i hi j hj
    have hai := (mem_assignedCoulombParticleIndices m ν σ a i).mp hi
    have hbj := (mem_assignedCoulombParticleIndices m ν σ b j).mp hj
    have hiR : dist (p i) (c a) ≤ R := hai ▸ hSupp i
    have hjR : dist (p j) (c b) ≤ R := hbj ▸ hSupp j
    have h := abs_inv_dist_sub_inv_centre_dist_le_of_offsets (p i) (p j) (c a) (c b)
      hr (by linarith only [hiR, hjR, hFar])
    exact h.trans (div_le_div_of_nonneg_right (by linarith only [hiR, hjR]) (sq_nonneg d))
  rw [← hConst, assignedFragmentCrossCoulomb]
  change |(∑ i ∈ I, ∑ j ∈ J, w i * w j * (dist (p i) (p j))⁻¹) -
    (∑ i ∈ I, ∑ j ∈ J, w i * w j * d⁻¹)| ≤ _
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, |w i * w j * ((dist (p i) (p j))⁻¹ - d⁻¹)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, |w i| * |w j| * (4 * R / d ^ (2 : ℕ)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hAbs i hi j hj) (by positivity)
    _ = _ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, I, J, w, sum_abs_assignedCoulombParticleCharge, A]
      ring

/-- The complete set of interactions that changes when the designated
fragment is translated with its assigned electrons. -/
def assignedFragmentCoulombField [DecidableEq ι] (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (x : Positions n) (a : ι) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, assignedFragmentCrossCoulomb m Y ν σ x a b

/-- A distant spectator contributes at most its absolute charge product
times twice the inverse centre-distance lower bound. -/
theorem abs_assignedFragmentCrossCoulomb_le_of_far
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (x : Positions n) (c : ι → Spatial) (a b : ι)
    {R F : ℝ} (hF : 0 < F) (hRF : 4 * R ≤ F) (hFar : F ≤ dist (c a) (c b))
    (hSupp : ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R) :
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    |assignedFragmentCrossCoulomb m Y ν σ x a b| ≤ (2 / F) * A a * A b := by
  intro A
  let I := assignedCoulombParticleIndices m ν σ a
  let J := assignedCoulombParticleIndices m ν σ b
  let w := moleculeCoulombParticleCharge m n
  let p (i : Fin m.nuclei ⊕ Fin n) := moleculeCoulombPosition m Y i x
  have hInv (i j : Fin m.nuclei ⊕ Fin n) (hi : i ∈ I) (hj : j ∈ J) :
      (dist (p i) (p j))⁻¹ ≤ 2 / F := by
    have hai := (mem_assignedCoulombParticleIndices m ν σ a i).mp hi
    have hbj := (mem_assignedCoulombParticleIndices m ν σ b j).mp hj
    have hiR : dist (p i) (c a) ≤ R := hai ▸ hSupp i
    have hjR : dist (p j) (c b) ≤ R := hbj ▸ hSupp j
    have hTri := dist_triangle4 (c a) (p i) (p j) (c b)
    rw [dist_comm (c a) (p i)] at hTri
    have hHalf : F / 2 ≤ dist (p i) (p j) := by linarith only [hFar, hRF, hiR, hjR, hTri]
    calc
      _ ≤ (F / 2)⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le (half_pos hF) hHalf
      _ = 2 / F := by rw [← one_div, one_div_div]
  change |∑ i ∈ I, ∑ j ∈ J, w i * w j * (dist (p i) (p j))⁻¹| ≤ _
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, |w i * w j * (dist (p i) (p j))⁻¹| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, |w i| * |w j| * (2 / F) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
        rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr dist_nonneg)]
        exact mul_le_mul_of_nonneg_left (hInv i j hi hj) (by positivity)
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, I, J, w,
        sum_abs_assignedCoulombParticleCharge, A]; ring

/-- At a contact with one distinguished fragment, the field is bounded
below by the signed pair monopole less the near and spectator errors. -/
theorem assignedFragmentCoulombField_ge_monopole_sub_error [DecidableEq ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (x : Positions n) (c : ι → Spatial) {a b : ι} (hab : a ≠ b)
    {R F : ℝ} (hF : 0 < F) (hRF : 4 * R ≤ F) (hNear : 0 < dist (c a) (c b))
    (hSize : 4 * R ≤ dist (c a) (c b))
    (hFar : ∀ k, k ≠ a → k ≠ b → F ≤ dist (c a) (c k))
    (hSupp : ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - (clusterAssignmentAllocation σ).val j
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    Q a * Q b / dist (c a) (c b) -
      (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b -
      ∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k ≤
        assignedFragmentCoulombField m Y ν σ x a := by
  intro Q A
  have hNearErr : |assignedFragmentCrossCoulomb m Y ν σ x a b - Q a * Q b / dist (c a) (c b)| ≤
      (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b :=
    abs_assignedFragmentCrossCoulomb_sub_monopole_le m Y ν σ x c a b hNear hSize hSupp
  have habMem : b ∈ (Finset.univ : Finset ι).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hSplit := Finset.sum_erase_add (Finset.univ.erase a)
    (fun k => assignedFragmentCrossCoulomb m Y ν σ x a k) habMem
  have hSum :
      (∑ k ∈ (Finset.univ.erase a).erase b, -((2 / F) * A a * A k)) ≤
        ∑ k ∈ (Finset.univ.erase a).erase b, assignedFragmentCrossCoulomb m Y ν σ x a k := by
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hkb, hka, _⟩ := Finset.mem_erase.mp hk |>.imp id Finset.mem_erase.mp
    exact (abs_le.mp (abs_assignedFragmentCrossCoulomb_le_of_far m Y ν σ x c a k
      hF hRF (hFar k hka hkb) hSupp)).1
  rw [Finset.sum_neg_distrib] at hSum
  change _ ≤ ∑ k ∈ Finset.univ.erase a, assignedFragmentCrossCoulomb m Y ν σ x a k
  linarith only [(abs_le.mp hNearErr).1, hSum, hSplit]

/-- Monopole contact lower bound after averaging over any normalized,
possibly correlated electronic distribution supported in the assignment. -/
theorem assignedFragmentCoulombField_integral_ge_monopole_sub_error [DecidableEq ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (c : ι → Spatial) {a b : ι} (hab : a ≠ b)
    {μ : Measure (Positions n)} [IsProbabilityMeasure μ]
    {R F : ℝ} (hF : 0 < F) (hRF : 4 * R ≤ F) (hNear : 0 < dist (c a) (c b))
    (hSize : 4 * R ≤ dist (c a) (c b))
    (hFar : ∀ k, k ≠ a → k ≠ b → F ≤ dist (c a) (c k))
    (hSupp : ∀ᵐ x ∂μ, ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R)
    (hInt : Integrable (fun x => assignedFragmentCoulombField m Y ν σ x a) μ) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - (clusterAssignmentAllocation σ).val j
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    Q a * Q b / dist (c a) (c b) -
      (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b -
      ∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k ≤
        ∫ x, assignedFragmentCoulombField m Y ν σ x a ∂μ := by
  intro Q A
  let D := Q a * Q b / dist (c a) (c b) -
    (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b -
    ∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k
  have hPointwise : ∀ᵐ x ∂μ, D ≤ assignedFragmentCoulombField m Y ν σ x a :=
    hSupp.mono fun x hx =>
      assignedFragmentCoulombField_ge_monopole_sub_error m Y ν σ x c hab hF hRF hNear hSize hFar hx
  have h := integral_mono_ae (integrable_const D) hInt hPointwise
  simpa only [integral_const, measureReal_univ_eq_one, one_smul] using h

/-- Positive products of physical net charges are at least one, including
the case where both fragments carry negative charge. -/
theorem one_le_assignedFragment_chargeProduct_of_pos
    (m : Molecule) (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (a b : ι)
    (h : 0 < (((nuclearFragment m ν a).electrons : ℝ) - (clusterAssignmentAllocation σ).val a) *
      (((nuclearFragment m ν b).electrons : ℝ) - (clusterAssignmentAllocation σ).val b)) :
    1 ≤ (((nuclearFragment m ν a).electrons : ℝ) - (clusterAssignmentAllocation σ).val a) *
      (((nuclearFragment m ν b).electrons : ℝ) - (clusterAssignmentAllocation σ).val b) := by
  let qa : ℤ := ((nuclearFragment m ν a).electrons : ℤ) - (clusterAssignmentAllocation σ).val a
  let qb : ℤ := ((nuclearFragment m ν b).electrons : ℤ) - (clusterAssignmentAllocation σ).val b
  have hInt : 0 < qa * qb := by
    dsimp only [qa, qb]
    exact_mod_cast h
  have hOne : (1 : ℤ) ≤ qa * qb := by omega
  dsimp only [qa, qb] at hOne
  exact_mod_cast hOne

/-- The contact bound for the actual spatial-and-spin mass of a closed
fermionic state, valid even for a correlated state inside its assignment. -/
theorem assignedFragmentCoulombField_closedExpectation_ge_monopole_sub_error
    [DecidableEq ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (c : ι → Spatial) {a b : ι} (hab : a ≠ b) (u : sobolevGraphClosure n)
    {R F : ℝ} (hF : 0 < F) (hRF : 4 * R ≤ F) (hNear : 0 < dist (c a) (c b))
    (hSize : 4 * R ≤ dist (c a) (c b))
    (hFar : ∀ k, k ≠ a → k ≠ b → F ≤ dist (c a) (c k))
    (hSupp : ∀ p : Spins n, ∀ᵐ x : Positions n ∂volume, u.val (p, none) x ≠ 0 →
      ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - (clusterAssignmentAllocation σ).val j
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    (Q a * Q b / dist (c a) (c b) -
      (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b -
      ∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k) * closedMass u ≤
        ∑ p : Spins n, ∫ x, assignedFragmentCoulombField m Y ν σ x a * ‖u.val (p, none) x‖ ^ 2 := by
  intro Q A
  let D := Q a * Q b / dist (c a) (c b) -
    (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b -
    ∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k
  let W (p : Spins n) (x : Positions n) := ‖u.val (p, none) x‖ ^ 2
  have hInt (p : Spins n) :
      Integrable (fun x => assignedFragmentCoulombField m Y ν σ x a * W p x) := by
    simp only [assignedFragmentCoulombField, assignedFragmentCrossCoulomb, Finset.sum_mul, mul_assoc]
    refine integrable_finset_sum _ fun _ _ => integrable_finset_sum _ fun i _ =>
      integrable_finset_sum _ fun j _ => ?_
    simpa only [invDistance, W, mul_assoc] using
      (closedCoulomb_pair_integrable m Y u p i j).const_mul
        (moleculeCoulombParticleCharge m n i * moleculeCoulombParticleCharge m n j)
  rw [closedMass_eq_integral]
  change D * (∑ p : Spins n, ∫ x, W p x) ≤ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((spinorL2_integrable_norm_sq (u.val (p, none))).const_mul D)
    (hInt p) ?_
  filter_upwards [hSupp p] with x hx
  by_cases hu : u.val (p, none) x = 0
  · simp [W, hu]
  exact mul_le_mul_of_nonneg_right
    (assignedFragmentCoulombField_ge_monopole_sub_error m Y ν σ x c hab hF hRF hNear hSize hFar (hx hu))
    (sq_nonneg _)

/-- A small frozen field at a contact rules out a same-sign charged pair
as soon as the monopole error and spectator error are below the unit-charge
repulsion. The state may be correlated within the fixed assignment. -/
theorem assignedFragment_contact_chargeProduct_nonpos_of_smallExpectation [DecidableEq ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (c : ι → Spatial) {a b : ι} (hab : a ≠ b)
    (u : sobolevGraphClosure n) (hu : closedMass u = 1)
    {R F θ : ℝ} (hF : 0 < F) (hRF : 4 * R ≤ F) (hNear : 0 < dist (c a) (c b))
    (hSize : 4 * R ≤ dist (c a) (c b))
    (hFar : ∀ k, k ≠ a → k ≠ b → F ≤ dist (c a) (c k))
    (hSupp : ∀ p : Spins n, ∀ᵐ x : Positions n ∂volume, u.val (p, none) x ≠ 0 →
      ∀ i, dist (moleculeCoulombPosition m Y i x) (c (i.elim ν σ)) ≤ R)
    (hEnergy : (∑ p : Spins n, ∫ x, assignedFragmentCoulombField m Y ν σ x a *
      ‖u.val (p, none) x‖ ^ 2) ≤ θ) :
    let Q (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - (clusterAssignmentAllocation σ).val j
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + (clusterAssignmentAllocation σ).val j
    θ + (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b +
      (∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k) <
        1 / dist (c a) (c b) →
    Q a * Q b ≤ 0 := by
  intro Q A hBudget
  by_contra! hPos
  have hOne : 1 ≤ Q a * Q b := one_le_assignedFragment_chargeProduct_of_pos m ν σ a b hPos
  have hRepel := div_le_div_of_nonneg_right hOne hNear.le
  have hField := assignedFragmentCoulombField_closedExpectation_ge_monopole_sub_error
    m Y ν σ c hab u hF hRF hNear hSize hFar hSupp
  change (Q a * Q b / dist (c a) (c b) -
    (4 * R / dist (c a) (c b) ^ (2 : ℕ)) * A a * A b -
    ∑ k ∈ (Finset.univ.erase a).erase b, (2 / F) * A a * A k) * closedMass u ≤ _ at hField
  rw [hu, mul_one] at hField
  linarith only [hBudget, hRepel, hField.trans hEnergy]

end Isomerization
