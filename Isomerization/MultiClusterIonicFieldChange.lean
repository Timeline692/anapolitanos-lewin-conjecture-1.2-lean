import Isomerization.MultiClusterRigidSectorEnergy
import Isomerization.MultiClusterIonicContact

open Filter MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem sum_sym_pairs_eq_two_cross
    {P : Type*} [Fintype P] [DecidableEq P] (I : Finset P) (f : P → P → ℝ)
    (hsym : ∀ i j, f j i = f i j)
    (hin : ∀ i ∈ I, ∀ j ∈ I, f i j = 0)
    (hout : ∀ i ∈ Iᶜ, ∀ j ∈ Iᶜ, f i j = 0) :
    (∑ i, ∑ j, f i j) = 2 * (∑ i ∈ I, ∑ j ∈ Iᶜ, f i j) := by
  have hI (i : P) (hi : i ∈ I) : (∑ j, f i j) = ∑ j ∈ Iᶜ, f i j := by
    rw [← Finset.sum_add_sum_compl I (f i), Finset.sum_eq_zero (hin i hi), zero_add]
  have hJ (i : P) (hi : i ∈ Iᶜ) : (∑ j, f i j) = ∑ j ∈ I, f i j := by
    rw [← Finset.sum_add_sum_compl I (f i), Finset.sum_eq_zero (hout i hi), add_zero]
  calc
    _ = (∑ i ∈ I, ∑ j ∈ Iᶜ, f i j) + ∑ i ∈ Iᶜ, ∑ j ∈ I, f i j := by
      rw [← Finset.sum_add_sum_compl I (fun i => ∑ j, f i j)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl hI) (Finset.sum_congr rfl hJ)
    _ = _ := by
      rw [Finset.sum_comm (s := Iᶜ), two_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsym i j

private theorem fullCoulomb_eq_symmetricParticleSum (m : Molecule) (Y : Configuration m)
    (x : Positions n) :
    2 * (nuclearRepulsion m Y + fragmentElectronicPotential m Y x) =
      ∑ i : Fin m.nuclei ⊕ Fin n, ∑ j : Fin m.nuclei ⊕ Fin n,
        moleculeCoulombParticleCharge m n i * moleculeCoulombParticleCharge m n j *
          invDistance (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x) := by
  let N := fun (i j : Fin m.nuclei) => (m.charge i : ℝ) * m.charge j * invDistance (Y.val i) (Y.val j)
  let E := fun (i j : Fin n) => invDistance (x i) (x j)
  let X := fun (i : Fin n) (j : Fin m.nuclei) => (m.charge j : ℝ) * invDistance (x i) (Y.val j)
  have hN := two_mul_repulsionSum_eq_symmetric_sum (fun j => (m.charge j : ℝ)) Y.val
  have hE := two_mul_repulsionSum_eq_symmetric_sum (fun _ : Fin n => (1 : ℝ)) x
  simp only [one_mul] at hE
  have hX : (∑ j : Fin m.nuclei, ∑ i : Fin n,
      (m.charge j : ℝ) * (-1 : ℝ) * invDistance (Y.val j) (x i)) = -(∑ i, ∑ j, X i j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [X, invDistance, dist_comm (Y.val j) (x i), mul_neg_one, neg_mul]
  have hY : fragmentElectronicPotential m Y x =
      repulsionSum (fun _ => 1) x - ∑ i, ∑ j, X i j := rfl
  rw [hY]
  simp only [Fintype.sum_sum_type, moleculeCoulombParticleCharge, moleculeCoulombPosition,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  rw [hX]
  simp only [neg_mul, neg_neg, one_mul, Finset.sum_neg_distrib]
  change 2 * (repulsionSum (fun j => (m.charge j : ℝ)) Y.val +
    (repulsionSum (fun _ => 1) x - ∑ i, ∑ j, X i j)) =
    ((∑ i, ∑ j, N i j) + -(∑ i, ∑ j, X i j)) + (-(∑ i, ∑ j, X i j) + ∑ i, ∑ j, E i j)
  linarith only [hN, hE]

private theorem assignedFragmentCoulombField_eq_compl [DecidableEq ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (x : Positions n) (a : ι) :
    assignedFragmentCoulombField m Y ν σ x a =
      ∑ i ∈ assignedCoulombParticleIndices m ν σ a,
        ∑ j ∈ (assignedCoulombParticleIndices m ν σ a)ᶜ,
          moleculeCoulombParticleCharge m n i * moleculeCoulombParticleCharge m n j *
          invDistance (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x) := by
  let l (j : Fin m.nuclei ⊕ Fin n) := j.elim ν σ
  unfold assignedFragmentCoulombField assignedFragmentCrossCoulomb
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f (j : Fin m.nuclei ⊕ Fin n) :=
    moleculeCoulombParticleCharge m n i * moleculeCoulombParticleCharge m n j *
      invDistance (moleculeCoulombPosition m Y i x) (moleculeCoulombPosition m Y j x)
  change (∑ b ∈ Finset.univ.erase a, ∑ j ∈ assignedCoulombParticleIndices m ν σ b, f j) = _
  have hSum := Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ.erase a) l f
  calc
    _ = ∑ b ∈ Finset.univ.erase a, ∑ j ∈ Finset.univ with l j = b, f j :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr (by ext j; simp [l]) fun _ _ => rfl
    _ = _ := by
      rw [hSum]
      exact Finset.sum_congr (by ext j; simp [l]) fun _ _ => rfl

/-- Translating exactly one labelled fragment and its assigned electrons
changes the total Coulomb potential by precisely that fragment's field
change. Each physical interacting pair is counted once. -/
theorem assignedFragmentCoulombField_eq_totalPotential_change [DecidableEq ι]
    (m : Molecule) (Y W : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    (a : ι) (z : Spatial) (x : Positions n)
    (hN : ∀ j, W.val j = Y.val j + if ν j = a then z else 0) :
    let x' := x + fun i => if σ i = a then z else 0
    (nuclearRepulsion m W + fragmentElectronicPotential m W x') -
      (nuclearRepulsion m Y + fragmentElectronicPotential m Y x) =
        assignedFragmentCoulombField m W ν σ x' a - assignedFragmentCoulombField m Y ν σ x a := by
  intro x'
  let I := assignedCoulombParticleIndices m ν σ a
  let w := moleculeCoulombParticleCharge m n
  let p₀ (i : Fin m.nuclei ⊕ Fin n) := moleculeCoulombPosition m Y i x
  let p₁ (i : Fin m.nuclei ⊕ Fin n) := moleculeCoulombPosition m W i x'
  have hP (i : Fin m.nuclei ⊕ Fin n) : p₁ i = p₀ i + if i ∈ I then z else 0 := by
    cases i with
    | inl i => simpa only [p₁, p₀, I, moleculeCoulombPosition, Sum.elim_inl,
        mem_assignedCoulombParticleIndices] using hN i
    | inr i => simp only [p₁, p₀, I, moleculeCoulombPosition, Sum.elim_inr,
        mem_assignedCoulombParticleIndices, x', Pi.add_apply]
  let F (i j : Fin m.nuclei ⊕ Fin n) :=
    w i * w j * (invDistance (p₁ i) (p₁ j) - invDistance (p₀ i) (p₀ j))
  have hSym (i j : Fin m.nuclei ⊕ Fin n) : F j i = F i j := by
    simp only [F, mul_comm (w j) (w i), invDistance, dist_comm (p₁ j) (p₁ i), dist_comm (p₀ j) (p₀ i)]
  have hIn : ∀ i ∈ I, ∀ j ∈ I, F i j = 0 := by
    intro i hi j hj
    simp only [F, hP i, hP j, if_pos hi, if_pos hj, invDistance_translate, sub_self, mul_zero]
  have hOut : ∀ i ∈ Iᶜ, ∀ j ∈ Iᶜ, F i j = 0 := by
    intro i hi j hj
    simp only [F, hP i, hP j, if_neg (Finset.mem_compl.mp hi), if_neg (Finset.mem_compl.mp hj),
      add_zero, sub_self, mul_zero]
  have hTotal := congrArg₂ (· - ·)
    (fullCoulomb_eq_symmetricParticleSum m W x') (fullCoulomb_eq_symmetricParticleSum m Y x)
  simp only [← Finset.sum_sub_distrib, ← mul_sub] at hTotal
  change 2 * _ = ∑ i, ∑ j, F i j at hTotal
  rw [sum_sym_pairs_eq_two_cross I F hSym hIn hOut] at hTotal
  rw [assignedFragmentCoulombField_eq_compl, assignedFragmentCoulombField_eq_compl]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hTotal

set_option maxHeartbeats 2300000 in
/-- For a single moved label, the physical closed energy difference is the
change in precisely that label's Coulomb field, averaged in the original
correlated representative. -/
theorem rigidOccupationClosedTransport_energy_sub_eq_oneFieldExpectation [DecidableEq ι]
    {R : ℝ} (hR : 0 < R) (c : ι → Spatial) (a : ι) (z : Spatial)
    (hc : Pairwise fun i j => 4 * R ≤ dist (c i) (c j))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (m : Molecule) (ν : Fin m.nuclei → ι) (Y W : Configuration m)
    (hN : ∀ j, W.val j = Y.val j + if ν j = a then z else 0)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    let c' := fun b => c b + if b = a then z else 0
    ∀ hc' : Pairwise (fun i j => 4 * R ≤ dist (c' i) (c' j)),
      closedFragmentEnergyForm m W n (rigidOccupationClosedTransport hR hc hc' q σ hσ u).val -
          closedFragmentEnergyForm m Y n u.val =
        (occupationAssignmentCellCount q : ℝ) * ∑ s : Spins n, ∫ x,
          (assignedFragmentCoulombField m W ν σ (x + fun i => if σ i = a then z else 0) a -
            assignedFragmentCoulombField m Y ν σ x a) *
          ‖occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val) s x‖ ^ 2 := by
  intro c' hc'
  have hc'd (b : ι) : c' b - c b = if b = a then z else 0 := add_sub_cancel_left _ _
  have hD : assignmentCentreDisplacement σ c c' = fun i => if σ i = a then z else 0 :=
    funext fun i => hc'd (σ i)
  have hW (j : Fin m.nuclei) : dist (W.val j) (c' (ν j)) ≤ R := by
    rw [hN j]
    exact (dist_add_right _ _ _).trans_le (hY j)
  have hShape (b : ι) : nuclearFragmentConfiguration m W ν b =
      translate (nuclearFragment m ν b) (c' b - c b) (nuclearFragmentConfiguration m Y ν b) := by
    apply Subtype.ext
    funext j
    change W.val (nuclearFragmentEmbedding m ν b j) =
      Y.val (nuclearFragmentEmbedding m ν b j) + (c' b - c b)
    rw [hN, nuclearFragmentEmbedding_label m ν b j, hc'd]
  rw [rigidOccupationClosedTransport_energy_sub_eq_crossExpectation hR hc hc' q σ hσ
    m ν Y W hShape hY hW u]
  apply congrArg ((occupationAssignmentCellCount q : ℝ) * ·)
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [occupationAssignmentPhysicalComponent_ae R c σ (formEmbedding n u.val) s] with x hx
  by_cases hCell : x ∈ clusterAssignmentCell R c σ
  · have hCross := rigidOccupation_fragmentPotential_sub_eq_cross hR hc hc' q σ hσ m ν Y W hShape hCell
    rw [hD] at hCross
    rw [hD, ← hCross, assignedFragmentCoulombField_eq_totalPotential_change m Y W ν σ a z x hN]
  · have hZero : occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val) s x = 0 := by
      rw [hx, Set.indicator_of_notMem hCell]
    simp [hZero]

end Isomerization
