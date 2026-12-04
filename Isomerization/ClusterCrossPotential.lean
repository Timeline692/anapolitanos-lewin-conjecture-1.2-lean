import Isomerization.ClusterOccupationGeometry
import Isomerization.ClusterProductEnergy
import Isomerization.MultiClusterPotential
import Isomerization.NuclearReindex

open Function MeasureTheory Metric Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} {n : ℕ}

private def crossLabelSum {α β : Type*} [Fintype α] [Fintype β]
    (l : α → ι) (r : β → ι) (f : α → β → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j, if l i ≠ r j then f i j else 0

private theorem crossLabelSum_measurable {X α β : Type*} [MeasurableSpace X] [Fintype α] [Fintype β]
    (l : α → ι) (r : β → ι) {f : X → α → β → ℝ}
    (hf : ∀ i j, Measurable (fun x => f x i j)) :
    Measurable (fun x => crossLabelSum l r (f x)) := by
  classical
  unfold crossLabelSum
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  by_cases h : l i ≠ r j
  · simpa only [if_pos h] using hf i j
  · simp only [if_neg h, measurable_const]

private theorem crossLabelSum_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (l : α → ι) (r : β → ι) (f : α → β → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    0 ≤ crossLabelSum l r f := by
  classical
  unfold crossLabelSum
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    split <;> first | exact hf i j | exact le_rfl

private theorem crossLabelSum_le {α β : Type*} [Fintype α] [Fintype β]
    (l : α → ι) (r : β → ι) (f g : α → β → ℝ) (hg : ∀ i j, 0 ≤ g i j)
    (hfg : ∀ i j, l i ≠ r j → f i j ≤ g i j) :
    crossLabelSum l r f ≤ ∑ i, ∑ j, g i j := by
  classical
  unfold crossLabelSum
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    split <;> first | exact hfg i j (by assumption) | exact hg i j

private theorem crossLabelSum_reindex {α β α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (l : α → ι) (r : β → ι) (f : α → β → ℝ) (p : α' ≃ α) (q : β' ≃ β) :
    crossLabelSum (l ∘ p) (r ∘ q) (fun i j => f (p i) (q j)) = crossLabelSum l r f := by
  classical
  let g (i : α) (j : β) := if l i ≠ r j then f i j else 0
  change (∑ i, ∑ j, g (p i) (q j)) = ∑ i, ∑ j, g i j
  calc
    _ = ∑ i, ∑ j, g i (q j) := Equiv.sum_comp p (fun i => ∑ j, g i (q j))
    _ = _ := Finset.sum_congr rfl fun i _ => Equiv.sum_comp q (g i)

/-- All Coulomb pairs joining different assigned clusters. The two
repulsion sums count each orientation and therefore carry a factor of one half. -/
def assignedClusterCrossPotential (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (x : Positions n) : ℝ :=
  crossLabelSum σ σ (fun i j => invDistance (x i) (x j)) / 2 +
    crossLabelSum ν ν (fun i j => (m.charge i : ℝ) * m.charge j * invDistance (Y.val i) (Y.val j)) / 2 -
    crossLabelSum σ ν (fun i j => (m.charge j : ℝ) * invDistance (x i) (Y.val j))

theorem assignedClusterCrossPotential_measurable (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) : Measurable (assignedClusterCrossPotential m Y ν σ) := by
  have hEE : Measurable (fun x : Positions n => crossLabelSum σ σ (fun i j => invDistance (x i) (x j))) :=
    crossLabelSum_measurable σ σ fun i j => ((measurable_pi_apply i).dist (measurable_pi_apply j)).inv
  have hEN : Measurable (fun x : Positions n => crossLabelSum σ ν
      (fun i j => (m.charge j : ℝ) * invDistance (x i) (Y.val j))) :=
    crossLabelSum_measurable σ ν fun i _ =>
      measurable_const.mul (((measurable_pi_apply i).dist measurable_const).inv)
  exact ((hEE.div_const 2).add measurable_const).sub hEN

theorem assignedClusterCrossPotential_perm (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (p : Equiv.Perm (Fin n)) (x : Positions n) :
    assignedClusterCrossPotential m Y ν (σ ∘ p) (x ∘ p) = assignedClusterCrossPotential m Y ν σ x := by
  unfold assignedClusterCrossPotential
  simp only [Function.comp_apply]
  rw [crossLabelSum_reindex σ σ (fun i j => invDistance (x i) (x j)) p p]
  have h := crossLabelSum_reindex σ ν (fun i j => (m.charge j : ℝ) * invDistance (x i) (Y.val j))
    p (Equiv.refl (Fin m.nuclei))
  exact congrArg (fun t => _ - t) h

theorem assignedClusterCrossPotential_abs_le_of_gap (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (x : Positions n) {d : ℝ} (hd : 0 < d)
    (hee : ∀ i j, σ i ≠ σ j → d ≤ dist (x i) (x j))
    (hen : ∀ i j, σ i ≠ ν j → d ≤ dist (x i) (Y.val j))
    (hnn : ∀ i j, ν i ≠ ν j → d ≤ dist (Y.val i) (Y.val j)) :
    |assignedClusterCrossPotential m Y ν σ x| ≤ ((n : ℝ) + (m.electrons : ℝ)) ^ 2 / (2 * d) := by
  let Q (i : Fin m.nuclei) := (m.charge i : ℝ)
  have hQ (i : Fin m.nuclei) : 0 ≤ Q i := Nat.cast_nonneg _
  have hcharge : (∑ j, Q j) = (m.electrons : ℝ) := by
    simp only [Q, Molecule.electrons, Nat.cast_sum]
  let EE (i j : Fin n) := invDistance (x i) (x j)
  let EN (i : Fin n) (j : Fin m.nuclei) := Q j * invDistance (x i) (Y.val j)
  let NN (i j : Fin m.nuclei) := Q i * Q j * invDistance (Y.val i) (Y.val j)
  have hEE₀ : 0 ≤ crossLabelSum σ σ EE := crossLabelSum_nonneg _ _ _ fun _ _ => inv_nonneg.mpr dist_nonneg
  have hEN₀ : 0 ≤ crossLabelSum σ ν EN :=
    crossLabelSum_nonneg _ _ _ fun _ j => mul_nonneg (hQ j) (inv_nonneg.mpr dist_nonneg)
  have hNN₀ : 0 ≤ crossLabelSum ν ν NN := crossLabelSum_nonneg _ _ _ fun i j =>
    mul_nonneg (mul_nonneg (hQ i) (hQ j)) (inv_nonneg.mpr dist_nonneg)
  have hEE : crossLabelSum σ σ EE ≤ (n : ℝ) ^ 2 * d⁻¹ := calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, d⁻¹ :=
      crossLabelSum_le _ _ _ _ (fun _ _ => inv_nonneg.mpr hd.le) fun i j h => inv_anti₀ hd (hee i j h)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hEN : crossLabelSum σ ν EN ≤ (n : ℝ) * (m.electrons : ℝ) * d⁻¹ := calc
    _ ≤ ∑ _ : Fin n, ∑ j, Q j * d⁻¹ :=
      crossLabelSum_le _ _ _ _ (fun _ j => mul_nonneg (hQ j) (inv_nonneg.mpr hd.le))
        fun i j h => mul_le_mul_of_nonneg_left (inv_anti₀ hd (hen i j h)) (hQ j)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hcharge]
      ring
  have hNN : crossLabelSum ν ν NN ≤ (m.electrons : ℝ) ^ 2 * d⁻¹ := calc
    _ ≤ ∑ i, ∑ j, Q i * Q j * d⁻¹ :=
      crossLabelSum_le _ _ _ _ (fun i j => mul_nonneg (mul_nonneg (hQ i) (hQ j)) (inv_nonneg.mpr hd.le))
        fun i j h => mul_le_mul_of_nonneg_left (inv_anti₀ hd (hnn i j h)) (mul_nonneg (hQ i) (hQ j))
    _ = ∑ i, Q i * (∑ j, Q j) * d⁻¹ := by simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, hcharge, pow_two]
  have hsum : (n : ℝ) ^ 2 * d⁻¹ / 2 + (m.electrons : ℝ) ^ 2 * d⁻¹ / 2 +
      (n : ℝ) * (m.electrons : ℝ) * d⁻¹ = ((n : ℝ) + (m.electrons : ℝ)) ^ 2 / (2 * d) := by
    field_simp [hd.ne']
    ring
  change |crossLabelSum σ σ EE / 2 + crossLabelSum ν ν NN / 2 - crossLabelSum σ ν EN| ≤ _
  rw [← hsum, abs_le]
  constructor <;> linarith only [hEE₀, hEN₀, hNN₀, hEE, hEN, hNN,
    mul_nonneg (sq_nonneg (n : ℝ)) (inv_nonneg.mpr hd.le),
    mul_nonneg (sq_nonneg (m.electrons : ℝ)) (inv_nonneg.mpr hd.le),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (Nat.cast_nonneg m.electrons)) (inv_nonneg.mpr hd.le)]

variable [Fintype ι]

/-- The cross potential on one occupation sector, extended by zero. On
separated cluster balls at most one summand contributes at each point. -/
def clusterSectorCrossPotential (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) (x : Positions n) : ℝ := by
  classical
  letI := Fintype.ofFinite {σ : Fin n → ι // clusterAssignmentAllocation σ = q}
  exact ∑ σ : {σ : Fin n → ι // clusterAssignmentAllocation σ = q},
    (clusterAssignmentCell R c σ.val).indicator (assignedClusterCrossPotential m Y ν σ.val) x

theorem clusterSectorCrossPotential_measurable (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) :
    Measurable (clusterSectorCrossPotential m Y ν R c q) := by
  unfold clusterSectorCrossPotential
  exact Finset.measurable_sum _ fun σ _ => (assignedClusterCrossPotential_measurable m Y ν σ.val).indicator
    (clusterAssignmentCell_isOpen R c σ.val).measurableSet

theorem clusterSectorCrossPotential_eq_zero_of_not_mem (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    {x : Positions n} (hx : x ∉ clusterOccupationSector R c q) :
    clusterSectorCrossPotential m Y ν R c q x = 0 := by
  unfold clusterSectorCrossPotential
  exact Finset.sum_eq_zero fun σ _ => indicator_of_notMem
    (fun h => hx ((mem_clusterOccupationSector R c q x).mpr ⟨σ.val, σ.property, h⟩)) _

theorem clusterSectorCrossPotential_eq_assigned (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R))
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) {x : Positions n}
    (hx : x ∈ clusterAssignmentCell R c σ) :
    clusterSectorCrossPotential m Y ν R c q x = assignedClusterCrossPotential m Y ν σ x := by
  classical
  unfold clusterSectorCrossPotential
  rw [Finset.sum_eq_single ⟨σ, hσ⟩]
  · exact indicator_of_mem hx _
  · intro τ _ hne
    apply indicator_of_notMem
    intro ht
    exact Set.disjoint_left.mp
      (pairwise_disjoint_clusterAssignmentClosedCell R c hsep (fun h => hne (Subtype.ext h)))
      (clusterAssignmentCell_subset_closedCell R c τ.val ht) (clusterAssignmentCell_subset_closedCell R c σ hx)
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]

theorem clusterSectorCrossPotential_perm (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R))
    (p : Equiv.Perm (Fin n)) (x : Positions n) :
    clusterSectorCrossPotential m Y ν R c q (x ∘ p) = clusterSectorCrossPotential m Y ν R c q x := by
  by_cases hx : x ∈ clusterOccupationSector R c q
  · obtain ⟨σ, hσ, hcell⟩ := (mem_clusterOccupationSector R c q x).mp hx
    rw [clusterSectorCrossPotential_eq_assigned m Y ν R c q hsep (σ ∘ p)
      ((clusterAssignmentAllocation_perm σ p).trans hσ)
      ((clusterAssignmentCell_perm_iff R c σ p x).mpr hcell),
      clusterSectorCrossPotential_eq_assigned m Y ν R c q hsep σ hσ hcell,
      assignedClusterCrossPotential_perm]
  · have hp : x ∘ p ∉ clusterOccupationSector R c q :=
      fun h => hx ((clusterOccupationSector_perm_iff R c q p x).mp h)
    rw [clusterSectorCrossPotential_eq_zero_of_not_mem m Y ν R c q hp,
      clusterSectorCrossPotential_eq_zero_of_not_mem m Y ν R c q hx]

private theorem distance_ge_of_separated_centres (a b x y : Spatial) {R d : ℝ}
    (h : 2 * R + d ≤ dist a b) (hx : dist x a ≤ R) (hy : dist y b ≤ R) : d ≤ dist x y := by
  have h₁ := dist_triangle a x b
  rw [dist_comm a x] at h₁
  linarith only [h, h₁, hx, hy, dist_triangle x y b]

theorem clusterSectorCrossPotential_abs_le (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {R d : ℝ} (hd : 0 < d) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (x : Positions n) :
    |clusterSectorCrossPotential m Y ν R c q x| ≤ ((n : ℝ) + (m.electrons : ℝ)) ^ 2 / (2 * d) := by
  by_cases hx : x ∈ clusterOccupationSector R c q
  · obtain ⟨σ, hσ, hcell⟩ := (mem_clusterOccupationSector R c q x).mp hx
    have hdis := pairwise_disjoint_clusterClosedBalls R c fun a b h => by linarith only [hsep h, hd]
    rw [clusterSectorCrossPotential_eq_assigned m Y ν R c q hdis σ hσ hcell]
    exact assignedClusterCrossPotential_abs_le_of_gap m Y ν σ x hd
      (fun i j h => distance_ge_of_separated_centres _ _ _ _ (hsep h) (hcell i).le (hcell j).le)
      (fun i j h => distance_ge_of_separated_centres _ _ _ _ (hsep h) (hcell i).le (hY j))
      (fun i j h => distance_ge_of_separated_centres _ _ _ _ (hsep h) (hY i) (hY j))
  · rw [clusterSectorCrossPotential_eq_zero_of_not_mem m Y ν R c q hx, abs_zero]
    positivity

theorem clusterSectorCrossPotential_abs_le_four_radius (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {R : ℝ} (hR : 0 < R) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (x : Positions n) :
    |clusterSectorCrossPotential m Y ν R c q x| ≤ ((n : ℝ) + (m.electrons : ℝ)) ^ 2 / (4 * R) := by
  have h := clusterSectorCrossPotential_abs_le m Y ν (d := 2 * R) (by positivity) c q
    (fun a b hab => by linarith only [hsep hab]) hY x
  simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h

private def sameLabelSum {α β : Type*} [Fintype α] [Fintype β]
    (l : α → ι) (r : β → ι) (f : α → β → ℝ) : ℝ := by
  classical
  exact ∑ i, ∑ j, if l i = r j then f i j else 0

omit [Fintype ι] in
private theorem sameLabelSum_add_crossLabelSum {α β : Type*} [Fintype α] [Fintype β]
    (l : α → ι) (r : β → ι) (f : α → β → ℝ) :
    sameLabelSum l r f + crossLabelSum l r f = ∑ i, ∑ j, f i j := by
  classical
  unfold sameLabelSum crossLabelSum
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases h : l i = r j <;> simp [h]

private theorem sum_labelled_fibres_eq {α β : Type*} [Fintype α] [Fintype β]
    (l : α → ι) (r : β → ι) (S : ι → Finset α) (T : ι → Finset β)
    (hS : ∀ a i, i ∈ S a ↔ l i = a) (hT : ∀ a j, j ∈ T a ↔ r j = a)
    (f : α → β → ℝ) :
    (∑ a, ∑ i ∈ S a, ∑ j ∈ T a, f i j) = sameLabelSum l r f := by
  classical
  have hs (a : ι) : S a = Finset.univ.filter fun i => l i = a := by ext i; simp [hS]
  have ht (a : ι) : T a = Finset.univ.filter fun j => r j = a := by ext j; simp [hT]
  calc
    _ = ∑ a, ∑ i, ∑ j, if l i = a ∧ r j = a then f i j else 0 := by
      simp only [hs, ht, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : l i = a <;> simp [hi]
    _ = ∑ i, ∑ j, ∑ a, if l i = a ∧ r j = a then f i j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      unfold sameLabelSum
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (r j)]
      · simp
      · intro a _ ha
        simp [Ne.symm ha]
      · simp

private theorem two_mul_ordered_sum_eq {α : Type*} [LinearOrder α] (S : Finset α)
    (f : α → α → ℝ) (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = 0) :
    2 * (∑ i ∈ S, ∑ j ∈ S, if i < j then f i j else 0) = ∑ i ∈ S, ∑ j ∈ S, f i j := by
  let g (i j : α) := if i < j then f i j else 0
  have hpair (i j : α) : g i j + g j i = f i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [g, if_pos hij, if_neg (not_lt_of_ge hij.le), add_zero]
    · simp [g, hdiag]
    · simp only [g, if_pos hji, if_neg (not_lt_of_ge hji.le), zero_add, hsym]
  have hswap : (∑ i ∈ S, ∑ j ∈ S, g j i) = ∑ i ∈ S, ∑ j ∈ S, g i j := Finset.sum_comm
  calc
    _ = (∑ i ∈ S, ∑ j ∈ S, g i j) + ∑ i ∈ S, ∑ j ∈ S, g j i := by rw [hswap, two_mul]
    _ = ∑ i ∈ S, ∑ j ∈ S, (g i j + g j i) := by simp only [Finset.sum_add_distrib]
    _ = _ := by simp only [hpair]

/-- All intracluster terms together with the assigned cross potential give
the exact total Coulomb potential. -/
theorem fragmentPotential_eq_sum_assigned_add_cross (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (σ : Fin n → ι) (x : Positions n) :
    nuclearRepulsion m Y + fragmentElectronicPotential m Y x =
      (∑ a, (nuclearRepulsion (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) +
        restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
          (electronicRegionIndices (some ∘ σ) a) x)) + assignedClusterCrossPotential m Y ν σ x := by
  classical
  let S (a : ι) := electronicRegionIndices (some ∘ σ) a
  let T (a : ι) := nuclearFragmentIndices m ν a
  let EE (i j : Fin n) := invDistance (x i) (x j)
  let EN (i : Fin n) (j : Fin m.nuclei) := (m.charge j : ℝ) * invDistance (x i) (Y.val j)
  let NN (i j : Fin m.nuclei) := (m.charge i : ℝ) * m.charge j * invDistance (Y.val i) (Y.val j)
  have hS (a : ι) (i : Fin n) : i ∈ S a ↔ σ i = a := by simp [S]
  have hT (a : ι) (j : Fin m.nuclei) : j ∈ T a ↔ ν j = a := mem_nuclearFragmentIndices m ν a j
  have hNN (a : ι) :
      nuclearRepulsion (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) =
        (∑ i ∈ T a, ∑ j ∈ T a, NN i j) / 2 := by
    apply (eq_div_iff (show (2 : ℝ) ≠ 0 by norm_num)).mpr
    rw [mul_comm, nuclearRepulsion, two_mul_repulsionSum_eq_symmetric_sum]
    simp only [nuclearFragment_charge, nuclearFragmentConfiguration_apply]
    change (∑ i : Fin (nuclearFragment m ν a).nuclei, ∑ j : Fin (nuclearFragment m ν a).nuclei,
      NN (nuclearFragmentEmbedding m ν a i) (nuclearFragmentEmbedding m ν a j)) = _
    simp_rw [sum_nuclearFragment_embedding m ν a]
    exact sum_nuclearFragment_embedding m ν a (fun i => ∑ j ∈ T a, NN i j)
  have hEEsym (i j : Fin n) : EE j i = EE i j := by simp only [EE, invDistance, dist_comm (x j) (x i)]
  have hEEdiag (i : Fin n) : EE i i = 0 := by simp [EE, invDistance]
  have hE (a : ι) :
      restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) (S a) x =
        (∑ i ∈ S a, ∑ j ∈ S a, EE i j) / 2 - ∑ i ∈ S a, ∑ j ∈ T a, EN i j := by
    have hp := two_mul_ordered_sum_eq (S a) EE hEEsym hEEdiag
    have ha : (∑ i ∈ S a, ∑ j : Fin (nuclearFragment m ν a).nuclei, EN i (nuclearFragmentEmbedding m ν a j)) =
        ∑ i ∈ S a, ∑ j ∈ T a, EN i j :=
      Finset.sum_congr rfl fun i _ => sum_nuclearFragment_embedding m ν a (EN i)
    unfold restrictedElectronicPotential
    simp only [nuclearFragment_charge, nuclearFragmentConfiguration_apply]
    change (∑ i ∈ S a, ∑ j ∈ S a, if i < j then EE i j else 0) -
      (∑ i ∈ S a, ∑ j : Fin (nuclearFragment m ν a).nuclei, EN i (nuclearFragmentEmbedding m ν a j)) = _
    rw [ha]
    linarith only [hp]
  have hNfull : nuclearRepulsion m Y = (∑ i, ∑ j, NN i j) / 2 := by
    have h := two_mul_repulsionSum_eq_symmetric_sum (fun a => (m.charge a : ℝ)) Y.val
    change 2 * nuclearRepulsion m Y = ∑ i, ∑ j, NN i j at h
    linarith only [h]
  have hEfull : fragmentElectronicPotential m Y x = (∑ i, ∑ j, EE i j) / 2 - ∑ i, ∑ j, EN i j := by
    have h := two_mul_repulsionSum_eq_symmetric_sum (fun _ : Fin n => (1 : ℝ)) x
    simp only [one_mul] at h
    change repulsionSum (fun _ => 1) x - (∑ i, ∑ j, EN i j) = _
    change 2 * repulsionSum (fun _ => 1) x = ∑ i, ∑ j, EE i j at h
    linarith only [h]
  have hIntra : (∑ a, (nuclearRepulsion (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) +
      restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) (S a) x)) =
        sameLabelSum ν ν NN / 2 + (sameLabelSum σ σ EE / 2 - sameLabelSum σ ν EN) := by
    simp only [hNN, hE, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
    rw [sum_labelled_fibres_eq ν ν T T hT hT, sum_labelled_fibres_eq σ σ S S hS hS,
      sum_labelled_fibres_eq σ ν S T hS hT]
  change _ = (∑ a, (nuclearRepulsion (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) +
    restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) (S a) x)) + _
  rw [hNfull, hEfull, hIntra, ← sameLabelSum_add_crossLabelSum ν ν NN,
    ← sameLabelSum_add_crossLabelSum σ σ EE, ← sameLabelSum_add_crossLabelSum σ ν EN]
  change _ = _ + (crossLabelSum σ σ EE / 2 + crossLabelSum ν ν NN / 2 - crossLabelSum σ ν EN)
  ring

theorem fragmentPotential_eq_sum_assigned_add_sector_cross (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R))
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) {x : Positions n}
    (hx : x ∈ clusterAssignmentCell R c σ) :
    nuclearRepulsion m Y + fragmentElectronicPotential m Y x =
      (∑ a, (nuclearRepulsion (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) +
        restrictedElectronicPotential (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
          (electronicRegionIndices (some ∘ σ) a) x)) + clusterSectorCrossPotential m Y ν R c q x := by
  rw [clusterSectorCrossPotential_eq_assigned m Y ν R c q hsep σ hσ hx]
  exact fragmentPotential_eq_sum_assigned_add_cross m Y ν σ x

private theorem restrictedElectronicPotential_eq_cluster_outside (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (x : Positions n) :
    restrictedElectronicPotential m Y Sᶜ x =
      fragmentElectronicPotential m Y (electronicClusterFinSplit S x).2 := by
  let e := clusterOutsideIndex S
  let X := (electronicClusterFinSplit S x).2
  have hs (f : Fin n → ℝ) : (∑ i ∈ Sᶜ, f i) = ∑ i : Fin (n - S.card), f (e.symm i) := by
    let e' : (Sᶜ : Finset (Fin n)) ≃ Fin (n - S.card) := (Equiv.setCongr S.coe_compl).trans e
    rw [← Finset.sum_coe_sort Sᶜ f]
    exact Equiv.sum_comp e'.symm (fun i : (Sᶜ : Finset (Fin n)) => f i) |>.symm
  have hx (i : Fin (n - S.card)) : x (e.symm i) = X i := by
    have h := electronicClusterFinSplit_right S x (e.symm i)
    change X (e (e.symm i)) = x (e.symm i) at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hlt (i j : Fin (n - S.card)) :
      ((e.symm i : {k : Fin n // k ∉ S}) : Fin n) < e.symm j ↔ i < j :=
    (clusterOutsideIndex_symm_strictMono S).lt_iff_lt
  change _ = repulsionSum (fun _ => 1) X -
    ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (X i) (Y.val a)
  unfold restrictedElectronicPotential repulsionSum
  simp_rw [hs, hx, hlt, one_mul]

/-- The assignment cross potential for two clusters is the same Coulomb
interaction used in the two-factor multipole expansion. -/
theorem assignedClusterCrossPotential_bool_eq_clusterCrossCoulomb (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool) (x : Positions n) :
    let S := electronicRegionIndices (some ∘ σ) false
    assignedClusterCrossPotential m Y ν σ x = clusterCrossCoulomb m Y ν
      (electronicClusterFinSplit S x).1 (electronicClusterFinSplit S x).2 := by
  let S := electronicRegionIndices (some ∘ σ) false
  change assignedClusterCrossPotential m Y ν σ x = clusterCrossCoulomb m Y ν
    (electronicClusterFinSplit S x).1 (electronicClusterFinSplit S x).2
  have hcompl : electronicRegionIndices (some ∘ σ) true = Sᶜ := by
    ext i
    cases h : σ i <;> simp [S, h]
  have h := fragmentPotential_eq_sum_assigned_add_cross m Y ν σ x
  have hsplit := clusterCoulombPotential_split m Y ν S
    (electronicClusterFinSplit S x).1 (electronicClusterFinSplit S x).2
  simp only [Prod.mk.eta, MeasurableEquiv.symm_apply_apply] at hsplit
  simp only [Fintype.sum_bool, hcompl] at h
  change _ = (_ + restrictedElectronicPotential _ _ Sᶜ x) +
    (_ + restrictedElectronicPotential _ _ S x) + _ at h
  rw [restrictedElectronicPotential_eq_cluster_outside, restrictedElectronicPotential_eq_cluster] at h
  linarith only [h, hsplit]

theorem clusterSectorCrossPotential_bool_eq_clusterCrossCoulomb (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (R : ℝ) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R))
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) {x : Positions n}
    (hx : x ∈ clusterAssignmentCell R c σ) :
    let S := electronicRegionIndices (some ∘ σ) false
    clusterSectorCrossPotential m Y ν R c q x = clusterCrossCoulomb m Y ν
      (electronicClusterFinSplit S x).1 (electronicClusterFinSplit S x).2 := by
  dsimp only
  rw [clusterSectorCrossPotential_eq_assigned m Y ν R c q hsep σ hσ hx]
  exact assignedClusterCrossPotential_bool_eq_clusterCrossCoulomb m Y ν σ x

end Isomerization
