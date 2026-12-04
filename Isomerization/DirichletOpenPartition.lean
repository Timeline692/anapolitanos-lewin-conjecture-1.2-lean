import Isomerization.ClusterDirichletDomain

open Set MeasureTheory Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Isomerization

variable {n : ℕ} {ι : Type*} [Fintype ι]

def restrictSpinorToSector (A : Set (Positions n)) (ψ : Spinor n) : Spinor n :=
  fun s => A.indicator (ψ s)

private theorem restrictSpinorToSector_eventuallyEq_zero {A : Set (Positions n)}
    (ψ : Spinor n) (s : Spins n) {x : Positions n} (hx : x ∉ closure A) :
    restrictSpinorToSector A ψ s =ᶠ[𝓝 x] 0 := by
  have hN : (closure A)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
  filter_upwards [hN] with y hy
  exact indicator_of_notMem (fun h => hy (subset_closure h)) _

private theorem restrictSpinorToSector_eventuallyEq (A : ι → Set (Positions n))
    (hsep : ∀ i j, i ≠ j → Disjoint (closure (A i)) (closure (A j)))
    (i : ι) (ψ : Spinor n) (hψ : ∀ s x, ψ s x ≠ 0 → x ∈ ⋃ j, A j)
    (s : Spins n) {x : Positions n} (hx : x ∈ closure (A i)) :
    restrictSpinorToSector (A i) ψ s =ᶠ[𝓝 x] ψ s := by
  let B := ⋃ j : {j // j ≠ i}, closure (A j.val)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hxB : x ∉ B := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (hsep i j.val (Ne.symm j.property)) hx hj
  filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hy
  by_cases h : y ∈ A i
  · exact indicator_of_mem h _
  · have hz : ψ s y = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hψ s y hne)
      have hji : j ≠ i := fun he => h (he ▸ hj)
      exact hy (mem_iUnion_of_mem ⟨j, hji⟩ (subset_closure hj))
    rw [restrictSpinorToSector, indicator_of_notMem h, hz]

section Partition

variable (A : ι → Set (Positions n))
  (hsep : ∀ i j, i ≠ j → Disjoint (closure (A i)) (closure (A j)))
  (hperm : ∀ i (p : Equiv.Perm (Fin n)) x, x ∘ p ∈ A i ↔ x ∈ A i)

/-- Restriction of a smooth state supported in a finite separated union to one
sector. The separation makes the restriction locally either the state or zero. -/
def sectorCoreRestriction (i : ι) : fermionCoreSupportedIn (⋃ j, A j) →ₗ[ℂ] FermionFormCore n where
  toFun ψ := ⟨restrictSpinorToSector (A i) ψ.val.val, by
    constructor
    · intro p s x
      by_cases hx : x ∈ A i
      · simp only [restrictSpinorToSector, indicator_of_mem hx, indicator_of_mem ((hperm i p x).2 hx)]
        exact ψ.val.property.1 p s x
      · simp only [restrictSpinorToSector, indicator_of_notMem hx,
          indicator_of_notMem (fun h => hx ((hperm i p x).1 h)), mul_zero]
    · intro s
      constructor
      · rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hx : x ∈ closure (A i)
        · exact ((ψ.val.property.2 s).1.contDiffAt).congr_of_eventuallyEq
            (restrictSpinorToSector_eventuallyEq A hsep i ψ.val.val ψ.property s hx)
        · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
            (restrictSpinorToSector_eventuallyEq_zero ψ.val.val s hx)
      · apply (ψ.val.property.2 s).2.mono
        intro x hx hzero
        exact hx (by simp [restrictSpinorToSector, hzero])⟩
  map_add' ψ φ := by
    apply Subtype.ext
    funext s x
    change (A i).indicator (fun z => ψ.val.val s z + φ.val.val s z) x =
      (A i).indicator (ψ.val.val s) x + (A i).indicator (φ.val.val s) x
    by_cases hx : x ∈ A i <;> simp [hx]
  map_smul' c ψ := by
    apply Subtype.ext
    funext s x
    change (A i).indicator (fun z => c • ψ.val.val s z) x = c • (A i).indicator (ψ.val.val s) x
    by_cases hx : x ∈ A i <;> simp [hx]

theorem sectorCoreRestriction_mem (i : ι) (ψ : fermionCoreSupportedIn (⋃ j, A j)) :
    sectorCoreRestriction A hsep hperm i ψ ∈ fermionCoreSupportedIn (A i) := by
  intro s x hx
  by_contra h
  exact hx (indicator_of_notMem h _)

theorem sum_sectorCoreRestriction (ψ : fermionCoreSupportedIn (⋃ j, A j)) :
    (∑ i, sectorCoreRestriction A hsep hperm i ψ) = ψ.val := by
  classical
  apply Subtype.ext
  funext s x
  simp only [Submodule.coe_sum, Finset.sum_apply]
  change (∑ i, (A i).indicator (ψ.val.val s) x) = ψ.val.val s x
  by_cases h : ψ.val.val s x = 0
  · simp [indicator_apply, h]
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (ψ.property s x h)
    rw [Finset.sum_eq_single i, indicator_of_mem hi]
    · intro j _ hji
      exact indicator_of_notMem (fun hj =>
        Set.disjoint_left.mp (hsep j i hji) (subset_closure hj) (subset_closure hi)) _
    · simp

theorem sectorCoreRestriction_graph_norm_le (i : ι) (ψ : fermionCoreSupportedIn (⋃ j, A j)) :
    ‖formCoreToClosure n (sectorCoreRestriction A hsep hperm i ψ)‖ ≤ ‖formCoreToClosure n ψ.val‖ := by
  let φ := sectorCoreRestriction A hsep hperm i ψ
  change ‖formCoreGraph n φ‖ ≤ ‖formCoreGraph n ψ.val‖
  have hm (s : Spins n) : ‖formCoreGraph n φ (s, none)‖ ≤ ‖formCoreGraph n ψ.val (s, none)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [formCoreGraph_massEntry φ s, formCoreGraph_massEntry ψ.val s] with x hφx hψx
    rw [hφx, hψx]
    change ‖(A i).indicator (ψ.val.val s) x‖ ≤ ‖ψ.val.val s x‖
    by_cases hx : x ∈ A i <;> simp [hx]
  have hd (s : Spins n) (k : Fin n) (l : Fin 3) :
      ‖formCoreGraph n φ (s, some (k, l))‖ ≤ ‖formCoreGraph n ψ.val (s, some (k, l))‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [formCoreGraph_derivativeEntry φ s k l, formCoreGraph_derivativeEntry ψ.val s k l]
      with x hφx hψx
    rw [hφx, hψx]
    change ‖fderiv ℝ (restrictSpinorToSector (A i) ψ.val.val s) x (coordinateDirection k l)‖ ≤
      ‖fderiv ℝ (ψ.val.val s) x (coordinateDirection k l)‖
    by_cases hx : x ∈ closure (A i)
    · rw [(restrictSpinorToSector_eventuallyEq A hsep i ψ.val.val ψ.property s hx).fderiv_eq]
    · rw [(restrictSpinorToSector_eventuallyEq_zero ψ.val.val s hx).fderiv_eq]
      simp
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  rintro ⟨s, _ | ⟨k, l⟩⟩ _
  · exact pow_le_pow_left₀ (norm_nonneg _) (hm s) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (hd s k l) 2

include hsep hperm in
/-- A vector in the Dirichlet domain of a finite separated union is the sum
of vectors in the individual closed Dirichlet domains. -/
theorem exists_closedDirichlet_sector_decomposition (u : sobolevGraphClosure n)
    (hu : u ∈ closedDirichletFormDomain (⋃ i, A i)) :
    ∃ v : ι → sobolevGraphClosure n, (∀ i, v i ∈ closedDirichletFormDomain (A i)) ∧
      (∑ i, v i) = u := by
  classical
  have hm : u ∈ closure (formCoreToClosure n '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ ⋃ i, A i}) := by
    rw [← closedDirichletFormDomain_carrier]
    exact hu
  obtain ⟨w, hw, hwlim⟩ := mem_closure_iff_seq_limit.mp hm
  choose ψ hψ hψw using hw
  let z (j : ℕ) : fermionCoreSupportedIn (⋃ i, A i) := ⟨ψ j, hψ j⟩
  let r (i : ι) := sectorCoreRestriction A hsep hperm i
  let g (i : ι) (j : ℕ) := formCoreToClosure n (r i (z j))
  have heq (j : ℕ) : formCoreToClosure n (z j).val = w j := hψw j
  have hc (i : ι) : CauchySeq (g i) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hwlim.cauchySeq ε hε
    refine ⟨N, fun j hj k hk => ?_⟩
    change dist (formCoreToClosure n (r i (z j))) (formCoreToClosure n (r i (z k))) < ε
    rw [dist_eq_norm, ← map_sub (formCoreToClosure n), ← map_sub (r i)]
    have hbound := sectorCoreRestriction_graph_norm_le A hsep hperm i (z j - z k)
    refine hbound.trans_lt ?_
    change ‖formCoreToClosure n ((z j).val - (z k).val)‖ < ε
    rw [map_sub, heq, heq, ← dist_eq_norm]
    exact hN j hj k hk
  choose v hv using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨v, fun i => ?_, ?_⟩
  · have hclosed : IsClosed (closedDirichletFormDomain (A i) : Set (sobolevGraphClosure n)) :=
      Submodule.isClosed_topologicalClosure _
    apply hclosed.mem_of_tendsto (hv i)
    refine .of_forall fun j => ?_
    change g i j ∈ (closedDirichletFormDomain (A i) : Set (sobolevGraphClosure n))
    rw [closedDirichletFormDomain_carrier]
    exact subset_closure ⟨r i (z j), sectorCoreRestriction_mem A hsep hperm i (z j), rfl⟩
  · have hsum (j : ℕ) : (∑ i, g i j) = w j := by
      change (∑ i, formCoreToClosure n (r i (z j))) = w j
      rw [← map_sum, sum_sectorCoreRestriction, heq]
    have hlim := tendsto_finset_sum (Finset.univ : Finset ι) (fun i _ => hv i)
    have hlim' : Tendsto w atTop (𝓝 (∑ i, v i)) := by
      change Tendsto (fun j => ∑ i, g i j) atTop (𝓝 (∑ i, v i)) at hlim
      simpa only [hsum] using hlim
    exact tendsto_nhds_unique hlim' hwlim

end Partition

end Isomerization
