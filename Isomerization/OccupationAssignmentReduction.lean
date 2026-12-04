import Isomerization.ClusterDecoupledLower
import Isomerization.ClusterProductSupport
import Isomerization.DirichletOpenPartition
import Isomerization.DisjointSectorEnergy

open Function MeasureTheory Metric Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

abbrev OccupationAssignment (q : ElectronAllocation ι n) :=
  {σ : Fin n → ι // clusterAssignmentAllocation σ = q}

/-- The finite number of labelled assignment cells in the sector. -/
def occupationAssignmentCellCount (q : ElectronAllocation ι n) : ℕ :=
  Nat.card (OccupationAssignment q)

theorem occupationAssignmentCellCount_pos (q : ElectronAllocation ι n)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) : 0 < occupationAssignmentCellCount q := by
  letI : Nonempty (OccupationAssignment q) := ⟨⟨σ, hσ⟩⟩
  exact Nat.card_pos

private theorem card_clusterAssignment_fiber (σ : Fin n → ι) (a : ι)
    [Fintype {i // σ i = a}] :
    Fintype.card {i // σ i = a} = (clusterAssignmentAllocation σ).val a := by
  classical
  rw [Fintype.card_subtype, clusterAssignmentAllocation_apply]

/-- Equal counts characterize the orbit under electron permutations. -/
theorem clusterAssignment_exists_perm_of_allocation_eq {σ τ : Fin n → ι}
    (h : clusterAssignmentAllocation σ = clusterAssignmentAllocation τ) :
    ∃ p : Equiv.Perm (Fin n), σ ∘ p = τ := by
  classical
  have hc (a : ι) : Fintype.card {i // τ i = a} = Fintype.card {i // σ i = a} := by
    rw [card_clusterAssignment_fiber, card_clusterAssignment_fiber, h]
  let e (a : ι) : {i // τ i = a} ≃ {i // σ i = a} := Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

omit [Fintype ι] in
private def assignmentPermutationFibresEquiv (σ τ : Fin n → ι) :
    {p : Equiv.Perm (Fin n) // σ ∘ p = τ} ≃ (∀ a, {i // τ i = a} ≃ {i // σ i = a}) where
  toFun p a := p.val.subtypeEquiv fun i => by
    change τ i = a ↔ (σ ∘ p.val) i = a
    rw [p.property]
  invFun e := ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    rfl
  right_inv e := by
    funext a
    ext i
    rcases i with ⟨i, rfl⟩
    rfl

/-- The orbit count multiplied by the number of independent within-cluster
permutations equals the number of all electron permutations. -/
theorem occupationAssignmentCellCount_mul_factorial (q : ElectronAllocation ι n)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) :
    occupationAssignmentCellCount q * (∏ a, (q.val a).factorial) = n.factorial := by
  classical
  letI := Fintype.ofFinite (OccupationAssignment q)
  let ℓ (p : Equiv.Perm (Fin n)) : OccupationAssignment q :=
    ⟨σ ∘ p, (clusterAssignmentAllocation_perm σ p).trans hσ⟩
  have hcard (τ : OccupationAssignment q) : Fintype.card {p // ℓ p = τ} = ∏ a, (q.val a).factorial := by
    let e : {p // ℓ p = τ} ≃ {p : Equiv.Perm (Fin n) // σ ∘ p = τ.val} :=
      Equiv.subtypeEquivRight fun p => ⟨congrArg Subtype.val, fun hp =>
        Subtype.ext (show (ℓ p).val = τ.val from hp)⟩
    rw [Fintype.card_congr (e.trans (assignmentPermutationFibresEquiv σ τ.val)), Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    let e' : {i // τ.val i = a} ≃ {i // σ i = a} := Fintype.equivOfCardEq (by
      rw [card_clusterAssignment_fiber, card_clusterAssignment_fiber, τ.property, hσ])
    rw [Fintype.card_equiv e', card_clusterAssignment_fiber, τ.property]
  calc
    _ = ∑ τ : OccupationAssignment q, Fintype.card {p // ℓ p = τ} := by
      simp only [hcard, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
        occupationAssignmentCellCount, Nat.card_eq_fintype_card]
    _ = Fintype.card (Equiv.Perm (Fin n)) :=
      Fintype.card_sigma.symm.trans (Fintype.card_congr (Equiv.sigmaFiberEquiv ℓ))
    _ = _ := by rw [Fintype.card_perm, Fintype.card_fin]

theorem occupationAssignmentCellCount_eq_card_range {R : ℝ} (hR : 0 < R) (c : ι → Spatial)
    (hsep : Pairwise fun a b => 2 * R < dist (c a) (c b)) (q : ElectronAllocation ι n) :
    Nat.card (Set.range (fun σ : OccupationAssignment q => clusterAssignmentCell R c σ.val)) =
      occupationAssignmentCellCount q := by
  have hinj : Injective (fun σ : OccupationAssignment q => clusterAssignmentCell R c σ.val) := by
    intro σ τ heq
    change clusterAssignmentCell R c σ.val = clusterAssignmentCell R c τ.val at heq
    apply Subtype.ext
    by_contra hne
    let x (i : Fin n) := c (σ.val i)
    have hx : x ∈ clusterAssignmentCell R c σ.val := fun i => by simpa only [x, dist_self] using hR
    have hx' : x ∈ clusterAssignmentCell R c τ.val := by rwa [← heq]
    exact Set.disjoint_left.mp (pairwise_disjoint_clusterAssignmentClosedCell R c
      (pairwise_disjoint_clusterClosedBalls R c hsep) hne)
      (clusterAssignmentCell_subset_closedCell R c σ.val hx) (clusterAssignmentCell_subset_closedCell R c τ.val hx')
  exact (Nat.card_congr (Equiv.ofInjective _ hinj)).symm

/-- Smooth localization to the assignment selected by `σ`. -/
def occupationAssignmentComponent (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι) (ψ : Spinor n) : Spinor n :=
  localizeSpinor (electronProductPartition (multiBallPartition R c) (some ∘ σ)) ψ

theorem occupationAssignmentComponent_smooth_compact (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι)
    (ψ : FermionFormCore n) :
    ∀ s, ContDiff ℝ ∞ (occupationAssignmentComponent R c σ ψ.val s) ∧
      HasCompactSupport (occupationAssignmentComponent R c σ ψ.val s) :=
  localizeSpinor_smooth (electronProductPartition_smooth _ (multiBallPartition_smooth R c) _) ψ.property.2

theorem occupationAssignmentComponent_eq_restriction {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n) (ψ : Spinor n)
    (hψ : ∀ s x, ψ s x ≠ 0 → x ∈ clusterOccupationSector R c q) (σ : Fin n → ι) :
    occupationAssignmentComponent R c σ ψ = restrictSpinorToSector (clusterAssignmentCell R c σ) ψ := by
  funext s x
  by_cases hx : x ∈ clusterAssignmentCell R c σ
  · simp only [occupationAssignmentComponent, localizeSpinor, restrictSpinorToSector, indicator_of_mem hx,
      (electronProductPartition_multiBall_on_assignmentCell hR hsep σ hx).1, one_smul]
  · rw [restrictSpinorToSector, indicator_of_notMem hx]
    by_cases hz : ψ s x = 0
    · simp only [occupationAssignmentComponent, localizeSpinor, hz, smul_zero]
    · obtain ⟨τ, _, hτ⟩ := (mem_clusterOccupationSector R c q x).mp (hψ s x hz)
      have hne : some ∘ σ ≠ some ∘ τ := by
        intro he
        have hst : σ = τ := funext fun i => Option.some.inj (congrFun he i)
        exact hx (hst.symm ▸ hτ)
      simp only [occupationAssignmentComponent, localizeSpinor,
        (electronProductPartition_multiBall_on_assignmentCell hR hsep τ hτ).2 _ hne, zero_smul]

theorem occupationAssignmentComponent_mem_cell {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n) (ψ : Spinor n)
    (hψ : ∀ s x, ψ s x ≠ 0 → x ∈ clusterOccupationSector R c q) (σ : Fin n → ι)
    {s : Spins n} {x : Positions n} (hx : occupationAssignmentComponent R c σ ψ s x ≠ 0) :
    x ∈ clusterAssignmentCell R c σ := by
  rw [occupationAssignmentComponent_eq_restriction hR hsep q ψ hψ σ] at hx
  exact by_contra fun hn => hx (indicator_of_notMem hn _)

theorem occupationAssignmentComponent_antisymmetric_of_preserves (R : ℝ) (c : ι → Spatial)
    (σ : Fin n → ι) (ψ : FermionFormCore n) (p : Equiv.Perm (Fin n)) (hp : σ ∘ p = σ)
    (s : Spins n) (x : Positions n) :
    occupationAssignmentComponent R c σ ψ.val (s ∘ p) (x ∘ p) =
      ((p.sign : ℤ) : ℂ) * occupationAssignmentComponent R c σ ψ.val s x :=
  electronProductPartition_localized_perm (multiBallPartition R c) (some ∘ σ) ψ.property.1 p
    (fun i => congrArg some (congrFun hp i)) s x

theorem occupationAssignmentComponent_slice_mem_core (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι)
    (ψ : FermionFormCore n) (a : ι) (t : Spins (n - (electronicRegionIndices (some ∘ σ) a).card))
    (y : Positions (n - (electronicRegionIndices (some ∘ σ) a).card)) :
    let S := electronicRegionIndices (some ∘ σ) a
    sliceClusterSpinor S (occupationAssignmentComponent R c σ ψ.val) t y ∈ FermionFormCore S.card := by
  dsimp only
  apply sliceClusterSpinor_localized_mem_core _ (multiBallPartition R c) (multiBallPartition_smooth R c)
    (some ∘ σ) _ ψ t y
  intro i j hi hj
  exact ((mem_electronicRegionIndices _ _ _).mp hi).trans ((mem_electronicRegionIndices _ _ _).mp hj).symm

theorem occupationAssignmentComponent_slice_mem_ball {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n) (ψ : Spinor n)
    (hψ : ∀ s x, ψ s x ≠ 0 → x ∈ clusterOccupationSector R c q) (σ : Fin n → ι) (a : ι) :
    let S := electronicRegionIndices (some ∘ σ) a
    ∀ (t : Spins (n - S.card)) (y : Positions (n - S.card)) (s : Spins S.card) (x : Positions S.card),
      sliceClusterSpinor S (occupationAssignmentComponent R c σ ψ) t y s x ≠ 0 →
        ∀ i, x i ∈ ball (c a) R := by
  dsimp only
  let S := electronicRegionIndices (some ∘ σ) a
  intro t y s x hx i
  have hm := occupationAssignmentComponent_mem_cell hR hsep q ψ hψ σ hx
  let j := (clusterInsideIndex S).symm i
  have hlabel : σ j = a := Option.some.inj ((mem_electronicRegionIndices _ _ _).mp j.property)
  have hnear := hm (j : Fin n)
  change dist (((electronicClusterFinSplit S).symm (x, y)) j) (c (σ j)) < R at hnear
  rw [electronicClusterFinSplit_symm_inside, hlabel] at hnear
  exact mem_ball.mpr (by simpa only [j, Equiv.apply_symm_apply] using hnear)

theorem signedPermutedSpinor_occupationAssignmentComponent (R : ℝ) (c : ι → Spatial) (σ : Fin n → ι)
    (ψ : FermionFormCore n) (p : Equiv.Perm (Fin n)) :
    signedPermutedSpinor p (occupationAssignmentComponent R c (σ ∘ p) ψ.val) =
      occupationAssignmentComponent R c σ ψ.val := by
  funext s x
  have hcut : electronProductPartition (multiBallPartition R c) (some ∘ (σ ∘ p)) (x ∘ p) =
      electronProductPartition (multiBallPartition R c) (some ∘ σ) x :=
    Equiv.prod_comp p (fun i => multiBallPartition R c (some (σ i)) (x i))
  have hsign : ((p.sign : ℤ) : ℂ) * ((p.sign : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
  unfold signedPermutedSpinor occupationAssignmentComponent localizeSpinor
  rw [hcut, ψ.property.1 p s x, Complex.real_smul, Complex.real_smul]
  calc
    _ = (((p.sign : ℤ) : ℂ) * ((p.sign : ℤ) : ℂ)) *
        (electronProductPartition (multiBallPartition R c) (some ∘ σ) x : ℂ) * ψ.val s x := by ring
    _ = _ := by rw [hsign, one_mul]

/-- A core state in the representative cell, antisymmetric within each
assigned group, extends to the full fermionic occupation sector. -/
theorem exists_occupationAssignmentComponent_eq {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) (v : Spinor n)
    (hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s))
    (hSupp : ∀ s x, v s x ≠ 0 → x ∈ clusterAssignmentCell R c σ)
    (hanti : ∀ (p : Equiv.Perm (Fin n)), σ ∘ p = σ → ∀ s x,
      v (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * v s x) :
    ∃ ψ : FermionFormCore n, (∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) ∧
      occupationAssignmentComponent R c σ ψ.val = v := by
  classical
  let L : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun p => σ ∘ p = σ
  have hL : 0 < L.card := Finset.card_pos.mpr ⟨Equiv.refl _, by simp [L]⟩
  have hL' : (L.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  let ψ₀ : FermionFormCore n := ⟨signedPermutationSum v, signedPermutationSum_mem_core hv⟩
  let ψ := (L.card : ℂ)⁻¹ • ψ₀
  have hψ (s : Spins n) (x : Positions n) (hx : ψ.val s x ≠ 0) :
      x ∈ clusterOccupationSector R c q := by
    have hn : signedPermutationSum v s x ≠ 0 := by
      intro hz
      apply hx
      change (L.card : ℂ)⁻¹ * signedPermutationSum v s x = 0
      rw [hz, mul_zero]
    obtain ⟨p, hp⟩ : ∃ p : Equiv.Perm (Fin n), v (s ∘ p) (x ∘ p) ≠ 0 := by
      by_contra! hp
      apply hn
      unfold signedPermutationSum
      exact Finset.sum_eq_zero fun p _ => by rw [hp p, mul_zero]
    have hcomp : (σ ∘ p.symm) ∘ p = σ := by ext i; simp
    have hcell := (clusterAssignmentCell_perm_iff R c (σ ∘ p.symm) p x).mp
      (by rw [hcomp]; exact hSupp _ _ hp)
    exact (mem_clusterOccupationSector R c q x).mpr
      ⟨σ ∘ p.symm, (clusterAssignmentAllocation_perm σ p.symm).trans hσ, hcell⟩
  have hd := pairwise_disjoint_clusterClosedBalls R c fun a b hab => by linarith only [hR, hsep hab]
  have hon (s : Spins n) (x : Positions n) (hx : x ∈ clusterAssignmentCell R c σ) :
      signedPermutationSum v s x = (L.card : ℂ) * v s x := by
    unfold signedPermutationSum
    calc
      _ = ∑ p : Equiv.Perm (Fin n), if σ ∘ p = σ then v s x else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases he : σ ∘ p = σ
        · have hs : ((p.sign : ℤ) : ℂ) * ((p.sign : ℤ) : ℂ) = 1 := by
            rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
          change ((p.sign : ℤ) : ℂ) * v (s ∘ p) (x ∘ p) = _
          rw [if_pos he, hanti p he, ← mul_assoc, hs, one_mul]
        · have hz : v (s ∘ p) (x ∘ p) = 0 := by
            by_contra hne
            have hx' := (clusterAssignmentCell_perm_iff R c σ p x).mpr hx
            exact Set.disjoint_left.mp (pairwise_disjoint_clusterAssignmentClosedCell R c hd he)
              (clusterAssignmentCell_subset_closedCell R c (σ ∘ p) hx')
              (clusterAssignmentCell_subset_closedCell R c σ (hSupp _ _ hne))
          rw [if_neg he, hz, mul_zero]
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine ⟨ψ, hψ, ?_⟩
  rw [occupationAssignmentComponent_eq_restriction hR hsep q ψ.val hψ σ]
  funext s x
  by_cases hx : x ∈ clusterAssignmentCell R c σ
  · rw [restrictSpinorToSector, indicator_of_mem hx]
    change (L.card : ℂ)⁻¹ * signedPermutationSum v s x = v s x
    rw [hon s x hx, ← mul_assoc, inv_mul_cancel₀ hL', one_mul]
  · rw [restrictSpinorToSector, indicator_of_notMem hx]
    exact (not_ne_iff.mp (fun h => hx (hSupp s x h))).symm

private theorem sum_occupationAssignments_eq_sum_localized {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n)
    [Fintype (OccupationAssignment q)] (ψ : Spinor n)
    (hψ : ∀ s x, ψ s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (F : Spinor n → ℝ) (hF : F 0 = 0) :
    (∑ σ : OccupationAssignment q, F (occupationAssignmentComponent R c σ.val ψ)) =
      ∑ label, F (localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ) := by
  classical
  let e : OccupationAssignment q ↪ (Fin n → Option ι) :=
    ⟨fun σ => some ∘ σ.val, fun _ _ h => Subtype.ext (funext fun i => Option.some.inj (congrFun h i))⟩
  change (∑ σ : OccupationAssignment q, F (localizeSpinor
    (electronProductPartition (multiBallPartition R c) (e σ)) ψ)) = _
  rw [← Finset.sum_map Finset.univ e
    (fun label => F (localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ))]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro label _ hl
  have hz : localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ = 0 := by
    funext s x
    by_cases hx : ψ s x = 0
    · simp only [localizeSpinor, hx, smul_zero, Pi.zero_apply]
    · obtain ⟨σ, hσ, hcell⟩ := (mem_clusterOccupationSector R c q x).mp (hψ s x hx)
      have hne : label ≠ some ∘ σ := fun he => hl
        (Finset.mem_map.mpr ⟨⟨σ, hσ⟩, Finset.mem_univ _, he.symm⟩)
      simp only [localizeSpinor, (electronProductPartition_multiBall_on_assignmentCell hR hsep σ hcell).2 label hne,
        zero_smul, Pi.zero_apply]
  rw [hz, hF]

private theorem occupationAssignmentComponent_scale {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (F : Spinor n → ℝ) (hF0 : F 0 = 0)
    (hFperm : ∀ (p : Equiv.Perm (Fin n)) (v : Spinor n),
      (∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s)) → F (signedPermutedSpinor p v) = F v)
    (hFsum : (∑ label, F (localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ.val)) =
      F ψ.val) :
    F ψ.val = (occupationAssignmentCellCount q : ℝ) * F (occupationAssignmentComponent R c σ ψ.val) := by
  classical
  letI := Fintype.ofFinite (OccupationAssignment q)
  have hval (τ : OccupationAssignment q) :
      F (occupationAssignmentComponent R c τ.val ψ.val) = F (occupationAssignmentComponent R c σ ψ.val) := by
    obtain ⟨p, hp⟩ := clusterAssignment_exists_perm_of_allocation_eq (hσ.trans τ.property.symm)
    have he := signedPermutedSpinor_occupationAssignmentComponent R c σ ψ p
    rw [hp] at he
    rw [← he, hFperm p _ (occupationAssignmentComponent_smooth_compact R c τ.val ψ)]
  rw [← hFsum, ← sum_occupationAssignments_eq_sum_localized hR hsep q ψ.val hψ F hF0]
  simp only [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    occupationAssignmentCellCount, Nat.card_eq_fintype_card]

theorem occupationAssignmentComponent_mass_eq {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) :
    mass ψ.val = (occupationAssignmentCellCount q : ℝ) * mass (occupationAssignmentComponent R c σ ψ.val) := by
  apply occupationAssignmentComponent_scale hR hsep q ψ hψ σ hσ mass (by simp [mass])
    (fun p _ hv => mass_signedPermutedSpinor p hv)
  exact localizeSpinor_mass _ (electronProductPartition_smooth _ (multiBallPartition_smooth R c))
    (electronProductPartition_square_sum _ (multiBallPartition_square_sum hR hsep)) ψ.val ψ.property.2

theorem exists_normalized_occupationAssignmentComponent_eq {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) (v : Spinor n)
    (hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s)) (hmass : mass v = 1)
    (hSupp : ∀ s x, v s x ≠ 0 → x ∈ clusterAssignmentCell R c σ)
    (hanti : ∀ (p : Equiv.Perm (Fin n)), σ ∘ p = σ → ∀ s x,
      v (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * v s x) :
    ∃ ψ : FermionFormCore n, testState ψ.val ∧
      (∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) ∧
      occupationAssignmentComponent R c σ ψ.val =
        fun s x => ((Real.sqrt (occupationAssignmentCellCount q : ℝ))⁻¹ : ℝ) * v s x := by
  obtain ⟨ψ, hψ, hvψ⟩ := exists_occupationAssignmentComponent_eq hR hsep q σ hσ v hv hSupp hanti
  let t := (Real.sqrt (occupationAssignmentCellCount q : ℝ))⁻¹
  let φ := (t : ℂ) • ψ
  have hm := occupationAssignmentComponent_mass_eq hR hsep q ψ hψ σ hσ
  rw [hvψ, hmass, mul_one] at hm
  have hC : 0 < (occupationAssignmentCellCount q : ℝ) := Nat.cast_pos.mpr (occupationAssignmentCellCount_pos q σ hσ)
  have hmφ : mass φ.val = 1 := by
    change mass (fun s x => (t : ℂ) * ψ.val s x) = 1
    rw [mass_real_mul, hm]
    dsimp only [t]
    rw [inv_pow, Real.sq_sqrt hC.le, inv_mul_cancel₀ hC.ne']
  refine ⟨φ, ⟨φ.property.1, φ.property.2, hmφ⟩, fun s x hx => hψ s x ?_, ?_⟩
  · intro hz
    apply hx
    change (t : ℂ) * ψ.val s x = 0
    rw [hz, mul_zero]
  · funext s x
    have h := congrFun (congrFun hvψ s) x
    change electronProductPartition (multiBallPartition R c) (some ∘ σ) x • ψ.val s x = v s x at h
    change electronProductPartition (multiBallPartition R c) (some ∘ σ) x • ((t : ℂ) * ψ.val s x) =
      (t : ℂ) * v s x
    rw [← h, Complex.real_smul, Complex.real_smul]
    ring

/-- Two normalized fragment trials give a normalized global trial with the
prescribed occupation and exactly their product on the representative cell,
scaled by the inverse square root of the number of cells. -/
theorem exists_normalized_occupationAssignmentComponent_eq_clusterProduct {R : ℝ} (hR : 0 < R)
    {c : Bool → Spatial} (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation Bool n) (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ {v : Spinor S.card} {w : Spinor (n - S.card)}, testState v → testState w →
      (∀ s x, v s x ≠ 0 → ∀ i, x i ∈ ball (c false) R) →
      (∀ s x, w s x ≠ 0 → ∀ i, x i ∈ ball (c true) R) →
      ∃ ψ : FermionFormCore n, testState ψ.val ∧
        (∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) ∧
        occupationAssignmentComponent R c σ ψ.val = fun s x =>
          ((Real.sqrt (occupationAssignmentCellCount q : ℝ))⁻¹ : ℝ) * clusterProduct S v w s x := by
  dsimp only
  let S := electronicRegionIndices (some ∘ σ) false
  intro v w hv hw hsupv hsupw
  have hS (i : Fin n) : i ∈ S ↔ σ i = false := by simp [S]
  apply exists_normalized_occupationAssignmentComponent_eq hR hsep q σ hσ (clusterProduct S v w)
    (clusterProduct_smooth_compact S hv.2.1 hw.2.1)
  · rw [mass_clusterProduct, hv.2.2, hw.2.2, mul_one]
  · intro s x hx i
    have hc := clusterProduct_mem_region hsupv hsupw hx
    by_cases hi : i ∈ S
    · simpa only [(hS i).mp hi] using mem_ball.mp (hc.1 i hi)
    · have he : σ i = true := by cases h : σ i <;> simp_all
      simpa only [he] using mem_ball.mp (hc.2 i hi)
  · intro p hp
    apply clusterProduct_perm S hv.1 hw.1 p
    intro i
    have h := congrFun hp i
    change σ (p i) = σ i at h
    simp only [hS, h]

theorem occupationAssignmentComponent_kinetic_eq {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) :
    kineticEnergy ψ.val = (occupationAssignmentCellCount q : ℝ) *
      kineticEnergy (occupationAssignmentComponent R c σ ψ.val) := by
  apply occupationAssignmentComponent_scale hR hsep q ψ hψ σ hσ kineticEnergy
    (by simp [kineticEnergy, electronKineticEnergy]) (fun p _ hv => kineticEnergy_signedPermutedSpinor p hv)
  rw [localizeSpinor_kinetic_ims _ (electronProductPartition_smooth _ (multiBallPartition_smooth R c))
    (electronProductPartition_square_sum _ (multiBallPartition_square_sum hR hsep)) ψ.val ψ.property.2,
    clusterOccupationLocalization_error_eq_zero hR hsep q ψ.val hψ, add_zero]

theorem occupationAssignmentComponent_energy_eq (m : Molecule) (Y : Configuration m)
    {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) :
    unnormalizedFragmentEnergyForm m Y n ψ.val =
      (occupationAssignmentCellCount q : ℝ) *
        unnormalizedFragmentEnergyForm m Y n (occupationAssignmentComponent R c σ ψ.val) := by
  apply occupationAssignmentComponent_scale hR hsep q ψ hψ σ hσ (unnormalizedFragmentEnergyForm m Y n)
  · simp [unnormalizedFragmentEnergyForm, mass, kineticEnergy, electronKineticEnergy,
      electronRepulsionEnergy, fragmentElectronNuclearAttraction]
  · intro p v hv
    have he := fragmentEnergyForm_signedPermutedSpinor m Y p hv
    unfold fragmentEnergyForm at he
    unfold unnormalizedFragmentEnergyForm
    rw [mass_signedPermutedSpinor p hv]
    linarith only [he]
  · rw [unnormalizedFragmentEnergyForm_ims m Y _ (electronProductPartition_smooth _ (multiBallPartition_smooth R c))
      (electronProductPartition_square_sum _ (multiBallPartition_square_sum hR hsep)) ψ.val ψ.property.2,
      clusterOccupationLocalization_error_eq_zero hR hsep q ψ.val hψ, add_zero]

private theorem weightedPotential_signedPermutedSpinor (V : Positions n → ℝ) (p : Equiv.Perm (Fin n))
    (hV : ∀ x, V (x ∘ p) = V x) (v : Spinor n) :
    (∑ s, ∫ x, V x * ‖signedPermutedSpinor p v s x‖ ^ 2) = ∑ s, ∫ x, V x * ‖v s x‖ ^ 2 := by
  calc
    _ = ∑ s, ∫ x, V (x ∘ p) * ‖v (s ∘ p) (x ∘ p)‖ ^ 2 := by
      simp only [signedPermutedSpinor, norm_mul, norm_sign_eq_one, one_mul, hV]
    _ = ∑ s, ∫ x, V x * ‖v (s ∘ p) x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      simpa only [coordinatePermutation_eq] using
        (measurePreserving_coordinatePermutation p).integral_comp (coordinatePermutation p).measurableEmbedding
          (fun x => V x * ‖v (s ∘ p) x‖ ^ 2)
    _ = _ := Equiv.sum_comp (spinPermutation p) (fun s => ∫ x, V x * ‖v s x‖ ^ 2)

theorem occupationAssignmentComponent_weightedPotential_eq (V : Positions n → ℝ) (hV : Measurable V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) (hperm : ∀ (p : Equiv.Perm (Fin n)) x, V (x ∘ p) = V x)
    {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) :
    (∑ s, ∫ x, V x * ‖ψ.val s x‖ ^ 2) = (occupationAssignmentCellCount q : ℝ) *
      ∑ s, ∫ x, V x * ‖occupationAssignmentComponent R c σ ψ.val s x‖ ^ 2 := by
  apply occupationAssignmentComponent_scale hR hsep q ψ hψ σ hσ (fun v => ∑ s, ∫ x, V x * ‖v s x‖ ^ 2)
    (by simp) (fun p v _ => weightedPotential_signedPermutedSpinor V p (hperm p) v)
  exact localizeSpinor_weighted_potential_sum _
    (electronProductPartition_square_sum _ (multiBallPartition_square_sum hR hsep)) ψ.val V
      (fun label s => boundedPotential_mul_sq_integrable
        (localizeSpinor_smooth (electronProductPartition_smooth _ (multiBallPartition_smooth R c) label)
          ψ.property.2 s) hV hC)

theorem occupationAssignmentComponent_decoupledEnergy_eq (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) :
    let V := clusterSectorCrossPotential m Y ν R c q
    let v := occupationAssignmentComponent R c σ ψ.val
    unnormalizedFragmentEnergyForm m Y n ψ.val - (∑ s, ∫ x, V x * ‖ψ.val s x‖ ^ 2) =
      (occupationAssignmentCellCount q : ℝ) *
        (unnormalizedFragmentEnergyForm m Y n v - ∑ s, ∫ x, V x * ‖v s x‖ ^ 2) := by
  dsimp only
  have hdis := pairwise_disjoint_clusterClosedBalls R c fun a b hab => by linarith only [hR, hsep hab]
  rw [occupationAssignmentComponent_energy_eq m Y hR hsep q ψ hψ σ hσ,
    occupationAssignmentComponent_weightedPotential_eq _ (clusterSectorCrossPotential_measurable m Y ν R c q)
      (clusterSectorCrossPotential_abs_le_four_radius m Y ν hR c q hsep hY)
      (clusterSectorCrossPotential_perm m Y ν R c q hdis) hR hsep q ψ hψ σ hσ,
    mul_sub]

end Isomerization
