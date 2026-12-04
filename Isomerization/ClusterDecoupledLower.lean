import Isomerization.ClusterCrossPotential
import Isomerization.ClusterOccupationLower

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem boundedPotential_mul_sq_integrable {ψ : Positions n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ) {V : Positions n → ℝ} (hV : Measurable V)
    {C : ℝ} (hC : ∀ x, |V x| ≤ C) : Integrable (fun x => V x * ‖ψ x‖ ^ 2) := by
  have hmass := continuous_compact_mass_integrable hψ.1.continuous hψ.2
  refine (hmass.const_mul C).mono'
    (hV.mul ((hψ.1.continuous.norm.pow 2).measurable)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ x‖)]
  exact mul_le_mul_of_nonneg_right (hC x) (sq_nonneg _)

theorem localizeSpinor_weighted_potential_sum {α : Type*} [Fintype α]
    (χ : α → Positions n → ℝ) (hpart : ∀ x, ∑ a, χ a x ^ 2 = 1) (ψ : Spinor n)
    (V : Positions n → ℝ)
    (hi : ∀ a s, Integrable (fun x => V x * ‖localizeSpinor (χ a) ψ s x‖ ^ 2)) :
    (∑ a, ∑ s, ∫ x, V x * ‖localizeSpinor (χ a) ψ s x‖ ^ 2) = ∑ s, ∫ x, V x * ‖ψ s x‖ ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_finset_sum _ (fun a _ => hi a s)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  calc
    _ = ∑ a, (V x * ‖ψ s x‖ ^ 2) * χ a x ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [localizeSpinor, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    _ = _ := by rw [← Finset.mul_sum, hpart, mul_one]

private theorem localizeSpinor_assignment_decoupled_ge (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) {R : ℝ} (hR : 0 < R)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (hvSupp : ∀ s x, localizeSpinor (electronProductPartition (multiBallPartition R c)
      (some ∘ σ)) ψ.val s x ≠ 0 → x ∈ clusterAssignmentCell R c σ) :
    let v := localizeSpinor (electronProductPartition (multiBallPartition R c) (some ∘ σ)) ψ.val
    clusterOccupationThreshold m Y ν q * mass v ≤ unnormalizedFragmentEnergyForm m Y n v -
      ∑ s, ∫ x, clusterSectorCrossPotential m Y ν R c q x * ‖v s x‖ ^ 2 := by
  classical
  let label := some ∘ σ
  let v := localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ.val
  let S (a : ι) := electronicRegionIndices label a
  let ma (a : ι) := nuclearFragment m ν a
  let Ya (a : ι) := nuclearFragmentConfiguration m Y ν a
  let G (a : ι) := restrictedFragmentFormDensity (ma a) (Ya a) (S a) v
  let V := clusterSectorCrossPotential m Y ν R c q
  have hdis := pairwise_disjoint_clusterClosedBalls R c fun a b hab => by linarith only [hR, hsep hab]
  have hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s) := localizeSpinor_smooth
    (electronProductPartition_smooth _ (multiBallPartition_smooth R c) label) ψ.property.2
  have hcount (a : ι) : (S a).card = q.val a := by
    dsimp only [S, label]
    rw [electronicRegionIndices_some_comp_card, hσ]
  have hForm (a : ι) : fragmentGroundEnergy (ma a) (Ya a) (q.val a) * mass v ≤ ∑ s, ∫ x, G a s x := by
    rw [← hcount a]
    apply restrictedFragmentEnergy_ge (ma a) (Ya a) (S a) v hv
    intro t y
    have hlabel (i j : Fin n) (hi : i ∈ S a) (hj : j ∈ S a) : label i = label j :=
      ((mem_electronicRegionIndices label a i).mp hi).trans
        ((mem_electronicRegionIndices label a j).mp hj).symm
    exact (sliceClusterSpinor_localized_mem_core (S a) (multiBallPartition R c)
      (multiBallPartition_smooth R c) label hlabel ψ t y).1
  have hGi (a : ι) (s : Spins n) : Integrable (G a s) :=
    restrictedFragmentFormDensity_integrable (ma a) (Ya a) (S a) v hv s
  have hVi (s : Spins n) : Integrable (fun x => V x * ‖v s x‖ ^ 2) :=
    boundedPotential_mul_sq_integrable (hv s) (clusterSectorCrossPotential_measurable m Y ν R c q)
      (clusterSectorCrossPotential_abs_le_four_radius m Y ν hR c q hsep hY)
  have hsum (f : Fin n → ℝ) : (∑ a, ∑ i ∈ S a, f i) = ∑ i, f i := by
    have hS (a : ι) : S a = Finset.univ.filter fun i => σ i = a := by
      ext i
      simp [S, label]
    simp only [hS]
    exact Finset.sum_fiberwise Finset.univ σ f
  have hpoint (s : Spins n) (x : Positions n) :
      (∑ a, G a s x) = fragmentFormDensity m Y v s x - V x * ‖v s x‖ ^ 2 := by
    have hp : (∑ a, (nuclearRepulsion (ma a) (Ya a) + restrictedElectronicPotential (ma a) (Ya a) (S a) x)) *
          ‖v s x‖ ^ 2 = (nuclearRepulsion m Y + fragmentElectronicPotential m Y x - V x) * ‖v s x‖ ^ 2 := by
      by_cases hx : v s x = 0
      · simp [hx]
      have he := fragmentPotential_eq_sum_assigned_add_sector_cross m Y ν R c q hdis σ hσ (hvSupp s x hx)
      change nuclearRepulsion m Y + fragmentElectronicPotential m Y x =
        (∑ a, (nuclearRepulsion (ma a) (Ya a) + restrictedElectronicPotential (ma a) (Ya a) (S a) x)) + V x at he
      rw [he, add_sub_cancel_right]
    simp only [G, restrictedFragmentFormDensity, fragmentFormDensity, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum, ← Finset.sum_add_distrib, hp]
    ring
  change clusterOccupationThreshold m Y ν q * mass v ≤ unnormalizedFragmentEnergyForm m Y n v -
    ∑ s, ∫ x, V x * ‖v s x‖ ^ 2
  calc
    _ ≤ ∑ a, ∑ s, ∫ x, G a s x := by
      unfold clusterOccupationThreshold
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun a _ => hForm a
    _ = _ := by
      rw [Finset.sum_comm, unnormalizedFragmentEnergyForm_eq_integral_density m Y v hv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_finset_sum _ (fun a _ => hGi a s),
        ← integral_sub (fragmentFormDensity_integrable m Y v hv s) (hVi s)]
      exact integral_congr_ae (.of_forall (hpoint s))

/-- Subtracting the actual cross potential leaves the full isolated-fragment
threshold as a lower bound in a prescribed occupation sector. -/
theorem unnormalizedFragmentEnergyForm_sub_clusterSectorCross_ge_threshold
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (c : ι → Spatial) {R : ℝ}
    (hR : 0 < R) (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) :
    clusterOccupationThreshold m Y ν q * mass ψ.val ≤ unnormalizedFragmentEnergyForm m Y n ψ.val -
      ∑ s, ∫ x, clusterSectorCrossPotential m Y ν R c q x * ‖ψ.val s x‖ ^ 2 := by
  classical
  let χ := electronProductPartition (multiBallPartition R c) (n := n)
  let V := clusterSectorCrossPotential m Y ν R c q
  have hχ (label : Fin n → Option ι) : ContDiff ℝ ∞ (χ label) :=
    electronProductPartition_smooth _ (multiBallPartition_smooth R c) label
  have hpart := electronProductPartition_square_sum (n := n) _ (multiBallPartition_square_sum hR hsep)
  have hassigned (label : Fin n → Option ι) (s : Spins n) (x : Positions n)
      (h : localizeSpinor (χ label) ψ.val s x ≠ 0) :
      ∃ σ, clusterAssignmentAllocation σ = q ∧ x ∈ clusterAssignmentCell R c σ ∧ label = some ∘ σ := by
    have hψx : ψ.val s x ≠ 0 := fun hz => h (by simp [localizeSpinor, hz])
    obtain ⟨σ, hσ, hx⟩ := (mem_clusterOccupationSector R c q x).mp (hψ s x hψx)
    refine ⟨σ, hσ, hx, ?_⟩
    by_contra hne
    have hχx : χ label x = 0 := (electronProductPartition_multiBall_on_assignmentCell hR hsep σ hx).2 label hne
    exact h (by simp [localizeSpinor, hχx])
  have hsector (label : Fin n → Option ι) :
      clusterOccupationThreshold m Y ν q * mass (localizeSpinor (χ label) ψ.val) ≤
        unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ label) ψ.val) -
        ∑ s, ∫ x, V x * ‖localizeSpinor (χ label) ψ.val s x‖ ^ 2 := by
    by_cases hne : ∃ s x, localizeSpinor (χ label) ψ.val s x ≠ 0
    · obtain ⟨s, x, hx⟩ := hne
      obtain ⟨σ, hσ, _, hl⟩ := hassigned label s x hx
      have hvSupp (s : Spins n) (x : Positions n)
          (hv : localizeSpinor (χ (some ∘ σ)) ψ.val s x ≠ 0) : x ∈ clusterAssignmentCell R c σ := by
        obtain ⟨τ, _, hx, ht⟩ := hassigned label s x (by rwa [hl])
        have he : τ = σ := funext fun i => Option.some.inj (congrFun (ht.symm.trans hl) i)
        rwa [he] at hx
      rw [hl]
      exact localizeSpinor_assignment_decoupled_ge m Y ν c hR hsep hY q ψ σ hσ hvSupp
    · have hz : localizeSpinor (χ label) ψ.val = 0 := by
        funext s x
        exact not_ne_iff.mp (fun h => hne ⟨s, x, h⟩)
      rw [hz]
      simp [unnormalizedFragmentEnergyForm, mass, kineticEnergy, electronKineticEnergy,
        electronRepulsionEnergy, fragmentElectronNuclearAttraction]
  have hVi (label : Fin n → Option ι) (s : Spins n) :
      Integrable (fun x => V x * ‖localizeSpinor (χ label) ψ.val s x‖ ^ 2) :=
    boundedPotential_mul_sq_integrable (localizeSpinor_smooth (hχ label) ψ.property.2 s)
      (clusterSectorCrossPotential_measurable m Y ν R c q)
      (clusterSectorCrossPotential_abs_le_four_radius m Y ν hR c q hsep hY)
  have h := Finset.sum_le_sum (s := Finset.univ) fun label _ => hsector label
  have herr : localizationKineticError χ ψ.val = 0 :=
    clusterOccupationLocalization_error_eq_zero hR hsep q ψ.val hψ
  rw [← Finset.mul_sum, localizeSpinor_mass χ hχ hpart ψ.val ψ.property.2,
    Finset.sum_sub_distrib, unnormalizedFragmentEnergyForm_ims m Y χ hχ hpart ψ.val ψ.property.2,
    herr, add_zero, localizeSpinor_weighted_potential_sum χ hpart ψ.val V hVi] at h
  exact h

end Isomerization
