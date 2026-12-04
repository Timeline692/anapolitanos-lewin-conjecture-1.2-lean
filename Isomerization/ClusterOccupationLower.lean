import Isomerization.ClusterDirichletDomain
import Isomerization.ClusterOccupationGeometry
import Isomerization.MultiClusterLower

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The isolated-fragment energy for a prescribed distribution of all electrons. -/
def clusterOccupationThreshold (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (q : ElectronAllocation ι n) : ℝ :=
  ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) (q.val a)

theorem electronProductPartition_multiBall_on_assignmentCell {R : ℝ} (hR : 0 < R)
    {c : ι → Spatial} (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (σ : Fin n → ι) {x : Positions n} (hx : x ∈ clusterAssignmentCell R c σ) :
    electronProductPartition (multiBallPartition R c) (Option.some ∘ σ) x = 1 ∧
      ∀ label ≠ Option.some ∘ σ, electronProductPartition (multiBallPartition R c) label x = 0 := by
  refine ⟨?_, fun label hlabel => ?_⟩
  · unfold electronProductPartition
    exact Finset.prod_eq_one fun i _ => (multiBallPartition_on_inner hR hsep (hx i).le).1
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hlabel
    unfold electronProductPartition
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((multiBallPartition_on_inner hR hsep (hx i).le).2 _ hi)

/-- All partition weights are locally constant on each assignment cell,
so a spinor supported in one occupation sector incurs zero IMS error. -/
theorem clusterOccupationLocalization_error_eq_zero {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) (ψ : Spinor n)
    (hψ : ∀ s x, ψ s x ≠ 0 → x ∈ clusterOccupationSector R c q) :
    localizationKineticError (electronProductPartition (multiBallPartition R c)) ψ = 0 := by
  classical
  let χ := electronProductPartition (multiBallPartition R c) (n := n)
  have hzero (s : Spins n) (i : Fin n) (x : Positions n) : localizationKineticErrorDensity χ ψ s i x = 0 := by
    by_cases hψx : ψ s x = 0
    · simp [localizationKineticErrorDensity, hψx]
    · obtain ⟨σ, _, hx⟩ := (mem_clusterOccupationSector R c q x).mp (hψ s x hψx)
      have hlocal (label : Fin n → Option ι) :
          χ label =ᶠ[𝓝 x] fun _ => if label = Option.some ∘ σ then 1 else 0 := by
        filter_upwards [(clusterAssignmentCell_isOpen R c σ).mem_nhds hx] with y hy
        have hw := electronProductPartition_multiBall_on_assignmentCell hR hsep σ hy
        by_cases hl : label = Option.some ∘ σ
        · rw [if_pos hl, hl]
          exact hw.1
        · exact (hw.2 label hl).trans (if_neg hl).symm
      have hD (label : Fin n → Option ι) (v : Positions n) : fderiv ℝ (χ label) x v = 0 := by
        rw [(hlocal label).fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]
      simp [localizationKineticErrorDensity, hD]
  change localizationKineticError χ ψ = _
  unfold localizationKineticError
  simp only [hzero, integral_zero, Finset.sum_const_zero]

theorem electronicRegionIndices_some_comp_card (σ : Fin n → ι) (a : ι) :
    (electronicRegionIndices (Option.some ∘ σ) a).card = (clusterAssignmentAllocation σ).val a := by
  classical
  rw [clusterAssignmentAllocation_apply]
  congr 1
  ext i
  simp [mem_electronicRegionIndices]

/-- A trial in a fixed occupation sector has at least its fragment threshold,
up to the attraction to nuclei in the other clusters. -/
theorem unnormalizedFragmentEnergyForm_ge_clusterOccupation (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) {B R : ℝ} (hR : 0 < R) (hBR : B < R)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ a, dist (Y.val a) (c (ν a)) ≤ B)
    (q : ElectronAllocation ι n) (ψ : FermionFormCore n)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) :
    (clusterOccupationThreshold m Y ν q - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) * mass ψ.val ≤
      unnormalizedFragmentEnergyForm m Y n ψ.val := by
  classical
  let χ := electronProductPartition (multiBallPartition R c) (n := n)
  let T := clusterOccupationThreshold m Y ν q
  let D := (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)
  have hχ (label : Fin n → Option ι) : ContDiff ℝ ∞ (χ label) :=
    electronProductPartition_smooth _ (multiBallPartition_smooth R c) label
  have hpart := electronProductPartition_square_sum (n := n) _ (multiBallPartition_square_sum hR hsep)
  have hsector (label : Fin n → Option ι) : (T - D) * mass (localizeSpinor (χ label) ψ.val) ≤
      unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ label) ψ.val) := by
    let v := localizeSpinor (χ label) ψ.val
    by_cases hnonzero : ∃ s x, v s x ≠ 0
    · obtain ⟨s, x, hv⟩ := hnonzero
      have hψx : ψ.val s x ≠ 0 := by
        intro hz
        exact hv (by simp [v, localizeSpinor, hz])
      obtain ⟨σ, hσ, hx⟩ := (mem_clusterOccupationSector R c q x).mp (hψ s x hψx)
      have hl : label = Option.some ∘ σ := by
        by_contra hn
        have hcut : χ label x = 0 := (electronProductPartition_multiBall_on_assignmentCell hR hsep σ hx).2 label hn
        exact hv (by simp [v, localizeSpinor, hcut])
      have hocc (a : ι) : (electronicRegionIndices label a).card = q.val a := by
        rw [hl, electronicRegionIndices_some_comp_card, hσ]
      have h := multiClusterSectorEnergy_ge m Y ν c hR hBR hsep hY ψ label
      dsimp only at h
      simp_rw [hocc] at h
      exact h
    · have hz : v = 0 := by
        funext s x
        exact not_ne_iff.mp (fun h => hnonzero ⟨s, x, h⟩)
      change (T - D) * mass v ≤ unnormalizedFragmentEnergyForm m Y n v
      rw [hz]
      simp [unnormalizedFragmentEnergyForm, mass, kineticEnergy, electronKineticEnergy,
        electronRepulsionEnergy, fragmentElectronNuclearAttraction]
  have h := Finset.sum_le_sum (s := Finset.univ) fun label _ => hsector label
  rw [← Finset.mul_sum, localizeSpinor_mass χ hχ hpart ψ.val ψ.property.2,
    unnormalizedFragmentEnergyForm_ims m Y χ hχ hpart ψ.val ψ.property.2] at h
  have herr : localizationKineticError χ ψ.val = 0 := clusterOccupationLocalization_error_eq_zero hR hsep q ψ.val hψ
  rwa [herr, add_zero] at h

theorem closedFragmentEnergyForm_ge_clusterOccupation (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) {B R : ℝ} (hR : 0 < R) (hBR : B < R)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ a, dist (Y.val a) (c (ν a)) ≤ B)
    (q : ElectronAllocation ι n) {u : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q)) :
    (clusterOccupationThreshold m Y ν q - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) * closedMass u ≤
      closedFragmentEnergyForm m Y n u := by
  change u ∈ (closedDirichletFormDomain (clusterOccupationSector R c q) : Set _) at hu
  rw [closedDirichletFormDomain_carrier] at hu
  exact closedFragmentEnergyForm_ge_on_coreClosure m Y _ _
    (fun ψ hψ => unnormalizedFragmentEnergyForm_ge_clusterOccupation m Y ν c hR hBR hsep hY q ψ hψ) hu

theorem closedDirichletGroundEnergy_ge_clusterOccupation (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) {B R : ℝ} (hR : 0 < R) (hBR : B < R)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ a, dist (Y.val a) (c (ν a)) ≤ B)
    (q : ElectronAllocation ι n) (hactive : (dirichletTrialEnergies m Y (clusterOccupationSector R c q)).Nonempty) :
    clusterOccupationThreshold m Y ν q - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) ≤
      closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) := by
  apply le_csInf hactive
  rintro _ ⟨u, hu, rfl⟩
  have h := closedFragmentEnergyForm_ge_clusterOccupation m Y ν c hR hBR hsep hY q hu.1
  rwa [hu.2, mul_one] at h

end Isomerization
