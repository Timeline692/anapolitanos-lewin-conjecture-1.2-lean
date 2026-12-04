import Isomerization.AllocationRelaxation
import Isomerization.Dissociation
import Isomerization.FragmentMonotonicity
import Isomerization.MultiBallPartition
import Isomerization.MultiClusterPotential
import Isomerization.RestrictedClusterEnergy

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem multiBallLocalization_factor_ne_zero {R : ℝ} (c : ι → Spatial)
    (label : Fin n → Option ι) (ψ : Spinor n) (s : Spins n) (x : Positions n)
    (hx : localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ s x ≠ 0)
    (i : Fin n) : multiBallPartition R c (label i) (x i) ≠ 0 := by
  intro hi
  apply hx
  unfold localizeSpinor electronProductPartition
  rw [← Finset.mul_prod_erase Finset.univ (fun j => multiBallPartition R c (label j) (x j))
    (Finset.mem_univ i), hi, zero_mul, zero_smul]

theorem multiBallLocalization_error_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ (c : ι → Spatial),
      (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) → ∀ (ψ : Spinor n),
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      localizationKineticError (electronProductPartition (multiBallPartition R c)) ψ ≤
        (n : ℝ) * (C / R ^ 2) * mass ψ := by
  obtain ⟨C, hC, hgrad⟩ := multiBallPartition_gradient_square_sum_le (ι := ι)
  refine ⟨C, hC, fun {R} hR c hsep ψ hψ => ?_⟩
  apply localizationKineticError_le _
    (fun label => electronProductPartition_smooth _ (multiBallPartition_smooth R c) label) ψ hψ
  intro x
  simp_rw [electronProductPartition_derivative_square_sum _
    (fun b => (multiBallPartition_smooth R c b).differentiable (by simp))
    (multiBallPartition_square_sum hR hsep)]
  calc
    _ ≤ ∑ _i : Fin n, C / R ^ 2 := Finset.sum_le_sum fun i _ => hgrad hR c (x i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- One localized sector has at least the sum of its assigned fragment energies,
up to the nuclear attraction to electrons outside the assigned regions. -/
theorem multiClusterSectorEnergy_ge (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (c : ι → Spatial) {B R : ℝ} (hR : 0 < R) (hBR : B < R)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ a, dist (Y.val a) (c (ν a)) ≤ B)
    (ψ : FermionFormCore n) (label : Fin n → Option ι) :
    let v := localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ.val
    ((∑ a, fragmentGroundEnergy (nuclearFragment m ν a)
        (nuclearFragmentConfiguration m Y ν a) (electronicRegionIndices label a).card) -
      (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)) * mass v ≤
      unnormalizedFragmentEnergyForm m Y n v := by
  let v := localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ.val
  let S (a : ι) := electronicRegionIndices label a
  let ma (a : ι) := nuclearFragment m ν a
  let Ya (a : ι) := nuclearFragmentConfiguration m Y ν a
  let E (a : ι) := fragmentGroundEnergy (ma a) (Ya a) (S a).card
  let G (a : ι) := restrictedFragmentFormDensity (ma a) (Ya a) (S a) v
  let D : ℝ := (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)
  have hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s) := localizeSpinor_smooth
    (electronProductPartition_smooth _ (multiBallPartition_smooth R c) label) ψ.property.2
  have hForm (a : ι) : E a * mass v ≤ ∑ s, ∫ x, G a s x := by
    apply restrictedFragmentEnergy_ge (ma a) (Ya a) (S a) v hv
    intro t y
    have hlabel (i j : Fin n) (hi : i ∈ S a) (hj : j ∈ S a) : label i = label j :=
      ((mem_electronicRegionIndices label a i).mp hi).trans
        ((mem_electronicRegionIndices label a j).mp hj).symm
    exact (sliceClusterSpinor_localized_mem_core (S a) (multiBallPartition R c)
      (multiBallPartition_smooth R c) label hlabel ψ t y).1
  have hGi (a : ι) (s : Spins n) : Integrable (G a s) :=
    restrictedFragmentFormDensity_integrable (ma a) (Ya a) (S a) v hv s
  have hpoint (s : Spins n) (x : Positions n) :
      (∑ a, G a s x) - D * ‖v s x‖ ^ 2 ≤ fragmentFormDensity m Y v s x := by
    let T (i : Fin n) := ∑ j : Fin 3, ‖fderiv ℝ (v s) x (coordinateDirection i j)‖ ^ 2
    have hT : (∑ a, ∑ i ∈ S a, T i) ≤ ∑ i, T i :=
      sum_electronicRegion_le label T (fun i => Finset.sum_nonneg fun j _ => sq_nonneg _)
    by_cases hx : v s x = 0
    · simpa [G, restrictedFragmentFormDensity, fragmentFormDensity, hx, T] using hT
    have hnear (i : Fin n) (a : ι) (hi : label i = some a) : dist (x i) (c a) ≤ 2 * R := by
      have hcut := multiBallLocalization_factor_ne_zero c label ψ.val s x hx i
      rw [hi] at hcut
      exact (Metric.mem_ball.mp (multiBallPartition_inside_support hR c a hcut)).le
    have hfar (i : Fin n) (hi : label i = none) (a : ι) : R ≤ dist (x i) (c a) := by
      have hcut := multiBallLocalization_factor_ne_zero c label ψ.val s x hx i
      rw [hi] at hcut
      exact (multiBallPartition_exterior_support hR c hcut a).le
    have hP : (∑ a, restrictedElectronicPotential (ma a) (Ya a) (S a) x) - D ≤
        fragmentElectronicPotential m Y x := by
      simpa only [ma, Ya, S, D, div_eq_mul_inv, mul_assoc] using
        fragmentElectronicPotential_ge_nuclearFragments m Y ν label c x hR.le hBR hY hnear hfar
          (fun _ _ hab => hsep hab)
    have hN : (∑ a, nuclearRepulsion (ma a) (Ya a)) ≤ nuclearRepulsion m Y :=
      sum_nuclearFragment_nuclearRepulsion_le m Y ν
    simp only [G, restrictedFragmentFormDensity, fragmentFormDensity, Finset.sum_add_distrib,
      ← Finset.sum_mul, add_sub_assoc, ← sub_mul]
    exact add_le_add hT (mul_le_mul_of_nonneg_right (add_le_add hN hP) (sq_nonneg _))
  change ((∑ a, E a) - D) * mass v ≤ unnormalizedFragmentEnergyForm m Y n v
  calc
    _ ≤ (∑ a, ∑ s, ∫ x, G a s x) - D * mass v := by
      rw [sub_mul, Finset.sum_mul]
      exact sub_le_sub_right (Finset.sum_le_sum fun a _ => hForm a) _
    _ = ∑ s, ∫ x, (∑ a, G a s x) - D * ‖v s x‖ ^ 2 := by
      unfold mass
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_finset_sum _ (fun a _ => hGi a s), ← integral_const_mul,
        ← integral_sub (integrable_finset_sum _ (fun a _ => hGi a s))
          ((continuous_compact_mass_integrable (hv s).1.continuous (hv s).2).const_mul D)]
    _ ≤ _ := by
      rw [unnormalizedFragmentEnergyForm_eq_integral_density m Y v hv]
      refine Finset.sum_le_sum fun s _ => integral_mono ?_ (fragmentFormDensity_integrable m Y v hv s) (hpoint s)
      exact (integrable_finset_sum _ (fun a _ => hGi a s)).sub
        ((continuous_compact_mass_integrable (hv s).1.continuous (hv s).2).const_mul D)

/-- The many-fragment dissociation threshold gives a quantitative lower
bound on the true variational energy at sufficiently separated centers. -/
theorem fragmentGroundEnergy_ge_clusterThreshold [Nonempty ι] (m : Molecule)
    (ν : Fin m.nuclei → ι) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (c : ι → Spatial) {B R : ℝ},
      0 < R → B < R → (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      (∀ a, dist (Y.val a) (c (ν a)) ≤ B) →
      fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) n -
          (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) - (n : ℝ) * (C / R ^ 2) ≤
        fragmentGroundEnergy m Y n := by
  obtain ⟨C, hC, herr⟩ := multiBallLocalization_error_le (ι := ι) (n := n)
  refine ⟨C, hC, fun Y c {B R} hR hBR hsep hY => ?_⟩
  apply le_csInf (fragmentTrialEnergies_nonempty m Y n)
  rintro _ ⟨ψ, hψ, rfl⟩
  let φ : FermionFormCore n := ⟨ψ, hψ.1, hψ.2.1⟩
  let χ := electronProductPartition (multiBallPartition R c) (n := n)
  let T := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) n
  let D := (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)
  have hχ (a : Fin n → Option ι) : ContDiff ℝ ∞ (χ a) :=
    electronProductPartition_smooth _ (multiBallPartition_smooth R c) a
  have hpart := electronProductPartition_square_sum (n := n) _ (multiBallPartition_square_sum hR hsep)
  have hsector (label : Fin n → Option ι) : (T - D) * mass (localizeSpinor (χ label) ψ) ≤
      unnormalizedFragmentEnergyForm m Y n (localizeSpinor (χ label) ψ) := by
    let v := localizeSpinor (χ label) ψ
    let occ (a : ι) := (electronicRegionIndices label a).card
    let E (a : ι) (k : ℕ) := fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) k
    have hcount : (∑ a, occ a) ≤ n := by
      have hh := sum_electronicRegion_le label (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      have hh' : ((∑ a, occ a : ℕ) : ℝ) ≤ n := by
        simpa only [occ, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
          Fintype.card_fin, Nat.cast_sum] using hh
      exact_mod_cast hh'
    have hE : T ≤ ∑ a, E a (occ a) :=
      dissociationThreshold_le_underfull_allocation E
        (fun a => fragmentGroundEnergy_antitone (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a))
        occ hcount
    have hv : 0 ≤ mass v := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hE D) hv).trans
      (multiClusterSectorEnergy_ge m Y ν c hR hBR hsep hY φ label)
  have hsum : T - D ≤ fragmentEnergyForm m Y n ψ + localizationKineticError χ ψ := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun label _ => hsector label
    rw [← Finset.mul_sum, localizeSpinor_mass χ hχ hpart ψ hψ.2.1, hψ.2.2, mul_one,
      unnormalizedFragmentEnergyForm_ims m Y χ hχ hpart ψ hψ.2.1,
      unnormalizedFragmentEnergyForm_of_testState m Y hψ] at h
    exact h
  have herror := herr hR c hsep ψ hψ.2.1
  rw [hψ.2.2, mul_one] at herror
  change T - D - _ ≤ fragmentEnergyForm m Y n ψ
  linarith only [hsum, herror]

end Isomerization
