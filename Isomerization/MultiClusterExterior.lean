import Isomerization.DissociationLimit

open Set Metric MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- At least one electron is at distance at least `2R` from every cluster center. -/
def multiClusterExteriorRegion (R : ℝ) (c : ι → Spatial) : Set (Positions n) :=
  {x | ∃ i, ∀ a, 2 * R ≤ dist (x i) (c a)}

theorem measurableSet_multiClusterExteriorRegion (R : ℝ) (c : ι → Spatial) :
    MeasurableSet (multiClusterExteriorRegion (n := n) R c) := by
  have h : multiClusterExteriorRegion (n := n) R c =
      ⋃ i : Fin n, ⋂ a : ι, {x : Positions n | 2 * R ≤ dist (x i) (c a)} := by
    ext x
    simp [multiClusterExteriorRegion]
  rw [h]
  exact MeasurableSet.iUnion (fun i => MeasurableSet.iInter (fun a =>
    (isClosed_le continuous_const ((continuous_apply i).dist continuous_const)).measurableSet))

/-- The physical mass outside the enclosing product of the cluster balls. -/
def multiClusterExteriorMass (R : ℝ) (c : ι → Spatial) (ψ : Spinor n) : ℝ :=
  ∑ s, ∫ x in multiClusterExteriorRegion R c, ‖ψ s x‖ ^ 2

private def exteriorLabelIndices (n : ℕ) (ι : Type*) [Fintype ι] : Finset (Fin n → Option ι) := by
  classical
  exact Finset.univ.filter (fun label => ∃ i, label i = none)

@[simp] private theorem mem_exteriorLabelIndices (label : Fin n → Option ι) :
    label ∈ exteriorLabelIndices n ι ↔ ∃ i, label i = none := by
  classical
  simp [exteriorLabelIndices]

/-- Mass of the IMS sectors with at least one electron assigned to the exterior. -/
def multiClusterExteriorPartitionMass (R : ℝ) (c : ι → Spatial) (ψ : Spinor n) : ℝ :=
  ∑ label ∈ exteriorLabelIndices n ι,
    mass (localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ)

private theorem sum_electronicRegion_card_eq [DecidableEq ι] (label : Fin n → Option ι) :
    (∑ a, (electronicRegionIndices label a).card) = (Finset.univ.filter (fun i => label i ≠ none)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, electronicRegionIndices, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases h : label i with
  | none => simp
  | some a =>
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

private theorem sum_electronicRegion_card_le (label : Fin n → Option ι) :
    (∑ a, (electronicRegionIndices label a).card) ≤ n := by
  classical
  rw [sum_electronicRegion_card_eq]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card (Finset.subset_univ (Finset.univ.filter (fun i => label i ≠ none)))

private theorem sum_electronicRegion_card_lt (label : Fin n → Option ι)
    (h : ∃ i, label i = none) : (∑ a, (electronicRegionIndices label a).card) < n := by
  classical
  obtain ⟨i, hi⟩ := h
  rw [sum_electronicRegion_card_eq]
  have hs : Finset.univ.filter (fun j => label j ≠ none) ⊂ (Finset.univ : Finset (Fin n)) := by
    rw [Finset.ssubset_univ_iff]
    intro he
    have hi' : i ∈ Finset.univ.filter (fun j => label j ≠ none) := he.symm ▸ Finset.mem_univ i
    exact (Finset.mem_filter.mp hi').2 hi
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hs

private theorem multiClusterExterior_nonExteriorLabel_zero {R : ℝ} (hR : 0 < R) (c : ι → Spatial)
    (label : Fin n → Option ι) (hlabel : label ∉ exteriorLabelIndices n ι)
    (ψ : Spinor n) (s : Spins n) (x : Positions n) (hx : x ∈ multiClusterExteriorRegion R c) :
    localizeSpinor (electronProductPartition (multiBallPartition R c) label) ψ s x = 0 := by
  classical
  obtain ⟨i, hi⟩ := hx
  have hcut : multiBallPartition R c (label i) (x i) = 0 := by
    cases hp : label i with
    | none => exact False.elim (hlabel (mem_exteriorLabelIndices label |>.mpr ⟨i, hp⟩))
    | some a =>
        by_contra hn
        have hball := multiBallPartition_inside_support hR c a hn
        exact (not_lt_of_ge (hi a)) (mem_ball.mp hball)
  unfold localizeSpinor electronProductPartition
  rw [← Finset.mul_prod_erase Finset.univ (fun j => multiBallPartition R c (label j) (x j))
    (Finset.mem_univ i), hcut, zero_mul, zero_smul]

private theorem multiClusterExteriorPartitionMass_le_mass {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise (fun a b => 4 * R ≤ dist (c a) (c b))) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    multiClusterExteriorPartitionMass R c ψ ≤ mass ψ := by
  let χ := electronProductPartition (multiBallPartition R c) (n := n)
  have hχ (label : Fin n → Option ι) : ContDiff ℝ ∞ (χ label) :=
    electronProductPartition_smooth _ (multiBallPartition_smooth R c) label
  have hpart := electronProductPartition_square_sum (n := n) _ (multiBallPartition_square_sum hR hsep)
  rw [← localizeSpinor_mass χ hχ hpart ψ hψ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
    Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)))

/-- Outside all the cluster balls, all the mass is in exterior IMS sectors. -/
theorem multiClusterExteriorMass_le_partitionMass {R : ℝ} (hR : 0 < R) {c : ι → Spatial}
    (hsep : Pairwise (fun a b => 4 * R ≤ dist (c a) (c b))) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    multiClusterExteriorMass R c ψ ≤ multiClusterExteriorPartitionMass R c ψ := by
  classical
  let S : Set (Positions n) := multiClusterExteriorRegion R c
  let χ := electronProductPartition (multiBallPartition R c) (n := n)
  let T := exteriorLabelIndices n ι
  have hS : MeasurableSet S := measurableSet_multiClusterExteriorRegion R c
  have hχ (label : Fin n → Option ι) : ContDiff ℝ ∞ (χ label) :=
    electronProductPartition_smooth _ (multiBallPartition_smooth R c) label
  have hpart := electronProductPartition_square_sum (n := n) _ (multiBallPartition_square_sum hR hsep)
  have hloc (a : Fin n → Option ι) (s : Spins n) :
      Integrable (fun x => ‖localizeSpinor (χ a) ψ s x‖ ^ 2) :=
    continuous_compact_mass_integrable ((localizeSpinor_smooth (hχ a) hψ s).1.continuous)
      (localizeSpinor_smooth (hχ a) hψ s).2
  have hpoint (s : Spins n) (x : Positions n) :
      S.indicator (fun y => ‖ψ s y‖ ^ 2) x ≤ ∑ a ∈ T, ‖localizeSpinor (χ a) ψ s x‖ ^ 2 := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, ← localizeSpinor_norm_sq_sum χ hpart ψ s x]
      apply Eq.le (Finset.sum_subset (Finset.subset_univ T) (fun a _ ha => ?_)).symm
      rw [multiClusterExterior_nonExteriorLabel_zero hR c a ha ψ s x hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  change (∑ s, ∫ x in S, ‖ψ s x‖ ^ 2) ≤ ∑ a ∈ T, mass (localizeSpinor (χ a) ψ)
  calc
    _ = ∑ s, ∫ x, S.indicator (fun y => ‖ψ s y‖ ^ 2) x := by simp_rw [integral_indicator hS]
    _ ≤ ∑ s, ∫ x, ∑ a ∈ T, ‖localizeSpinor (χ a) ψ s x‖ ^ 2 :=
      Finset.sum_le_sum (fun s _ => integral_mono
        ((continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2).indicator hS)
        (integrable_finset_sum T (fun a _ => hloc a s)) (hpoint s))
    _ = ∑ s, ∑ a ∈ T, ∫ x, ‖localizeSpinor (χ a) ψ s x‖ ^ 2 :=
      Finset.sum_congr rfl (fun s _ => integral_finset_sum T (fun a _ => hloc a s))
    _ = _ := Finset.sum_comm

/-- The all-electron threshold controls all sectors, with the higher
one-electron-removal threshold controlling the exterior sector mass. -/
theorem multiClusterExterior_form_lower [Nonempty ι] (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (c : ι → Spatial) {B R : ℝ},
      0 < R → B < R → (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      (∀ a, dist (Y.val a) (c (ν a)) ≤ B) → ∀ ψ : FermionFormCore n,
      let T := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) n
      let Tprev := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) (n - 1)
      (T - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) - (n : ℝ) * (C / R ^ 2)) * mass ψ.val +
        (Tprev - T) * multiClusterExteriorPartitionMass R c ψ.val ≤
        unnormalizedFragmentEnergyForm m Y n ψ.val := by
  classical
  obtain ⟨C, hC, herr⟩ := multiBallLocalization_error_le (ι := ι) (n := n)
  refine ⟨C, hC, fun Y c {B R} hR hBR hsep hY ψ => ?_⟩
  let T := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) n
  let Tprev := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) (n - 1)
  let D := (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹)
  let S := exteriorLabelIndices n ι
  let χ := electronProductPartition (multiBallPartition R c) (n := n)
  let v (label : Fin n → Option ι) := localizeSpinor (χ label) ψ.val
  have hχ (label : Fin n → Option ι) : ContDiff ℝ ∞ (χ label) :=
    electronProductPartition_smooth _ (multiBallPartition_smooth R c) label
  have hpart := electronProductPartition_square_sum (n := n) _ (multiBallPartition_square_sum hR hsep)
  have hmass : (∑ label, mass (v label)) = mass ψ.val := localizeSpinor_mass χ hχ hpart ψ.val ψ.property.2
  have hsector (label : Fin n → Option ι) :
      ((if label ∈ S then Tprev else T) - D) * mass (v label) ≤
        unnormalizedFragmentEnergyForm m Y n (v label) := by
    let occ (a : ι) := (electronicRegionIndices label a).card
    let E (a : ι) (k : ℕ) := fragmentGroundEnergy (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a) k
    have hAnti (a : ι) := fragmentGroundEnergy_antitone (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
    have hbound : (if label ∈ S then Tprev else T) ≤ ∑ a, E a (occ a) := by
      by_cases hlabel : label ∈ S
      · rw [if_pos hlabel]
        have hcount := sum_electronicRegion_card_lt label (mem_exteriorLabelIndices label |>.mp hlabel)
        exact dissociationThreshold_le_underfull_allocation E hAnti occ (Nat.le_sub_one_of_lt hcount)
      · rw [if_neg hlabel]
        exact dissociationThreshold_le_underfull_allocation E hAnti occ (sum_electronicRegion_card_le label)
    have hv : 0 ≤ mass (v label) := Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_right hbound D) hv).trans
      (multiClusterSectorEnergy_ge m Y ν c hR hBR hsep hY ψ label)
  have hsplit : (∑ label, ((if label ∈ S then Tprev else T) - D) * mass (v label)) =
      (T - D) * mass ψ.val + (Tprev - T) * multiClusterExteriorPartitionMass R c ψ.val := by
    have hfilter : Finset.univ.filter (fun label => label ∈ S) = S := by ext label; simp
    calc
      _ = ∑ label, ((T - D) * mass (v label) +
          if label ∈ S then (Tprev - T) * mass (v label) else 0) := by
        refine Finset.sum_congr rfl (fun label _ => ?_)
        by_cases hlabel : label ∈ S
        · simp only [if_pos hlabel]
          ring
        · simp [hlabel]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, ← Finset.sum_filter, hfilter, ← Finset.mul_sum]
        rfl
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun label _ => hsector label)
  rw [hsplit, unnormalizedFragmentEnergyForm_ims m Y χ hχ hpart ψ.val ψ.property.2] at hsum
  have herror := herr hR c hsep ψ.val ψ.property.2
  change (T - D - (n : ℝ) * (C / R ^ 2)) * mass ψ.val +
    (Tprev - T) * multiClusterExteriorPartitionMass R c ψ.val ≤ unnormalizedFragmentEnergyForm m Y n ψ.val
  linarith only [hsum, herror]

/-- For a wavefunction supported in the exterior region, the lower
Coulomb form threshold is the one-electron-removal allocation threshold. -/
theorem unnormalizedFragmentEnergyForm_ge_clusterExterior [Nonempty ι] (m : Molecule)
    (ν : Fin m.nuclei → ι) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (c : ι → Spatial) {B R : ℝ},
      0 < R → B < R → (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      (∀ a, dist (Y.val a) (c (ν a)) ≤ B) → ∀ ψ : FermionFormCore n,
      (∀ s x, ψ.val s x ≠ 0 → x ∈ multiClusterExteriorRegion R c) →
      (fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) (n - 1) -
        (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) - (n : ℝ) * (C / R ^ 2)) * mass ψ.val ≤
        unnormalizedFragmentEnergyForm m Y n ψ.val := by
  obtain ⟨C, hC, hbound⟩ := multiClusterExterior_form_lower m ν n
  refine ⟨C, hC, fun Y c {B R} hR hBR hsep hY ψ hsupport => ?_⟩
  have hmass : multiClusterExteriorMass R c ψ.val = mass ψ.val := by
    refine Finset.sum_congr rfl (fun s _ => setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_))
    have hz : ψ.val s x = 0 := by
      by_contra hn
      exact hx (hsupport s x hn)
    simp [hz]
  have hext : multiClusterExteriorPartitionMass R c ψ.val = mass ψ.val := by
    refine le_antisymm (multiClusterExteriorPartitionMass_le_mass hR hsep ψ.val ψ.property.2) ?_
    rw [← hmass]
    exact multiClusterExteriorMass_le_partitionMass hR hsep ψ.val ψ.property.2
  have h := hbound Y c hR hBR hsep hY ψ
  dsimp only at h
  rw [hext] at h
  linarith only [h]

/-- A positive adjacent allocation gap controls the physical mass of a
normalized trial in the exterior region. -/
theorem fragmentEnergyForm_exteriorMass_bound [Nonempty ι] (m : Molecule)
    (ν : Fin m.nuclei → ι) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (c : ι → Spatial) {B R : ℝ},
      0 < R → B < R → (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      (∀ a, dist (Y.val a) (c (ν a)) ≤ B) → ∀ (ψ : Spinor n), testState ψ →
      let T := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) n
      let Tprev := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) (n - 1)
      T ≤ Tprev → (Tprev - T) * multiClusterExteriorMass R c ψ ≤
        fragmentEnergyForm m Y n ψ - T + (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) + (n : ℝ) * (C / R ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := multiClusterExterior_form_lower m ν n
  refine ⟨C, hC, fun Y c {B R} hR hBR hsep hY ψ hψ => ?_⟩
  let T := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) n
  let Tprev := fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) (n - 1)
  change T ≤ Tprev → _
  intro hgap
  let φ : FermionFormCore n := ⟨ψ, hψ.1, hψ.2.1⟩
  have h := hbound Y c hR hBR hsep hY φ
  change (T - (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) - (n : ℝ) * (C / R ^ 2)) * mass ψ +
     (Tprev - T) * multiClusterExteriorPartitionMass R c ψ ≤ unnormalizedFragmentEnergyForm m Y n ψ at h
  rw [hψ.2.2, mul_one, unnormalizedFragmentEnergyForm_of_testState m Y hψ] at h
  have ht := mul_le_mul_of_nonneg_left (multiClusterExteriorMass_le_partitionMass hR hsep ψ hψ.2.1)
    (sub_nonneg.mpr hgap)
  linarith only [h, ht]

/-- At sufficiently separated centers on compact internal shapes, a fixed
exterior region has a uniform form gap above the full-molecule ground energy. -/
theorem multiClusterExterior_uniform_form_gap_on_compact [Nonempty ι] (m : Molecule)
    (ν : Fin m.nuclei → ι) {n : ℕ} (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ g R L : ℝ, 0 < g ∧ 0 < R ∧ 4 * R ≤ L ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
      (Pairwise fun a b => L ≤ dist (c a) (c b)) → ∀ ψ : FermionFormCore n,
      (∀ s x, ψ.val s x ≠ 0 → x ∈ multiClusterExteriorRegion R c) →
      (fragmentGroundEnergy m Y n + g) * mass ψ.val ≤ unnormalizedFragmentEnergyForm m Y n ψ.val := by
  have hn' : n - 1 < ∑ a, (nuclearFragment m ν a).electrons := by
    rw [sum_nuclearFragment_electrons]
    omega
  obtain ⟨δ, hδ, hgap⟩ := fragmentThreshold_uniform_gap (nuclearFragment m ν) hK hne hn'
  let ε := δ / 4
  have hε : 0 < ε := div_pos hδ (by norm_num)
  obtain ⟨B, hB, hN⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  obtain ⟨C, hC, hExt⟩ := unnormalizedFragmentEnergyForm_ge_clusterExterior m ν n
  obtain ⟨L₀, _, hUpper⟩ := fragmentGroundEnergy_le_clusterThreshold_on_compact m ν n hK hε
  obtain ⟨R, hR, hBR, hErr⟩ := exists_clusterLocalization_radius n m.electrons hB hC hε
  let L := max L₀ (4 * R)
  refine ⟨δ / 2, R, L, half_pos hδ, hR, le_max_right _ _, ?_⟩
  intro Q hQ Y c hY hsep ψ hsupp
  have hshape (j : ℕ) : fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) j =
      fragmentThreshold (nuclearFragment m ν) Q j := by
    rw [funext hY, fragmentThreshold_translate]
  have hρ : Pairwise (fun a b => 4 * R ≤ dist (c a) (c b)) :=
    fun _ _ hab => (le_max_right L₀ (4 * R)).trans (hsep hab)
  have hU := hUpper Q hQ Y c hY (fun _ _ hab => (le_max_left L₀ (4 * R)).trans (hsep hab))
  have hLower := hExt Y c hR hBR hρ (fun j => mem_closedBall.mp
    (nuclei_mem_translated_cluster_balls m ν Q Y c (hN Q hQ) hY j)) ψ hsupp
  rw [hshape (n - 1)] at hLower
  have hg := hgap Q hQ
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hg
  have hCoeff : fragmentGroundEnergy m Y n + δ / 2 ≤
      fragmentThreshold (nuclearFragment m ν) Q (n - 1) -
      (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) - (n : ℝ) * (C / R ^ 2) := by
    dsimp only [ε] at hU hErr
    linarith only [hU, hErr, hg]
  have hMass : 0 ≤ mass ψ.val := Finset.sum_nonneg (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right hCoeff hMass).trans hLower

end Isomerization
