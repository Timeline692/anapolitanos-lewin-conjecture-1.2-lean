import Isomerization.MultiClusterDecoupledTransport
import Isomerization.MultiClusterFixedShapeBinding
import Isomerization.DirichletGroundState
import Isomerization.DirichletOccupationCutoff
import Isomerization.MultiClusterOccupationMonopoleExpectation

open MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- An arbitrary prescribed electron allocation has a labelled assignment. -/
theorem exists_clusterAssignmentAllocation_eq (q : ElectronAllocation ι n) :
    ∃ σ : Fin n → ι, clusterAssignmentAllocation σ = q := by
  classical
  let e : Fin n ≃ Σ a, Fin (q.val a) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sigma, q.property])
  let σ (i : Fin n) : ι := (e i).1
  refine ⟨σ, Subtype.ext (funext fun a => ?_)⟩
  rw [clusterAssignmentAllocation_apply, ← Fintype.card_subtype]
  let e₀ : {i : Fin n // σ i = a} ≃ {j : (Σ b, Fin (q.val b)) // j.1 = a} :=
    Equiv.subtypeEquiv e (fun _ => Iff.rfl)
  let e₁ : {j : (Σ b, Fin (q.val b)) // j.1 = a} ≃ Fin (q.val a) :=
    { toFun := fun j => j.property ▸ j.val.2
      invFun := fun i => ⟨⟨a, i⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨j, i⟩, h⟩
        change j = a at h
        subst j
        rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr (e₀.trans e₁)).trans (Fintype.card_fin _)

set_option maxHeartbeats 6500000 in
/-- Every near-optimal prescribed allocation admits a normalized
compactly supported trial at the isolated-fragment energy sum plus
exponentially small error in the decoupled form. The construction works
for charged fragments, including bound negative ions. -/
theorem uniform_exists_closedOccupation_trial_near_decoupled_on_compact [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ j, Configuration (nuclearFragment m ν j))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a C δ T : ℝ, 0 < a ∧ 0 ≤ C ∧ 0 < δ ∧ 1 ≤ T ∧
      ∀ t ≥ T, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => 16 * t ≤ dist (c j) (c k)) →
      ∀ q : ElectronAllocation ι n,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q n + δ →
      ∃ (hd : 0 < 8 * t) (hSep : Pairwise fun j k => 2 * (4 * t) + 8 * t ≤ dist (c j) (c k))
        (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ 4 * t),
      ∃ u ∈ closedDirichletFormDomain (clusterOccupationSector (4 * t) c q),
      closedMass u = 1 ∧
        (closedOccupationDecoupledPair m Y ν hd c q hSep hNuc (nuclearRepulsion m Y - 1) u u).re ≤
          (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) + C * Real.exp (-a * t) := by
  obtain ⟨a, L₀, R₀, t₀, C, δ, ha, _, _, ht₀, hC, hδ, hCut⟩ :=
    uniform_nearOptimalAllocation_dirichlet_cutoff_trial_on_compact m ν hn hnZ hK hne
  obtain ⟨B, hB, hNuclear⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  let T := max t₀ B
  refine ⟨a, C + 2, δ, T, ha, by linarith only [hC], hδ, ht₀.trans (le_max_left _ _), ?_⟩
  intro t ht Q hQ Y c hShape hSep q hNear
  have ht₀t : t₀ ≤ t := (le_max_left _ _).trans ht
  have htPos : 0 < t := zero_lt_one.trans_le (ht₀.trans ht₀t)
  have hB₄ : B ≤ 4 * t := by
    have h : B ≤ t := (le_max_right _ _).trans ht
    linarith only [h, htPos]
  let R := 4 * t
  have hR : 0 < R := by positivity
  have hFour : Pairwise fun j k => 4 * R ≤ dist (c j) (c k) := by
    simpa only [R, ← mul_assoc, show (4 : ℝ) * 4 = 16 by norm_num] using hSep
  have hSepForm : Pairwise fun j k => 2 * R + 8 * t ≤ dist (c j) (c k) := by
    intro j k hjk
    have h := hSep hjk
    dsimp only [R]
    linarith only [h]
  have hY (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ R :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c
      (fun j i => (hNuclear Q hQ j i).trans hB₄) hShape j)
  let ε := Real.exp (-a * t)
  have hε : 0 < ε := Real.exp_pos _
  obtain ⟨B₁, d₁, _, _, hTrial⟩ :=
    closedDirichletGroundEnergy_le_clusterOccupation_on_compact m ν n hK hε
  obtain ⟨L₁, _, hLayout⟩ := exists_labelled_fixedShape_layout m ν Q
  let U := max R₀ (max R (B₁ + 1))
  let D := ((n : ℝ) + (m.electrons : ℝ)) ^ (2 : ℕ)
  let g := D / ε + 1
  have hg : 0 < g := add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg _) hε.le) zero_lt_one
  let L := max L₁ (max L₀ (max (4 * U) (max (2 * B₁ + d₁) (2 * R + g))))
  obtain ⟨c₀, hc₀⟩ := exists_pairwise_separated_labelled_centres (ι := ι) L
  have hRemote (x : ℝ) (hx : x ≤ L) : Pairwise fun j k => x ≤ dist (c₀ j) (c₀ k) :=
    fun _ _ hjk => hx.trans (hc₀ hjk)
  have hD₀ : max (4 * U) (max (2 * B₁ + d₁) (2 * R + g)) ≤ L :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hA₀ : max (2 * B₁ + d₁) (2 * R + g) ≤ L := (le_max_right _ _).trans hD₀
  obtain ⟨Z, hZShape⟩ := hLayout c₀ (hRemote L₁ (le_max_left _ _))
  have hU : B₁ < U :=
    (lt_add_of_pos_right B₁ zero_lt_one).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hLowerRadius : R ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hZ (j : Fin m.nuclei) : dist (Z.val j) (c₀ (ν j)) ≤ R :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Z c₀
      (fun j i => (hNuclear Q hQ j i).trans hB₄) hZShape j)
  obtain ⟨hNonempty, hSource⟩ := hTrial Q hQ Z c₀ hZShape
    (hRemote (2 * B₁ + d₁) ((le_max_left _ _).trans hA₀)) U hU q
  have hBounded : Bornology.IsBounded (clusterOccupationSector U c₀ q) := by
    apply (multiClusterInteriorRegion_isBounded (n := n) U c₀).subset
    intro x hx
    obtain ⟨σ, _, hCell⟩ := (mem_clusterOccupationSector U c₀ q x).mp hx
    exact (mem_multiClusterInteriorRegion U c₀ x).mpr fun i => ⟨σ i, hCell i⟩
  obtain ⟨w, hw, hwMass, hwMin⟩ := exists_closedDirichlet_groundMinimizer m Z hBounded hNonempty
  have hFourU := hRemote (4 * U) ((le_max_left _ _).trans hD₀)
  obtain ⟨w', hw', hw'Mass, _, hw'Energy, _⟩ := hCut Q hQ Z c₀ hZShape
    (hRemote L₀ ((le_max_left _ _).trans (le_max_right _ _))) U (le_max_left _ _)
    hFourU q hNear w hw hwMass hwMin t ht₀t hLowerRadius
  have hc₀Four : Pairwise fun j k => 4 * R ≤ dist (c₀ j) (c₀ k) :=
    fun j k hjk => (mul_le_mul_of_nonneg_left hLowerRadius (by norm_num)).trans (hFourU hjk)
  have hSep₀ := hRemote (2 * R + g) ((le_max_right _ _).trans hA₀)
  have hCross := norm_closedOccupationCrossPair_apply_le m Z ν hg c₀ q hSep₀ hZ w' w'
  have hNorm : ‖formEmbedding n w'‖ * ‖formEmbedding n w'‖ = 1 := by
    rw [← pow_two, ← closedMass_eq_norm_sq_formEmbedding, hw'Mass]
  rw [mul_assoc, hNorm, mul_one] at hCross
  have hErr : D / (2 * g) ≤ ε := by
    have hg₀ : D / ε ≤ g := le_add_of_nonneg_right zero_le_one
    have hD : D ≤ g * ε := (div_le_iff₀ hε).mp hg₀
    apply (div_le_iff₀ (mul_pos (by norm_num) hg)).mpr
    nlinarith only [hD, mul_nonneg hg.le hε.le]
  have hQnorm : -(closedOccupationCrossPair m Z ν hg c₀ q hSep₀ hZ w' w').re ≤ ε := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hCross.trans ?_))
    exact hErr
  have hSourceDecoupled :
      (closedOccupationDecoupledPair m Z ν hg c₀ q hSep₀ hZ (nuclearRepulsion m Z - 1) w' w').re ≤
        (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) + (C + 2) * ε := by
    simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, Complex.sub_re]
    change closedFragmentEnergyForm m Z n w' -
      (closedOccupationCrossPair m Z ν hg c₀ q hSep₀ hZ w' w').re ≤ _
    change closedFragmentEnergyForm m Z n w' ≤
      closedDirichletGroundEnergy m Z (clusterOccupationSector U c₀ q) + C * ε at hw'Energy
    linarith only [hSource, hw'Energy, hQnorm, add_mul C 2 ε]
  have hRel (j : ι) : nuclearFragmentConfiguration m Y ν j =
      translate (nuclearFragment m ν j) (c j - c₀ j) (nuclearFragmentConfiguration m Z ν j) := by
    rw [hShape j, hZShape j]
    apply Subtype.ext
    funext i
    change (Q j).val i + c j = (Q j).val i + c₀ j + (c j - c₀ j)
    abel
  obtain ⟨σ, hσ⟩ := exists_clusterAssignmentAllocation_eq q
  let u : closedDirichletFormDomain (clusterOccupationSector R c q) :=
    rigidOccupationClosedTransport hR hc₀Four hFour q σ hσ ⟨w', hw'⟩
  have huMass : closedMass u.val = 1 :=
    (rigidOccupationClosedTransport_mass_and_kinetic hR hc₀Four hFour q σ hσ ⟨w', hw'⟩).1.trans hw'Mass
  have hTransport := rigidOccupationClosedTransport_decoupled_diag_eq hR hg (by positivity : 0 < 8 * t)
    hc₀Four hFour hSep₀ hSepForm q σ hσ m ν Z Y hRel hZ hY ⟨w', hw'⟩
  exact ⟨by positivity, hSepForm, hY, u.val, u.property, huMass, hTransport.le.trans hSourceDecoupled⟩

end Isomerization
