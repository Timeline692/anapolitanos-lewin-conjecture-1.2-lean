import Isomerization.DirichletNearOptimalAllocationExteriorTail
import Isomerization.PhysicalLabelledForceOverlap

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- A sector configuration outside the exterior tail lies in the smaller
closed sector with the same electron allocation. -/
theorem mem_clusterOccupationClosedSector_of_not_mem_exterior
    {L R : ℝ} (hR : 0 < R) (hLR : L ≤ R) (c : ι → Spatial)
    (hSep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) {x : Positions n}
    (hx : x ∈ clusterOccupationSector R c q) (hNear : x ∉ multiClusterExteriorRegion (L / 2) c) :
    x ∈ clusterOccupationClosedSector L c q := by
  classical
  obtain ⟨η, hη, hCell⟩ := (mem_clusterOccupationSector R c q x).mp hx
  refine (mem_clusterOccupationClosedSector L c q x).mpr ⟨η, hη, fun i => ?_⟩
  have hCover : ∃ j, dist (x i) (c j) < L := by
    by_contra! h
    exact hNear ⟨i, fun j => by linarith only [h j]⟩
  obtain ⟨j, hj⟩ := hCover
  have hjη : j = η i := by
    by_contra hne
    have hTriangle := dist_triangle (c j) (x i) (c (η i))
    rw [dist_comm (c j) (x i)] at hTriangle
    linarith only [hTriangle, hj, hCell i, hSep hne, hLR, hR]
  simpa only [hjη] using hj.le

private theorem exists_label_eq_of_clusterAssignmentAllocation_pos
    (η : Fin n → ι) {q : ElectronAllocation ι n} (hη : clusterAssignmentAllocation η = q)
    (a : ι) (ha : 0 < q.val a) : ∃ i, η i = a := by
  classical
  rw [← hη, clusterAssignmentAllocation_apply] at ha
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ha
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private theorem closedMassOn_eq_zero_of_disjoint_sector
    {A Ω : Set (Positions n)} (hA : MeasurableSet A) (hΩ : MeasurableSet Ω)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain Ω) (hDis : Disjoint A Ω) :
    closedMassOn A u = 0 := by
  unfold closedMassOn
  refine Finset.sum_eq_zero fun s _ => ?_
  have hZero := (ae_restrict_iff' hΩ.compl).mp (closedDirichletFormDomain_massEntry_ae_zero hΩ hu s)
  rw [← integral_indicator hA]
  calc
    _ = ∫ _ : Positions n, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [hZero] with x hx
      by_cases he : x ∈ A
      · rw [indicator_of_mem he, hx (Set.disjoint_left.mp hDis he)]
        norm_num
      · exact indicator_of_notMem he _
    _ = 0 := by simp

/-- If either named cluster is occupied in the fixed allocation, its
inner occupied region loses at most the exterior tail of the state. -/
theorem closedMass_sub_exterior_le_labelledOccupiedRegion_of_sector
    {L R : ℝ} (hR : 0 < R) (hLR : L ≤ R) (c : ι → Spatial)
    (hSep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) (a b : ι) (hq : 0 < q.val a ∨ 0 < q.val b)
    (u : sobolevGraphClosure n) (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q)) :
    closedMass u - closedMassOn (multiClusterExteriorRegion (L / 2) c) u ≤
      closedMassOn (labelledOccupiedRegion L c a b) u := by
  let Ω := clusterOccupationSector R c q
  let O := labelledOccupiedRegion (n := n) L c a b
  let E := multiClusterExteriorRegion (n := n) (L / 2) c
  have hΩ : MeasurableSet Ω := (clusterOccupationSector_isOpen R c q).measurableSet
  have hO : MeasurableSet O := measurableSet_labelledOccupiedRegion L c a b
  have hE : MeasurableSet E := measurableSet_multiClusterExteriorRegion (L / 2) c
  have hCover (x : Positions n) (hx : x ∈ Ω) (he : x ∉ E) : x ∈ O := by
    obtain ⟨η, hη, hCell⟩ := (mem_clusterOccupationClosedSector L c q x).mp
      (mem_clusterOccupationClosedSector_of_not_mem_exterior hR hLR c hSep q hx he)
    rcases hq with ha | hb
    · obtain ⟨i, hi⟩ := exists_label_eq_of_clusterAssignmentAllocation_pos η hη a ha
      exact ⟨i, Or.inl (hi ▸ hCell i)⟩
    · obtain ⟨i, hi⟩ := exists_label_eq_of_clusterAssignmentAllocation_pos η hη b hb
      exact ⟨i, Or.inr (hi ▸ hCell i)⟩
  change closedMass u - closedMassOn E u ≤ closedMassOn O u
  rw [closedMass_eq_integral, closedMassOn, closedMassOn, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  let ρ (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  have hρ : Integrable ρ := spinorL2_integrable_norm_sq (u.val (s, none))
  have hTail : (∫ x in Oᶜ, ρ x) ≤ ∫ x in E, ρ x := by
    rw [← integral_indicator hO.compl, ← integral_indicator hE]
    apply integral_mono_ae (hρ.indicator hO.compl) (hρ.indicator hE)
    have hZero := (ae_restrict_iff' hΩ.compl).mp (closedDirichletFormDomain_massEntry_ae_zero hΩ hu s)
    filter_upwards [hZero] with x hx
    by_cases ho : x ∈ Oᶜ
    · by_cases he : x ∈ E
      · rw [indicator_of_mem ho, indicator_of_mem he]
      · have hOut : x ∈ Ωᶜ := fun h => ho (hCover x h he)
        change (Oᶜ).indicator ρ x ≤ E.indicator ρ x
        rw [indicator_of_mem ho, indicator_of_notMem he]
        simp only [ρ, hx hOut, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), le_refl]
    · rw [indicator_of_notMem ho]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  change (∫ x, ρ x) - (∫ x in E, ρ x) ≤ ∫ x in O, ρ x
  linarith only [hTail, integral_add_compl hO hρ]

/-- The positive inner-box mass witness for a sector state has precisely
the sector's prescribed allocation. -/
theorem exists_dirichlet_occupied_assignment_box_mass_of_jetTail [Nonempty ι]
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (hLR : L ≤ R) (c : ι → Spatial)
    (hSep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) (a b : ι) (hq : 0 < q.val a ∨ 0 < q.val b)
    (u : sobolevGraphClosure n) (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q))
    (hm : closedMass u = 1)
    (hTail : (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion (L / 2) c,
      ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal (1 / 4)) :
    let p := (1 / 2 : ℝ) / (2 * (Fintype.card ι : ℝ) ^ n)
    ∃ η : Fin n → ι, clusterAssignmentAllocation η = q ∧ (∃ i, η i = a ∨ η i = b) ∧
      p ≤ ∫ x in closedBall (c ∘ η) L, spinMassAmplitude (fun s z => u.val (s, none) z) x ^ 2 := by
  have hOcc := closedMass_sub_exterior_le_labelledOccupiedRegion_of_sector hR hLR c hSep q a b hq u hu
  have hMassTail := closedMassOn_le_of_jetLIntegral_le _ u (by norm_num : (0 : ℝ) ≤ 1 / 4) hTail
  have hOccMass : 1 / 2 ≤ closedMassOn (labelledOccupiedRegion L c a b) u := by
    linarith only [hm, hOcc, hMassTail]
  have hTail' : (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion (L / 2) c,
      ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal ((1 / 2) / 2) := by
    simpa only [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] using hTail
  obtain ⟨η, hηOcc, hBox⟩ := exists_occupied_assignment_box_mass_of_jetTail hL
    (by norm_num : (0 : ℝ) < 1 / 2) c a b u hOccMass hTail'
  refine ⟨η, ?_, hηOcc, hBox⟩
  by_contra hη
  have hSubset : (closedBall (c ∘ η) L : Set (Positions n)) ⊆
      clusterOccupationClosedSector R c (clusterAssignmentAllocation η) := by
    intro x hx
    refine (mem_clusterOccupationClosedSector R c _ x).mpr ⟨η, rfl, fun i => ?_⟩
    exact ((dist_pi_le_iff hL).mp (mem_closedBall.mp hx) i).trans hLR
  have hSep' : Pairwise fun a b => 2 * R < dist (c a) (c b) := by
    intro a b hab
    linarith only [hR, hSep hab]
  have hDis := (clusterOccupationClosedSector_pairwiseDisjoint R c
    (pairwise_disjoint_clusterClosedBalls R c hSep') hη).mono hSubset
    (clusterOccupationSector_subset_closedSector R c q)
  have hZero := closedMassOn_eq_zero_of_disjoint_sector measurableSet_closedBall
    (clusterOccupationSector_isOpen R c q).measurableSet hu hDis
  rw [closedMassOn_eq_integral_spinMassAmplitude_sq] at hZero
  have hp : 0 < (1 / 2 : ℝ) / (2 * (Fintype.card ι : ℝ) ^ n) := by
    have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
    positivity
  exact hp.not_ge (hBox.trans_eq hZero)

set_option maxHeartbeats 2500000 in
/-- A near-optimal Dirichlet sector admits a uniform graph norm and a common
shift length. Whenever either named fragment is occupied, one assignment
with the prescribed occupation retains the stated mass under both kinds of
finite shifts in every spatial unit direction. -/
theorem uniform_nearOptimalAllocation_dirichlet_occupied_physical_force_overlap_on_compact [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ j, Configuration (nuclearFragment m ν j))} (hK : IsCompact K)
    (hne : K.Nonempty) (Lmin : ℝ) :
    ∃ δ L S R₀ t G : ℝ, 0 < δ ∧ 1 ≤ L ∧ Lmin ≤ L ∧ 0 < S ∧ 2 * L + 2 ≤ R₀ ∧
      0 < t ∧ t ≤ 1 ∧ 0 ≤ G ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => S ≤ dist (c j) (c k)) →
      ∀ R ≥ R₀, (Pairwise fun j k => 4 * R ≤ dist (c j) (c k)) →
      ∀ q : ElectronAllocation ι n,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q n + δ →
      ∀ u : sobolevGraphClosure n, u ∈ closedDirichletFormDomain (clusterOccupationSector R c q) →
        closedMass u = 1 →
        closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) →
        ‖u‖ ≤ G ∧ ∀ a b : ι, (0 < q.val a ∨ 0 < q.val b) →
        let p := (1 / 2 : ℝ) / (2 * (Fintype.card ι : ℝ) ^ n)
        ∃ η : Fin n → ι, clusterAssignmentAllocation η = q ∧ (∃ i, η i = a ∨ η i = b) ∧
          (p ≤ ∫ x in closedBall (c ∘ η) L, spinMassAmplitude (fun s z => u.val (s, none) z) x ^ 2) ∧
          let f := fun x => labelledPhysicalOverlapCutoff L (c ∘ η) x *
            spinMassAmplitude (fun s z => u.val (s, none) z) x
          (∀ (i : Fin n) (e : Spatial), ‖e‖ = 1 →
            p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalSingleForceShifts i t e)
              ⟨0, zero_mem_physicalSingleForceShifts i t e⟩ f x ^ 2) ∧
          (∀ (i j : Fin n), i ≠ j → ∀ e : Spatial, ‖e‖ = 1 →
            p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalMixedForceShifts i j t e)
              ⟨0, zero_mem_physicalMixedForceShifts i j t e⟩ f x ^ 2) := by
  obtain ⟨a, S, R₁, ρ₀, M, δ, ha, hS, _, _, hM, hδ, hTail⟩ :=
    uniform_nearOptimalAllocation_dirichlet_exterior_jet_tail_on_compact m ν hn hnZ hK hne
  obtain ⟨R₂, _, hSector⟩ := clusterOccupation_dirichlet_energy_near_isolated_on_compact m ν n hK
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn
    (fragmentThreshold_continuous (nuclearFragment m ν) n).continuousOn
  have hLimit : Tendsto (fun L : ℝ => Real.exp ((-2 * a) * L) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (Real.tendsto_exp_atBot.comp
      ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (by linarith : -2 * a < 0))).mul_const M
  have hSmall : ∀ᶠ L : ℝ in atTop, Real.exp ((-2 * a) * L) * M < 1 / 4 :=
    hLimit.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨L, hLarge, hSmallL⟩ := ((eventually_ge_atTop (max (max 1 Lmin) (2 * ρ₀))).and hSmall).exists
  have hL : 1 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hLarge
  have hLmin : Lmin ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hLarge
  have hρ : ρ₀ ≤ L / 2 := by linarith only [(le_max_right _ _).trans hLarge]
  obtain ⟨B, hOverlap⟩ := exists_labelledPhysicalOverlap_sq_integral_ge_half (n := n)
    (zero_lt_one.trans_le hL)
  let R₀ := max (max R₁ R₂) (2 * L + 2)
  let C := coulombFormShift m n
  let G := Real.sqrt (max 0 (2 * (U + δ + 1 + (C + 1))))
  let p := (1 / 2 : ℝ) / (2 * (Fintype.card ι : ℝ) ^ n)
  let J := Real.sqrt (2 * ((n : ℝ) + (B : ℝ) ^ 2))
  let t := min 1 (p / (12 * (J * G + 1)))
  have hp : 0 < p := by
    dsimp only [p]
    have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
    positivity
  have hG₀ : 0 ≤ G := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hDen : 0 < 12 * (J * G + 1) := by positivity
  have ht : 0 < t := lt_min zero_lt_one (div_pos hp hDen)
  have htBudget : t * (12 * (J * G + 1)) ≤ p :=
    (le_div_iff₀ hDen).mp (min_le_right _ _)
  refine ⟨δ, L, S, R₀, t, G, hδ, hL, hLmin, hS, le_max_right _ _, ht, min_le_left _ _, hG₀, ?_⟩
  intro Q hQ Y c hc hSep R hR hSepR q hq u hu hm he
  have hR₁R : R₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR₂R : R₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hMinR : 2 * L + 2 ≤ R := (le_max_right _ _).trans hR
  have hRPos : 0 < R := by linarith only [hL, hMinR]
  have hLR : L ≤ R := by linarith only [hL, hMinR]
  have hGraph : ‖u‖ ≤ G := by
    apply (Real.le_sqrt (norm_nonneg _) (le_max_left _ _)).mpr
    apply le_trans ?_ (le_max_right _ _)
    have hD := (le_abs_self _).trans (hU Q hQ)
    have hDiri := (abs_le.mp (hSector Q hQ Y c hc R hR₂R hSepR q).2).2
    have hCoercive : ‖u‖ ^ 2 / 2 ≤ (closedShiftedElectronicPair m Y n C u u).re :=
      ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y u).1
    have hForm := closedFragmentEnergyForm_eq_shifted m Y n C u
    rw [hm, mul_one, he] at hForm
    linarith only [hD, hDiri, hq, hCoercive, hForm, nuclearRepulsion_nonneg m Y]
  refine ⟨hGraph, fun a₀ b₀ hOcc => ?_⟩
  have hJet := (hTail Q hQ Y c hc hSep R hR₁R hSepR q hq).2 u hu hm he (L / 2) hρ
  rw [show -4 * a * (L / 2) = (-2 * a) * L by ring] at hJet
  obtain ⟨η, hη, hηOcc, hBox⟩ := exists_dirichlet_occupied_assignment_box_mass_of_jetTail
    (zero_le_one.trans hL) hRPos hLR c hSepR q a₀ b₀ hOcc u hu hm
    (hJet.trans (ENNReal.ofReal_le_ofReal hSmallL.le))
  refine ⟨η, hη, hηOcc, hBox, ?_⟩
  intro f
  have hBound (T : Finset (Positions n)) (hT : 0 ∈ T) (hShift : ∑ s ∈ T, ‖s‖ ≤ 3 * t) :
      p / 2 ≤ ∫ x, finiteTranslateOverlap T ⟨0, hT⟩ f x ^ 2 := by
    apply hOverlap u (c ∘ η) T hT p hm.le hBox
    have hComp := mul_le_mul_of_nonneg_left hGraph hJ
    have hFactor : 4 * (J * ‖u‖ + 1) ≤ 4 * (J * G + 1) := by linarith only [hComp]
    have hFactor₀ : 0 ≤ 4 * (J * G + 1) := by positivity
    calc
      _ ≤ 4 * (J * G + 1) * (∑ s ∈ T, ‖s‖) :=
        mul_le_mul_of_nonneg_right hFactor (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ ≤ 4 * (J * G + 1) * (3 * t) := mul_le_mul_of_nonneg_left hShift hFactor₀
      _ = t * (12 * (J * G + 1)) := by ring
      _ ≤ p := htBudget
  exact ⟨fun i e he => hBound _ (zero_mem_physicalSingleForceShifts i t e)
    ((physicalSingleForceShifts_sum_norm_le i ht.le e he).trans (by linarith only [ht])),
    fun i j hij e he => hBound _ (zero_mem_physicalMixedForceShifts i j t e)
      (physicalMixedForceShifts_sum_norm_le i j hij ht.le e he)⟩

end Isomerization
