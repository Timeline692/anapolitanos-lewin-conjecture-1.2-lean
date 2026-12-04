import Isomerization.PhysicalNearestFragmentCharge

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [LinearOrder ι] {n : ℕ}

/-- Inside a radius-`L` closed ball, the label agrees with its centre if
distinct centres have distance greater than `2 * L`. -/
theorem nearestPhysicalFragmentLabel_eq_of_dist_le
    (c : ι → Spatial) {L r : ℝ} (hLr : 2 * L < r)
    (hsep : Pairwise fun a b => r ≤ dist (c a) (c b))
    (a : ι) (z : Spatial) (hz : dist z (c a) ≤ L) :
    nearestPhysicalFragmentLabel c z = a := by
  let b := nearestPhysicalFragmentLabel c z
  by_contra hab
  have hba : dist (c b) (c a) ≤ dist z (c b) + dist z (c a) := by
    rw [dist_comm z (c b)]
    exact dist_triangle (c b) z (c a)
  have hb := nearestPhysicalFragmentLabel_dist_le c z a
  change dist z (c b) ≤ dist z (c a) at hb
  exact (not_lt_of_ge (hsep hab)) (by linarith)

/-- A radius-`L` ball determines a unique centre when distinct centres
are farther apart than twice the radius. -/
theorem existsUnique_physicalFragment_dist_le
    (c : ι → Spatial) {L r : ℝ} (hLr : 2 * L < r)
    (hsep : Pairwise fun a b => r ≤ dist (c a) (c b))
    (z : Spatial) (hz : ∃ a, dist z (c a) ≤ L) :
    ∃! a, dist z (c a) ≤ L := by
  obtain ⟨a, ha⟩ := hz
  exact ⟨a, ha, fun b hb => (nearestPhysicalFragmentLabel_eq_of_dist_le c hLr hsep b z hb).symm.trans
    (nearestPhysicalFragmentLabel_eq_of_dist_le c hLr hsep a z ha)⟩

omit [Nonempty ι] [LinearOrder ι] in
private theorem exists_dist_lt_of_not_mem_multiClusterExteriorRegion_half
    (c : ι → Spatial) {L : ℝ} {x : Positions n}
    (hx : x ∉ multiClusterExteriorRegion (L / 2) c) (i : Fin n) :
    ∃ a, dist (x i) (c a) < L := by
  by_contra! h
  exact hx ⟨i, fun a => by linarith [h a]⟩

/-- Off the localization tail, the nearest-centre assignment puts each
electron in its assigned radius-`L` ball. -/
theorem nearestPhysicalFragmentLabel_dist_lt_of_not_mem_exterior
    (c : ι → Spatial) {L : ℝ} {x : Positions n}
    (hx : x ∉ multiClusterExteriorRegion (L / 2) c) (i : Fin n) :
    dist (x i) (c (nearestPhysicalFragmentLabel c (x i))) < L := by
  obtain ⟨a, ha⟩ := exists_dist_lt_of_not_mem_multiClusterExteriorRegion_half c hx i
  exact (nearestPhysicalFragmentLabel_dist_le c (x i) a).trans_lt ha

/-- On configurations without an exterior electron, occupancy of the two
inner balls agrees with occupancy of their nearest-centre labels. -/
theorem mem_labelledOccupiedRegion_iff_not_mem_nearestPhysicalFragmentEmpty
    (c : ι → Spatial) {L r : ℝ} (hLr : 2 * L < r)
    (hsep : Pairwise fun a b => r ≤ dist (c a) (c b))
    (a b : ι) {x : Positions n} (hx : x ∉ multiClusterExteriorRegion (L / 2) c) :
    x ∈ labelledOccupiedRegion L c a b ↔
      x ∉ spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
        spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b := by
  have hEmpty : ∀ j,
      x ∈ spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) j ↔
        ∀ i, nearestPhysicalFragmentLabel c (x i) ≠ j := by
    intro j
    simp only [spatialLabelEmptyRegion, mem_iInter, mem_setOf_eq]
  constructor
  · rintro ⟨i, hi | hi⟩ h
    · exact (hEmpty a).mp h.1 i (nearestPhysicalFragmentLabel_eq_of_dist_le c hLr hsep a (x i) hi)
    · exact (hEmpty b).mp h.2 i (nearestPhysicalFragmentLabel_eq_of_dist_le c hLr hsep b (x i) hi)
  · intro h
    by_contra hOcc
    have hAway (i : Fin n) (j : ι) (hj : nearestPhysicalFragmentLabel c (x i) = j) :
        dist (x i) (c j) ≤ L := hj ▸ (nearestPhysicalFragmentLabel_dist_lt_of_not_mem_exterior c hx i).le
    exact h ⟨(hEmpty a).mpr (fun i hi => hOcc ⟨i, Or.inl (hAway i a hi)⟩),
      (hEmpty b).mpr (fun i hi => hOcc ⟨i, Or.inr (hAway i b hi)⟩)⟩

/-- The complement of double emptiness can carry at most the occupied-ball
mass plus the exterior mass. -/
theorem closedMassOn_nearestPhysicalFragment_both_empty_ge
    (c : ι → Spatial) {L r : ℝ} (hLr : 2 * L < r)
    (hsep : Pairwise fun a b => r ≤ dist (c a) (c b))
    (a b : ι) (u : sobolevGraphClosure n) :
    closedMass u - closedMassOn (labelledOccupiedRegion L c a b) u -
        closedMassOn (multiClusterExteriorRegion (L / 2) c) u ≤
      closedMassOn (spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
        spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b) u := by
  let O := labelledOccupiedRegion (n := n) L c a b
  let E := multiClusterExteriorRegion (n := n) (L / 2) c
  let D := spatialLabelEmptyRegion (n := n) (nearestPhysicalFragmentLabel c) a ∩
    spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b
  change closedMass u - closedMassOn O u - closedMassOn E u ≤ closedMassOn D u
  have hO : MeasurableSet O := measurableSet_labelledOccupiedRegion L c a b
  have hE : MeasurableSet E := measurableSet_multiClusterExteriorRegion (L / 2) c
  have hD : MeasurableSet D := (spatialLabelEmptyRegion_measurableSet _ a
    (measurableSet_nearestPhysicalFragmentLabel_fiber c a)).inter
    (spatialLabelEmptyRegion_measurableSet _ b (measurableSet_nearestPhysicalFragmentLabel_fiber c b))
  have hCover : Dᶜ ⊆ O ∪ E := fun x hx => by
    by_cases he : x ∈ E
    · exact Or.inr he
    · exact Or.inl ((mem_labelledOccupiedRegion_iff_not_mem_nearestPhysicalFragmentEmpty
        c hLr hsep a b he).mpr hx)
  rw [closedMass_eq_integral, closedMassOn, closedMassOn, closedMassOn,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  let ρ (x : Positions n) := ‖u.val (s, none) x‖ ^ 2
  have hρ : Integrable ρ := spinorL2_integrable_norm_sq (u.val (s, none))
  change (∫ x, ρ x) - (∫ x in O, ρ x) - (∫ x in E, ρ x) ≤ ∫ x in D, ρ x
  have hMono : (∫ x in Dᶜ, ρ x) ≤ (∫ x in O, ρ x) + ∫ x in E, ρ x := by
    rw [← integral_indicator hD.compl, ← integral_indicator hO, ← integral_indicator hE,
      ← integral_add (hρ.indicator hO) (hρ.indicator hE)]
    apply integral_mono (hρ.indicator hD.compl) ((hρ.indicator hO).add (hρ.indicator hE))
    intro x
    by_cases h : x ∈ Dᶜ
    · rcases hCover h with ho | he
      · rw [indicator_of_mem h, Pi.add_apply, indicator_of_mem ho]
        exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => sq_nonneg _) _)
      · rw [indicator_of_mem h, Pi.add_apply, indicator_of_mem he]
        exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => sq_nonneg _) _)
    · rw [indicator_of_notMem h, Pi.add_apply]
      exact add_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  linarith only [hMono, integral_add_compl hD hρ]

/-- The uniform exterior jet estimate bounds the probability of any
failure of double emptiness once the inner occupation mass is small. -/
theorem one_sub_le_closedMassOn_nearestPhysicalFragment_both_empty_of_jetTail
    (c : ι → Spatial) {L r δ ε : ℝ} (hLr : 2 * L < r)
    (hsep : Pairwise fun a b => r ≤ dist (c a) (c b))
    (a b : ι) (u : sobolevGraphClosure n) (hu : closedMass u = 1) (hε : 0 ≤ ε)
    (hOcc : closedMassOn (labelledOccupiedRegion L c a b) u ≤ δ)
    (hTail : (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion (L / 2) c,
      ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal ε) :
    1 - (δ + ε) ≤ closedMassOn
      (spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) a ∩
        spatialLabelEmptyRegion (nearestPhysicalFragmentLabel c) b) u := by
  have h := closedMassOn_nearestPhysicalFragment_both_empty_ge c hLr hsep a b u
  have hE := closedMassOn_le_of_jetLIntegral_le _ u hε hTail
  linarith only [h, hu, hOcc, hE]

/-- Small inner occupancy and a small exterior jet tail give a quantitative
positive contribution from the expected product of nearest-fragment charges. -/
theorem nearestPhysicalFragmentNetChargeProduct_integral_ge_of_occupation_and_jetTail
    (m : Molecule) (ν : Fin m.nuclei → ι) (c : ι → Spatial)
    {L r δ ε : ℝ} (hLr : 2 * L < r)
    (hsep : Pairwise fun a b => r ≤ dist (c a) (c b))
    (a b : ι)
    (ha : 1 ≤ (nuclearFragment m ν a).electrons) (hb : 1 ≤ (nuclearFragment m ν b).electrons)
    (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1) (hε : 0 ≤ ε)
    (hOcc : closedMassOn (labelledOccupiedRegion L c a b) u ≤ δ)
    (hTail : (∑ j : JetIndex m.electrons, ∫⁻ x in multiClusterExteriorRegion (L / 2) c,
      ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal ε) :
    1 - (1 + (m.electrons : ℝ) ^ 2) * (δ + ε) ≤ ∫ x,
      spatialLabelNetCharge m ν (nearestPhysicalFragmentLabel c) a x *
        spatialLabelNetCharge m ν (nearestPhysicalFragmentLabel c) b x *
        spinMassDensity (fun s x => u.val (s, none) x) x :=
  nearestPhysicalFragmentNetChargeProduct_integral_ge_of_both_empty m ν c a b ha hb u hu
    (one_sub_le_closedMassOn_nearestPhysicalFragment_both_empty_of_jetTail c hLr hsep a b u hu hε hOcc hTail)

/-- In the exact normalized molecular ground state, the loss from outside the
inner balls decays uniformly exponentially with their radius. -/
theorem uniform_ground_nearestPhysicalFragmentNetChargeProduct_integral_ge
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ κ R M : ℝ, 0 < κ ∧ 0 < R ∧ 0 ≤ M ∧ ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      ∀ (r L δ : ℝ), R ≤ r → 2 * L < r → (Pairwise fun j k => r ≤ dist (c j) (c k)) →
      ∀ a b : ι, 1 ≤ (nuclearFragment m ν a).electrons → 1 ≤ (nuclearFragment m ν b).electrons →
      ∀ u : sobolevGraphClosure m.electrons, IsClosedFragmentGroundMinimizer m Y m.electrons u →
      closedMassOn (labelledOccupiedRegion L c a b) u ≤ δ →
      1 - (1 + (m.electrons : ℝ) ^ 2) * (δ + Real.exp (-2 * κ * L) * M) ≤ ∫ x,
        spatialLabelNetCharge m ν (nearestPhysicalFragmentLabel c) a x *
          spatialLabelNetCharge m ν (nearestPhysicalFragmentLabel c) b x *
          spinMassDensity (fun s x => u.val (s, none) x) x := by
  obtain ⟨κ, R, M, hκ, hR, hM, hTail⟩ :=
    uniform_ground_exponential_exterior_tail_on_compact m ν hn le_rfl hK hne
  refine ⟨κ, R, M, hκ, hR, hM, ?_⟩
  intro Q hQ Y c hc r L δ hRr hLr hsep a b ha hb u hu hOcc
  have hMass : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have h := hTail Q hQ Y c hc (fun _ _ hjk => hRr.trans (hsep hjk)) u hu (L / 2)
  rw [show -4 * κ * (L / 2) = -2 * κ * L by ring] at h
  exact nearestPhysicalFragmentNetChargeProduct_integral_ge_of_occupation_and_jetTail
    m ν c hLr hsep a b ha hb u hMass (mul_nonneg (Real.exp_nonneg _) hM) hOcc h

end Isomerization
