import Isomerization.PhysicalLabelledForceOverlap

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

noncomputable section

namespace Isomerization

variable {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

private theorem graphNorm_le_of_exponential_jet {M : ℝ} (hM : 0 ≤ M)
    (u : sobolevGraphClosure n) {f : Positions n → ℝ} (hf : ∀ x, 1 ≤ f x)
    (h : weightedL2Moment f (fun j : JetIndex n => u.val j) ≤ ENNReal.ofReal M) :
    ‖u‖ ≤ Real.sqrt M := by
  have hGraph : ENNReal.ofReal (‖u‖ ^ 2) ≤ ENNReal.ofReal M := by
    refine le_trans ?_ h
    change ENNReal.ofReal (‖u.val‖ ^ 2) ≤ _
    rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    apply Finset.sum_le_sum
    intro j _
    rw [spinorL2_norm_sq_eq_integral,
      ofReal_integral_eq_lintegral_ofReal (spinorL2_integrable_norm_sq (u.val j)) (ae_of_all _ fun _ => sq_nonneg _)]
    apply lintegral_mono
    intro x
    have hsq : (1 : ℝ) ≤ f x ^ 2 := by nlinarith only [hf x, sq_nonneg (f x - 1)]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) hsq)
  have hsq := (ENNReal.ofReal_le_ofReal_iff hM).mp hGraph
  exact (Real.le_sqrt (norm_nonneg _) hM).2 hsq

/-- At sufficiently separated compact shapes the normalized ground states
have a uniform graph-norm bound and admit a common radius above any prescribed
lower bound. When the occupied event has mass at least `δ`, the same positive
shift length retains the required overlap in both physical force cases. -/
theorem uniform_ground_occupied_physical_force_overlap_on_compact_of_radius_lower_bound
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {S : Set (∀ j, Configuration (nuclearFragment m ν j))} (hS : IsCompact S)
    (hne : S.Nonempty) (Lmin : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L R t G : ℝ, 1 ≤ L ∧ Lmin ≤ L ∧ 32 * (L + 1) ≤ R ∧ 0 < t ∧ t ≤ 1 ∧ 0 ≤ G ∧
      ∀ Q ∈ S, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => R ≤ dist (c j) (c k)) → ∀ (u : sobolevGraphClosure n) (a b : ι),
      IsClosedFragmentGroundMinimizer m Y n u → ‖u‖ ≤ G ∧
      (δ ≤ closedMassOn (labelledOccupiedRegion L c a b) u →
        let p := δ / (2 * (Fintype.card ι : ℝ) ^ n)
        ∃ ℓ : Fin n → ι, (∃ i, ℓ i = a ∨ ℓ i = b) ∧
          let f := fun x => labelledPhysicalOverlapCutoff L (c ∘ ℓ) x *
            spinMassAmplitude (fun s z => u.val (s, none) z) x
          (∀ (i : Fin n) (e : Spatial), ‖e‖ = 1 →
            p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalSingleForceShifts i t e)
              ⟨0, zero_mem_physicalSingleForceShifts i t e⟩ f x ^ 2) ∧
          (∀ (i j : Fin n), i ≠ j → ∀ e : Spatial, ‖e‖ = 1 →
            p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalMixedForceShifts i j t e)
              ⟨0, zero_mem_physicalMixedForceShifts i j t e⟩ f x ^ 2)) := by
  obtain ⟨α, R₀, M, hα, _, hM, hMoment⟩ := uniform_ground_exponential_jet_on_compact m ν hn hnZ hS hne
  have hLimit : Tendsto (fun L : ℝ => Real.exp ((-2 * α) * L) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (Real.tendsto_exp_atBot.comp
      ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (by linarith : -2 * α < 0))).mul_const M
  have hSmall : ∀ᶠ L : ℝ in atTop, Real.exp ((-2 * α) * L) * M < δ / 2 :=
    hLimit.eventually (eventually_lt_nhds (by positivity : 0 < δ / 2))
  obtain ⟨L, hLmax, hSmallL⟩ := ((eventually_ge_atTop (max 1 Lmin)).and hSmall).exists
  have hL : 1 ≤ L := (le_max_left _ _).trans hLmax
  have hL₀ : 0 < L := by linarith
  obtain ⟨B, hB⟩ := exists_occupied_physical_force_overlap_of_jetTail (n := n) (ι := ι) hL₀ hδ
  let G := Real.sqrt M
  let p := δ / (2 * (Fintype.card ι : ℝ) ^ n)
  let K := Real.sqrt (2 * ((n : ℝ) + (B : ℝ) ^ 2)) * G
  let t := physicalForceShiftLength p K
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hp : 0 < p := div_pos hδ (by positivity)
  have hK : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨L, max R₀ (32 * (L + 1)), t, G, hL, (le_max_right _ _).trans hLmax,
    le_max_right _ _, physicalForceShiftLength_pos hp hK, min_le_left _ _, Real.sqrt_nonneg _, ?_⟩
  intro Q hQ Y c hShape hSep u a b hu
  have hW := hMoment Q hQ Y c hShape (fun i j hij => (le_max_left _ _).trans (hSep hij)) u hu
  have hG : ‖u‖ ≤ G := graphNorm_le_of_exponential_jet hM u
    (fun x => Real.one_le_exp (mul_nonneg hα.le (farthestClusterDistance_nonneg c x hn))) hW
  refine ⟨hG, fun hOcc => ?_⟩
  have hMass : closedMass u ≤ 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hTail := (lintegral_multiClusterExterior_le_exponentialMoment c hn (R := L / 2) hα.le
    (fun j : JetIndex n => u.val j)).trans (mul_le_mul_left' hW _)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), show -4 * α * (L / 2) = (-2 * α) * L by ring] at hTail
  obtain ⟨ℓ, hOccℓ, _, hForce⟩ := hB G c a b u hMass hG hOcc
    (hTail.trans (ENNReal.ofReal_le_ofReal hSmallL.le))
  exact ⟨ℓ, hOccℓ, hForce⟩

/-- At sufficiently separated compact shapes the actual normalized ground
states admit one box radius and one positive shift length. The only extra
condition for this branch is a lower bound on the occupation event. -/
theorem uniform_ground_occupied_physical_force_overlap_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {S : Set (∀ j, Configuration (nuclearFragment m ν j))} (hS : IsCompact S)
    (hne : S.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L R t : ℝ, 1 ≤ L ∧ 32 * (L + 1) ≤ R ∧ 0 < t ∧
      ∀ Q ∈ S, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => R ≤ dist (c j) (c k)) → ∀ (u : sobolevGraphClosure n) (a b : ι),
      IsClosedFragmentGroundMinimizer m Y n u → δ ≤ closedMassOn (labelledOccupiedRegion L c a b) u →
      let p := δ / (2 * (Fintype.card ι : ℝ) ^ n)
      ∃ ℓ : Fin n → ι, (∃ i, ℓ i = a ∨ ℓ i = b) ∧
        let f := fun x => labelledPhysicalOverlapCutoff L (c ∘ ℓ) x *
          spinMassAmplitude (fun s z => u.val (s, none) z) x
        (∀ (i : Fin n) (e : Spatial), ‖e‖ = 1 →
          p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalSingleForceShifts i t e)
            ⟨0, zero_mem_physicalSingleForceShifts i t e⟩ f x ^ 2) ∧
        (∀ (i j : Fin n), i ≠ j → ∀ e : Spatial, ‖e‖ = 1 →
          p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalMixedForceShifts i j t e)
            ⟨0, zero_mem_physicalMixedForceShifts i j t e⟩ f x ^ 2) := by
  obtain ⟨L, R, t, _, hL, _, hR, ht, _, _, hForce⟩ :=
    uniform_ground_occupied_physical_force_overlap_on_compact_of_radius_lower_bound m ν hn hnZ hS hne 1 hδ
  exact ⟨L, R, t, hL, hR, ht, fun Q hQ Y c hShape hSep u a b hu =>
    (hForce Q hQ Y c hShape hSep u a b hu).2⟩

end Isomerization
