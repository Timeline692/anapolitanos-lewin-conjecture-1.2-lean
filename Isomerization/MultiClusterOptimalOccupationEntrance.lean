import Isomerization.MultiClusterPhysicalShellEntry
import Isomerization.MoleculeGroundEnergyBridge
import Isomerization.ClusterOccupationSelection
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Metric Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

set_option maxHeartbeats 6500000 in
/-- A distant strict entrance reaches a strict point in a single
isolated-optimal occupation, with a normalized trial supported at the
power-law scale used for first contact. The original internal shapes
are carried unchanged along the descent. -/
theorem exists_fixedShape_isolatedOptimal_strictOccupation_entrance
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) {η : ℝ} (hη : 0 < η) (hηMax : η ≤ 1 / 16) :
    ∃ R γ : ℝ, 1 ≤ R ∧ 0 < γ ∧ ∀ r ≥ R, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      (Pairwise fun j k => r ≤ dist (c j) (c k)) →
      (∃ j k, j ≠ k ∧ dist (c j) (c k) = r) →
      ∀ h : ℝ, groundEnergy m Y < h →
      let s := r ^ (1 / 24 : ℝ)
      1 ≤ s ∧ ∃ (W : Configuration m) (c' : ι → Spatial),
        (W, c') ∈ fixedShapeCentreLayouts m ν Q ∧
        (Pairwise fun j k => r / 2 ≤ dist (c' j) (c' k)) ∧
        (∀ j, dist (W.val j) (c' (ν j)) ≤ η * s) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
        ∃ q : ElectronAllocation ι m.electrons,
          (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) =
            fragmentThreshold (nuclearFragment m ν) Q m.electrons ∧
          ∃ u ∈ closedDirichletFormDomain (clusterOccupationSector (η * s) c' q),
            closedMass u = 1 ∧ closedFragmentEnergyForm m W m.electrons u < h - γ / r ^ (6 : ℕ) := by
  obtain ⟨R₁, κ, hR₁, hκ, hExit⟩ :=
    uniform_groundEnergy_sixthOrder_translation_from_entrance_on_compact
      m ν hν hn (K := {Q}) isCompact_singleton (singleton_nonempty Q)
  obtain ⟨a, L, R₀, C, ha, _, _, hC, hApprox⟩ :=
    groundEnergy_sub_closedDirichlet_le_exp m ν hn (K := {Q}) isCompact_singleton (singleton_nonempty Q)
  obtain ⟨S₀, _, hSelect⟩ := exists_clusterOccupation_groundMinimizer_isolated_optimal m ν m.electrons Q
  obtain ⟨B, _, hNuc⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν)
    (K := {Q}) isCompact_singleton
  let ρ : ℝ := 1 / 16
  let γ := κ * ρ ^ (2 : ℕ) / 2
  have hρ : 0 < ρ := by norm_num [ρ]
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let α := a * η / 2
  have hα : 0 < α := by dsimp only [α]; positivity
  have hLimit : Tendsto (fun s : ℝ => s ^ (144 : ℕ) * Real.exp (-α * s) * C) atTop (𝓝 0) := by
    simpa only [show (144 : ℝ) = ((144 : ℕ) : ℝ) from rfl, Real.rpow_natCast, zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 144 α hα).mul_const C
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp (hLimit.eventually (eventually_lt_nhds hγ))
  let S := max S₁ (max 1 (max (4 / η) (max (4 * R₀ / η) (max (S₀ / η) (B / η)))))
  have hPowLimit : Tendsto (fun r : ℝ => r ^ (1 / 24 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨R₂, hLarge⟩ := eventually_atTop.mp (hPowLimit.eventually (eventually_ge_atTop S))
  let R := max R₁ (max (2 * L) R₂)
  refine ⟨R, γ, hR₁.trans (le_max_left _ _), hγ, ?_⟩
  intro r hr Y c hShape hSep hClosest h hStrict s
  have hrPos : 0 < r := zero_lt_one.trans_le (hR₁.trans ((le_max_left _ _).trans hr))
  have hRRest := (le_max_right R₁ (max (2 * L) R₂)).trans hr
  have hsLarge : S ≤ s := hLarge r ((le_max_right _ _).trans hRRest)
  have hSFront : max 1 (max (4 / η) (max (4 * R₀ / η) (max (S₀ / η) (B / η)))) ≤ s :=
    (le_max_right _ _).trans hsLarge
  have hsOne : 1 ≤ s := (le_max_left _ _).trans hSFront
  have hsPos : 0 < s := zero_lt_one.trans_le hsOne
  have hsPower : s ^ (24 : ℕ) = r := by
    change (r ^ (1 / 24 : ℝ)) ^ (24 : ℕ) = r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrPos.le]
    norm_num
  have hSR : s ≤ r := by
    rw [← hsPower]
    simpa only [pow_one] using (pow_le_pow_right₀ hsOne (by norm_num : (1 : ℕ) ≤ 24))
  have hSSmall : 4 * (η * s) ≤ r / 2 := by
    have hηs := mul_le_mul_of_nonneg_right hηMax hsPos.le
    linarith only [hηs, hSR, hrPos]
  obtain ⟨hNucSep, y, hy, hDrop, displacement, path, _, _, _, hPath⟩ :=
    hExit r ((le_max_left _ _).trans hr) ρ hρ le_rfl Q (mem_singleton _) Y c hShape hSep hClosest
  let W := fragmentTranslatedConfiguration Y ν hNucSep y
  let c' := c + fragmentBlockDisplacement y
  have hyBall : y ∈ ball (0 : FragmentDisplacements ι) (2 * ρ * r) := by
    rw [mem_ball, dist_zero_right, hy]
    linarith only [mul_pos hρ hrPos]
  have hWShape : (W, c') ∈ fixedShapeCentreLayouts m ν Q :=
    nuclearFragmentConfiguration_fragmentTranslatedConfiguration Y ν c Q hShape hNucSep hyBall
  have hSep' : Pairwise fun j k => r / 2 ≤ dist (c' j) (c' k) := by
    intro j k hjk
    have hDist := dist_dist_shiftedFragmentCentres_le c y j k
    rw [Real.dist_eq, hy] at hDist
    have hLow := (abs_le.mp hDist).1
    change -(2 * (ρ * r)) ≤ dist (c' j) (c' k) - dist (c j) (c k) at hLow
    dsimp only [ρ] at hLow
    linarith only [hLow, hSep hjk, hrPos]
  have hJoin : JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W := by
    refine ⟨path, fun t => ?_⟩
    rcases eq_or_lt_of_le t.property.1 with ht | ht
    · have htz : t = 0 := Subtype.ext ht.symm
      rw [htz, path.source]
      exact hStrict
    · exact (hPath t ht).trans hStrict
  have hSExtra := (le_max_right (1 : ℝ) _).trans hSFront
  have hSExtra' := (le_max_right (4 / η) _).trans hSExtra
  have hSExtra'' := (le_max_right (4 * R₀ / η) _).trans hSExtra'
  have hRadiusOne : 1 ≤ η * s / 4 := by
    have hle : 4 / η ≤ s := (le_max_left _ _).trans hSExtra
    have hProd := (div_le_iff₀ hη).mp hle
    linarith only [hProd, mul_comm s η]
  have hApproxSize : R₀ ≤ η * s / 4 := by
    have hle : 4 * R₀ / η ≤ s := (le_max_left _ _).trans hSExtra'
    have hProd := (div_le_iff₀ hη).mp hle
    linarith only [hProd, mul_comm s η]
  have hSelectSize : S₀ ≤ η * s := by
    have hle : S₀ / η ≤ s := (le_max_left _ _).trans hSExtra''
    simpa only [mul_comm s η] using (div_le_iff₀ hη).mp hle
  have hBSize : B ≤ η * s := by
    have hle : B / η ≤ s := (le_max_right _ _).trans hSExtra''
    simpa only [mul_comm s η] using (div_le_iff₀ hη).mp hle
  have hWNuc (j : Fin m.nuclei) : dist (W.val j) (c' (ν j)) ≤ η * s :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q W c'
      (fun j i => (hNuc Q (mem_singleton _) j i).trans hBSize) hWShape j)
  obtain ⟨q, u, hu, hm, he, hOpt⟩ := hSelect W c' hWShape (η * s) hSelectSize
    (fun j k hjk => hSSmall.trans (hSep' hjk))
  have hRr : L ≤ r / 2 := by
    have h := (le_max_left (2 * L) R₂).trans hRRest
    linarith only [h]
  have hDir := hApprox Q (mem_singleton _) W c' hWShape
    (fun j k hjk => hRr.trans (hSep' hjk)) (η * s / 4) hApproxSize
  rw [show 4 * (η * s / 4) = η * s by ring] at hDir
  have hEnergy := (abs_le.mp hDir).1
  have hErr : C * Real.exp (-2 * a * (η * s / 4)) / (η * s / 4) ^ (2 : ℕ) < γ / r ^ (6 : ℕ) := by
    have hSmall := hS₁ s ((le_max_left _ _).trans hsLarge)
    have hPower : s ^ (144 : ℕ) = r ^ (6 : ℕ) := by rw [← hsPower, ← pow_mul]
    have hNum : C * Real.exp (-α * s) < γ / r ^ (6 : ℕ) := by
      apply (lt_div_iff₀ (pow_pos hrPos _)).mpr
      rw [← hPower]
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hSmall
    rw [show -2 * a * (η * s / 4) = -α * s by dsimp only [α]; ring]
    exact (div_le_self (mul_nonneg hC (Real.exp_nonneg _))
      (by nlinarith only [hRadiusOne, sq_nonneg (η * s / 4 - 1)])).trans_lt hNum
  refine ⟨hsOne, W, c', hWShape, hSep', hWNuc, hJoin, q, hOpt, u, hu, hm, ?_⟩
  change groundEnergy m W < groundEnergy m Y - κ * ρ ^ (2 : ℕ) / r ^ (6 : ℕ) at hDrop
  have hMargin : κ * ρ ^ (2 : ℕ) / r ^ (6 : ℕ) = 2 * (γ / r ^ (6 : ℕ)) := by
    dsimp only [γ]
    ring
  linarith only [hEnergy, he, hErr, hDrop, hMargin, hStrict]

omit [Nontrivial ι] [LinearOrder ι] in
/-- If the all-neutral allocation lies strictly above the isolated
threshold, each isolated-optimal occupation has a charged fragment. -/
theorem exists_charged_label_of_isolatedOptimal_occupation
    (m : Molecule) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (q : ElectronAllocation ι m.electrons)
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (hNeutral : fragmentThreshold (nuclearFragment m ν) Q m.electrons <
      ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) :
    ∃ a, ((nuclearFragment m ν a).electrons : ℝ) - q.val a ≠ 0 := by
  by_contra! h
  have hCount (a : ι) : q.val a = (nuclearFragment m ν a).electrons := by
    have hReal := (sub_eq_zero.mp (h a)).symm
    exact_mod_cast hReal
  simp_rw [hCount] at hOpt
  exact hNeutral.ne hOpt.symm

end Isomerization
