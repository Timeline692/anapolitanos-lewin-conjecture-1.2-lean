import Isomerization.MultiClusterContactPlacement
import Isomerization.MultiClusterChargedPowerContact
import Isomerization.MultiClusterOptimalOccupationEntrance
import Isomerization.MultiClusterCloseContactBufferCutoff

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

set_option maxHeartbeats 7000000 in
/-- Every far strict fixed-shape entrance reaches an isolated close pair
in a selected optimal occupation. The chosen occupation may be neutral
or charged when both occupations attain the isolated threshold. -/
theorem exists_fixedShape_isolatedOptimal_contact_branches
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ j, Configuration (nuclearFragment m ν j)) :
    ∃ R γ : ℝ, 1 ≤ R ∧ 0 < γ ∧ ∀ r ≥ R, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      (Pairwise fun j k => r ≤ dist (c j) (c k)) →
      (∃ j k, j ≠ k ∧ dist (c j) (c k) = r) →
      ∀ h : ℝ, groundEnergy m Y < h →
      let s := r ^ (1 / 24 : ℝ)
      4 ≤ s ∧ s ^ (24 : ℕ) = r ∧
      ∃ (W : Configuration m) (d : ι → Spatial) (q : ElectronAllocation ι m.electrons) (a b : ι),
        let charge (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
        (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
        (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) =
          fragmentThreshold (nuclearFragment m ν) Q m.electrons ∧
        a ≠ b ∧ (charge a ≠ 0 ∨ ∀ j, charge j = 0) ∧
        (∀ j k, j ≠ k → ¬ (j = a ∧ k = b) → ¬ (j = b ∧ k = a) →
          s ^ (24 : ℕ) / 4 ≤ dist (d j) (d k)) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
        ((charge a * charge b < 0 ∧ dist (d a) (d b) = s) ∨
          (charge b = 0 ∧ (Pairwise fun j k => s / 2 ≤ dist (d j) (d k)) ∧
            dist (d a) (d b) ≤ 2 * s ∧ (∀ j, dist (W.val j) (d (ν j)) ≤ 4 * Real.sqrt s) ∧
            ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) d q),
              closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < h - γ / s ^ (6 : ℕ))) := by
  classical
  obtain ⟨η, hη, hηSmall, hηCharge⟩ := exists_power_contact_radius_factor m
  obtain ⟨R₀, γ₀, hR₀, hγ₀, hEntrance⟩ :=
    exists_fixedShape_isolatedOptimal_strictOccupation_entrance m ν hν hn Q hη hηSmall
  obtain ⟨S₀, γ, hS₀, hγ, hBuffer⟩ := exists_fixedShape_closeContact_buffer_and_cutoff m ν hν hn Q
  let S := max S₀ (max 4 (2 * (12 * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) + γ₀)))
  have hPowLimit : Tendsto (fun r : ℝ => r ^ (1 / 24 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨R₁, hLarge⟩ := eventually_atTop.mp (hPowLimit.eventually (eventually_ge_atTop S))
  let R := max R₀ R₁
  refine ⟨R, γ, hR₀.trans (le_max_left _ _), hγ, ?_⟩
  intro r hr Y c hShape hSep hClosest h hStrict s
  have hr₀ : R₀ ≤ r := (le_max_left _ _).trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le (hR₀.trans hr₀)
  have hsLarge : S ≤ s := hLarge r ((le_max_right _ _).trans hr)
  have hsCut : S₀ ≤ s := (le_max_left _ _).trans hsLarge
  have hs₄ : 4 ≤ s := hS₀.trans hsCut
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 4).trans hs₄
  have hs₀ : 0 ≤ s := zero_le_one.trans hs₁
  have hsPos : 0 < s := zero_lt_one.trans_le hs₁
  have hsPower : s ^ (24 : ℕ) = r := by
    change (r ^ (1 / 24 : ℝ)) ^ (24 : ℕ) = r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrPos.le]
    norm_num
  have hWide : 4 * s ≤ r := by
    have h := mul_le_mul_of_nonneg_right hs₄ hs₀
    rw [← pow_two] at h
    exact h.trans ((pow_le_pow_right₀ hs₁ (by decide : (2 : ℕ) ≤ 24)).trans_eq hsPower)
  have hHalf : s ≤ r / 2 := by linarith only [hWide, hs₀]
  let t := η * s
  have ht : 0 < t := mul_pos hη hsPos
  have htRadius : t ≤ s / 16 := by
    have h := mul_le_mul_of_nonneg_right hηSmall hs₀
    change η * s ≤ s / 16
    linarith only [h]
  have htSmall : 4 * t < s := by linarith only [htRadius, hsPos]
  obtain ⟨_, Z, c₀, hZShape, hZSep, hZNuc, hZPath, q, hOptimal, u, hu, hm, hUpper⟩ :=
    hEntrance r hr₀ Y c hShape hSep hClosest h hStrict
  let charge (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
  have hContact :
      ∃ (a b : ι) (z : Spatial) (W : Configuration m), b ≠ a ∧
        dist (ionicMovedCentres c₀ a z a) (ionicMovedCentres c₀ a z b) = s ∧
        (charge a ≠ 0 ∨ ∀ j, charge j = 0) ∧ (charge a * charge b < 0 ∨ charge b = 0) ∧
        (∀ j, W.val j = Z.val j + if ν j = a then z else 0) ∧
        JoinedIn {W' : Configuration m | groundEnergy m W' < h} Z W ∧
        ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector t (ionicMovedCentres c₀ a z) q),
          closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < h := by
    by_cases hCharged : ∃ a, charge a ≠ 0
    · obtain ⟨a, ha⟩ := hCharged
      obtain ⟨b, z, W, hb, hTouch, _, hSign, hPlace, hPath, v, hv, hvM, hvE⟩ :=
        chargedIonicPhysical_reaches_nonrepulsive_power_contact_of_buffer m Z ν a q ha hη hηSmall
          hγ₀ hηCharge ((le_max_right _ _).trans hsLarge) hsPower c₀ hZSep hZNuc ⟨u, hu⟩ hm hUpper
      exact ⟨a, b, z, W, hb, hTouch, Or.inl ha, hSign, hPlace, hPath, v, hv, hvM, hvE⟩
    have hNeutral (j : ι) : charge j = 0 := not_ne_iff.mp (fun hj => hCharged ⟨j, hj⟩)
    let a : ι := Classical.choice (inferInstance : Nonempty ι)
    obtain ⟨σ, hσ⟩ := exists_clusterAssignmentAllocation_eq q
    have huStrict : closedFragmentEnergyForm m Z m.electrons u < h :=
      hUpper.trans (sub_lt_self _ (div_pos hγ₀ (pow_pos hrPos _)))
    obtain ⟨b, z, W, hb, _, hTouch, hPlace, hPath, v, hv, hvM, hvE⟩ :=
      neutralOccupationPhysical_reaches_contactShell_with_trial m Z ν σ a q hσ (hNeutral a) ht c₀
        (fun i j hij => htSmall.le.trans (hHalf.trans (hZSep hij))) hZNuc ⟨u, hu⟩ hm
        htSmall (fun j hj => hHalf.trans (hZSep hj.symm)) huStrict
    exact ⟨a, b, z, W, hb, hTouch, Or.inr hNeutral, Or.inr (hNeutral b), hPlace, hPath,
      v, hv, hvM, hvE⟩
  obtain ⟨a, b, z, W, hb, hTouch, hType, hSign, hPlace, hWPath, v, hv, hvM, hvE⟩ := hContact
  let d := ionicMovedCentres c₀ a z
  have hWShape : (W, d) ∈ fixedShapeCentreLayouts m ν Q :=
    fixedShapeCentreLayouts_ionicMoved m ν Q Z W c₀ a z hZShape hPlace
  have hFar := ionicMovedCentres_noncore_dist_ge c₀ hs₀ hZSep hb z hTouch
  have hFarInput (j k : ι) (hjk : j ≠ k) (h₁ : ¬ (j = a ∧ k = b)) (h₂ : ¬ (j = b ∧ k = a)) :
      s ^ (24 : ℕ) / 2 - s ≤ dist (d j) (d k) := by
    rw [hsPower]
    exact hFar j k hjk h₁ h₂
  have hPath : JoinedIn {W' : Configuration m | groundEnergy m W' < h} Y W := hZPath.trans hWPath
  refine ⟨hs₄, hsPower, ?_⟩
  rcases hSign with hOpp | hNeutral
  · refine ⟨W, d, q, a, b, hWShape, hOptimal, hb.symm, hType, ?_, hPath, Or.inl ⟨hOpp, hTouch⟩⟩
    intro j k hjk h₁ h₂
    rw [hsPower]
    linarith only [hFar j k hjk h₁ h₂, hWide]
  obtain ⟨W', d', hW', hSep', hPair, hFar', hNuc', hPath', v', hv', hv'M, hv'E⟩ :=
    hBuffer s hsCut W d hWShape a b hb.symm hTouch hFarInput q hOptimal t h htRadius v hv hvM hvE
  exact ⟨W', d', q, a, b, hW', hOptimal, hb.symm, hType, hFar', hPath.trans hPath',
    Or.inr ⟨hNeutral, hSep', hPair, hNuc', v', hv', hv'M, hv'E⟩⟩

end Isomerization
