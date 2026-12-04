import Isomerization.MultiClusterChargedFirstContact
import Isomerization.MultiClusterCloseContactBufferCutoff

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

set_option maxHeartbeats 6000000 in
/-- A charged entrance either reaches an isolated opposite pair
directly, or buffers a charged-neutral pair and transports its
normalized occupation trial to the cutoff needed for insertion. -/
theorem exists_fixedShape_chargedOptimal_contact_branches
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (hNeutral : fragmentThreshold (nuclearFragment m ν) Q m.electrons <
      ∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons)
    {η : ℝ} (hη : 0 < η) (hηSmall : η ≤ 1 / 16)
    (hηCharge : 4 * η * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) ≤ 1 / 8) :
    ∃ R γ : ℝ, 1 ≤ R ∧ 0 < γ ∧ ∀ r ≥ R, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      (Pairwise fun j k => r ≤ dist (c j) (c k)) →
      (∃ j k, j ≠ k ∧ dist (c j) (c k) = r) →
      ∀ h : ℝ, groundEnergy m Y < h →
      let s := r ^ (1 / 24 : ℝ)
      1 ≤ s ∧ s ^ (24 : ℕ) = r ∧
      ∃ (W : Configuration m) (d : ι → Spatial) (q : ElectronAllocation ι m.electrons) (a b : ι),
        let charge (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
        (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
        (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) =
          fragmentThreshold (nuclearFragment m ν) Q m.electrons ∧
        a ≠ b ∧ charge a ≠ 0 ∧
        (∀ j k, j ≠ k → ¬ (j = a ∧ k = b) → ¬ (j = b ∧ k = a) →
          s ^ (24 : ℕ) / 4 ≤ dist (d j) (d k)) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
        ((charge a * charge b < 0 ∧ dist (d a) (d b) = s) ∨
          (charge b = 0 ∧ (Pairwise fun j k => s / 2 ≤ dist (d j) (d k)) ∧
            dist (d a) (d b) ≤ 2 * s ∧ (∀ j, dist (W.val j) (d (ν j)) ≤ 4 * Real.sqrt s) ∧
            ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) d q),
              closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < h - γ / s ^ (6 : ℕ))) := by
  obtain ⟨R₀, hR₀, hContact⟩ := exists_fixedShape_chargedOptimal_power_contact
    m ν hν hn Q hNeutral hη hηSmall hηCharge
  obtain ⟨S, γ, hS, hγ, hBuffer⟩ := exists_fixedShape_closeContact_buffer_and_cutoff m ν hν hn Q
  have hPowLimit : Tendsto (fun r : ℝ => r ^ (1 / 24 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨R₁, hLarge⟩ := eventually_atTop.mp (hPowLimit.eventually (eventually_ge_atTop S))
  let R := max R₀ R₁
  refine ⟨R, γ, hR₀.trans (le_max_left _ _), hγ, ?_⟩
  intro r hr Y c hShape hSep hClosest h hStrict s
  have hr₀ : R₀ ≤ r := (le_max_left _ _).trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le (hR₀.trans hr₀)
  have hsLarge : S ≤ s := hLarge r ((le_max_right _ _).trans hr)
  have hs₄ : 4 ≤ s := hS.trans hsLarge
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 4).trans hs₄
  have hs₀ : 0 ≤ s := zero_le_one.trans hs₁
  have hsPower : s ^ (24 : ℕ) = r := by
    change (r ^ (1 / 24 : ℝ)) ^ (24 : ℕ) = r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrPos.le]
    norm_num
  obtain ⟨W, d, q, a, b, hW, hOptimal, hab, ha, hSign, hTouch, hFar, hNuc, hPath, u, hu, hm, hE⟩ :=
    hContact r hr₀ Y c hShape hSep hClosest h hStrict
  have hFarInput (j k : ι) (hjk : j ≠ k) (h₁ : ¬ (j = a ∧ k = b)) (h₂ : ¬ (j = b ∧ k = a)) :
      s ^ (24 : ℕ) / 2 - s ≤ dist (d j) (d k) := hsPower.symm ▸ hFar j k hjk h₁ h₂
  refine ⟨hs₁, hsPower, ?_⟩
  rcases hSign with hOpp | hbNeutral
  · refine ⟨W, d, q, a, b, hW, hOptimal, hab, ha, ?_, hPath, Or.inl ⟨hOpp, hTouch⟩⟩
    intro j k hjk h₁ h₂
    have hLower : 4 * s ≤ s ^ (24 : ℕ) := by
      have h := mul_le_mul_of_nonneg_right hs₄ hs₀
      rw [← pow_two] at h
      exact h.trans (pow_le_pow_right₀ hs₁ (by decide : (2 : ℕ) ≤ 24))
    linarith only [hFarInput j k hjk h₁ h₂, hLower]
  obtain ⟨W', d', hW', hSep', hPair, hFar', hNuc', hPath', v, hv, hvM, hvE⟩ :=
    hBuffer s hsLarge W d hW a b hab hTouch hFarInput q hOptimal (η * s) h
      (by linarith only [mul_le_mul_of_nonneg_right hηSmall hs₀])
      u hu hm hE
  exact ⟨W', d', q, a, b, hW', hOptimal, hab, ha, hFar', hPath.trans hPath',
    Or.inr ⟨hbNeutral, hSep', hPair, hNuc', v, hv, hvM, hvE⟩⟩

end Isomerization
