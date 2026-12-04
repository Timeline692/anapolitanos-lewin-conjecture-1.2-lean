import Isomerization.MultiClusterChargedPowerContact
import Isomerization.MultiClusterOptimalOccupationEntrance

open Filter Metric Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]

set_option maxHeartbeats 5500000 in
/-- A distant strict entrance in a fixed-shape channel with no optimal
neutral allocation reaches an opposite or neutral contact, with a strict
physical path carrying a normalized optimal-occupation trial. -/
theorem exists_fixedShape_chargedOptimal_power_contact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (hNeutral : fragmentThreshold (nuclearFragment m ν) Q m.electrons <
      ∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons)
    {η : ℝ} (hη : 0 < η) (hηSmall : η ≤ 1 / 16)
    (hηCharge : 4 * η * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) ≤ 1 / 8) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ≥ R, ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      (Pairwise fun j k => r ≤ dist (c j) (c k)) →
      (∃ j k, j ≠ k ∧ dist (c j) (c k) = r) →
      ∀ h : ℝ, groundEnergy m Y < h →
      let s := r ^ (1 / 24 : ℝ)
      ∃ (W : Configuration m) (d : ι → Spatial) (q : ElectronAllocation ι m.electrons) (a b : ι),
        let charge (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) - q.val j
        (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
        (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) =
          fragmentThreshold (nuclearFragment m ν) Q m.electrons ∧
        a ≠ b ∧ charge a ≠ 0 ∧ (charge a * charge b < 0 ∨ charge b = 0) ∧
        dist (d a) (d b) = s ∧
        (∀ j k, j ≠ k → ¬ (j = a ∧ k = b) → ¬ (j = b ∧ k = a) → r / 2 - s ≤ dist (d j) (d k)) ∧
        (∀ j, dist (W.val j) (d (ν j)) ≤ η * s) ∧
        JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
        ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (η * s) d q),
          closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < h := by
  obtain ⟨R₀, γ, hR₀, hγ, hEntrance⟩ :=
    exists_fixedShape_isolatedOptimal_strictOccupation_entrance m ν hν hn Q hη hηSmall
  let S := max 4 (2 * (12 * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) + γ))
  have hPowLimit : Tendsto (fun r : ℝ => r ^ (1 / 24 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨R₁, hLarge⟩ := eventually_atTop.mp (hPowLimit.eventually (eventually_ge_atTop S))
  let R := max R₀ R₁
  refine ⟨R, hR₀.trans (le_max_left _ _), ?_⟩
  intro r hr Y c hShape hc hClosest h hYStrict s
  have hrPos := zero_lt_one.trans_le (hR₀.trans ((le_max_left _ _).trans hr))
  have hsLarge : S ≤ s := hLarge r ((le_max_right _ _).trans hr)
  have hsPower : s ^ (24 : ℕ) = r := by
    change (r ^ (1 / 24 : ℝ)) ^ (24 : ℕ) = r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrPos.le]
    norm_num
  obtain ⟨hsOne, Z, c', hZShape, hZSep, hZNuc, hZPath, q, hOptimal, u, hu, hm, hUpper⟩ :=
    hEntrance r ((le_max_left _ _).trans hr) Y c hShape hc hClosest h hYStrict
  obtain ⟨a, ha⟩ := exists_charged_label_of_isolatedOptimal_occupation m ν Q q hOptimal hNeutral
  obtain ⟨b, z, W, hb, hTouch, hFar, hSign, hPlace, hPath, v, hv, hvM, hvE⟩ :=
    chargedIonicPhysical_reaches_nonrepulsive_power_contact_of_buffer m Z ν a q ha
      hη hηSmall hγ hηCharge hsLarge hsPower c' hZSep hZNuc ⟨u, hu⟩ hm hUpper
  let d := ionicMovedCentres c' a z
  have hWShape (j : ι) : nuclearFragmentConfiguration m W ν j = translate (nuclearFragment m ν j) (d j) (Q j) := by
    apply Subtype.ext
    funext i
    have hOld := congrArg (fun X : Configuration (nuclearFragment m ν j) => X.val i) (hZShape j)
    change Z.val (nuclearFragmentEmbedding m ν j i) = (Q j).val i + c' j at hOld
    change W.val (nuclearFragmentEmbedding m ν j i) = (Q j).val i + d j
    rw [hPlace, nuclearFragmentEmbedding_label m ν j i, hOld, add_assoc]
    rfl
  have hWNuc (j : Fin m.nuclei) : dist (W.val j) (d (ν j)) ≤ η * s := by
    rw [hPlace j]
    exact (dist_add_right _ _ _).trans_le (hZNuc j)
  have hStationary (j : ι) (hja : j ≠ a) : d j = c' j := by
    simp only [d, ionicMovedCentres, if_neg hja, add_zero]
  have hOther (j k : ι) (hjk : j ≠ k) (hj : ¬ (j = a ∧ k = b)) (hk : ¬ (j = b ∧ k = a)) :
      r / 2 - s ≤ dist (d j) (d k) := by
    by_cases hja : j = a
    · subst j
      exact (hFar k hjk.symm (fun he => hj ⟨rfl, he⟩)).1
    by_cases hka : k = a
    · subst k
      rw [dist_comm (d j) (d a)]
      exact (hFar j hja (fun he => hk ⟨he, rfl⟩)).1
    rw [hStationary j hja, hStationary k hka]
    exact (sub_le_self _ (zero_le_one.trans hsOne)).trans (hZSep hjk)
  exact ⟨W, d, q, a, b, hWShape, hOptimal, hb.symm, ha, hSign, hTouch, hOther, hWNuc,
    hZPath.trans hPath, v, hv, hvM, hvE⟩

end Isomerization
