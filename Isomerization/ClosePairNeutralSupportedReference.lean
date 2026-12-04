import Isomerization.ClosePairNeutralSectorReference
import Isomerization.DirichletGroundState
import Isomerization.DirichletOccupationCutoff
import Isomerization.RigidAssignmentTrialEnergies
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped BigOperators Topology

noncomputable section
set_option warningAsError true
namespace Isomerization

open private rotateConfiguration_one from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
/-- An optimal neutral pair has an actual normalized trial with the
inverse-sixth reference margin, supported in its two prescribed neutral
balls. The ball radius is proportional to the sixteenth root of separation. -/
theorem exists_closePair_neutral_supported_reference (m : Molecule)
    (ν : Fin m.nuclei → Bool) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei) (κ : ℝ) (hκ : 0 < κ)
    (hOpt : fragmentThreshold (nuclearFragment m ν) Q m.electrons =
      ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) :
    ∃ δ Z : ℝ, 0 < δ ∧ 1 ≤ Z ∧ ∀ z ≥ Z,
      ∃ e : {e : Spatial // ‖e‖ = 1},
        ∀ (Y : Configuration m) (c : Bool → Spatial),
          c true - c false = z ^ (16 : ℕ) • e.val →
          (∀ a, nuclearFragmentConfiguration m Y ν a =
            translate (nuclearFragment m ν a) (c a) (Q a)) →
          ∃ u ∈ closedDirichletFormDomain
              (clusterOccupationSector (4 * (κ * z)) c (neutralFragmentAllocation m ν)),
            closedMass u = 1 ∧
            closedFragmentEnergyForm m Y m.electrons u <
              fragmentThreshold (nuclearFragment m ν) Q m.electrons - δ / z ^ (96 : ℕ) := by
  classical
  obtain ⟨σ, hσ, hn, _, _, h₁, h₂⟩ := exists_neutralClusterAssignment m ν hNuc₁ hNuc₂
  obtain ⟨γ, R, hγ, _, hReference⟩ :=
    exists_closePair_neutralSector_reference_margin m ν Q hNuc₁ hNuc₂ σ hσ h₁ h₂
  obtain ⟨R₁, _, hNonempty⟩ := exists_assignmentTrialEnergies_nonempty_rigid_uniform m ν σ (Q false) (Q true)
  obtain ⟨a, S, R₀, t₀, C, ε, ha, _, _, _, _, hε, hCut⟩ :=
    uniform_nearOptimalAllocation_dirichlet_cutoff_trial_on_compact m ν hn le_rfl
      (K := {Q}) isCompact_singleton (singleton_nonempty Q)
  have hLimit : Tendsto (fun z : ℝ => z ^ (96 : ℕ) * Real.exp (-(a * κ) * z) * C) atTop (𝓝 0) := by
    simpa only [show (96 : ℝ) = ((96 : ℕ) : ℝ) from rfl, Real.rpow_natCast, zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 96 (a * κ) (mul_pos ha hκ)).mul_const C
  have hLarge : ∀ᶠ z : ℝ in atTop, 1 ≤ z ∧ 40 * κ ≤ z ∧ t₀ / κ ≤ z ∧ S ≤ z ∧
      10 * R₀ ≤ z ∧ R ≤ z ∧ R₁ ≤ z ∧ z ^ (96 : ℕ) * Real.exp (-(a * κ) * z) * C < γ / 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (40 * κ),
      eventually_ge_atTop (t₀ / κ), eventually_ge_atTop S, eventually_ge_atTop (10 * R₀),
      eventually_ge_atTop R, eventually_ge_atTop R₁,
      hLimit.eventually (eventually_lt_nhds (half_pos hγ))] with z hOne hRoom hCut hS hR₀ hR hR₁ hLoss
    exact ⟨hOne, hRoom, hCut, hS, hR₀, hR, hR₁, hLoss⟩
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hLarge
  refine ⟨γ / 2, max 1 Z, half_pos hγ, le_max_left _ _, fun z hz => ?_⟩
  obtain ⟨hz₁, hzRoom, hzCut, hzS, hzR₀, hzR, hzR₁, hzLoss⟩ := hZ z ((le_max_right _ _).trans hz)
  let r := z ^ (16 : ℕ)
  let t := κ * z
  have hzPos : 0 < z := zero_lt_one.trans_le hz₁
  have hzr : z ≤ r := calc
    z = z ^ (1 : ℕ) := (pow_one z).symm
    _ ≤ r := pow_le_pow_right₀ hz₁ (by decide)
  have hrPos : 0 < r := hzPos.trans_le hzr
  have htCut : t₀ ≤ t := by
    change t₀ ≤ κ * z
    rw [mul_comm]
    exact (div_le_iff₀ hκ).mp hzCut
  have htRoom : 4 * t ≤ r / 10 := by
    have hSq : z ^ (2 : ℕ) ≤ r := pow_le_pow_right₀ hz₁ (by decide)
    have hMul := mul_le_mul_of_nonneg_right hzRoom hzPos.le
    dsimp only [t] at *
    nlinarith only [hSq, hMul]
  obtain ⟨e, he⟩ := hReference r (hzR.trans hzr)
  refine ⟨e, fun Y c hSep hShape => ?_⟩
  let q := neutralFragmentAllocation m ν
  let A := clusterOccupationSector (r / 10) c q
  have hNe : (dirichletTrialEnergies m Y A).Nonempty := by
    simpa only [A, q, hσ, rotateConfiguration_one] using
      hNonempty 1 1 c Y e.val r (hzR₁.trans hzr) e.property hSep
        (by simpa only [rotateConfiguration_one] using hShape false)
        (by simpa only [rotateConfiguration_one] using hShape true)
  have hBounded : Bornology.IsBounded A := by
    apply (multiClusterInteriorRegion_isBounded (n := m.electrons) _ c).subset
    intro x hx
    obtain ⟨η, _, hη⟩ := (mem_clusterOccupationSector (r / 10) c q x).mp hx
    exact (mem_multiClusterInteriorRegion (r / 10) c x).mpr fun i => ⟨η i, hη i⟩
  obtain ⟨w, hw, hwM, hwE⟩ := exists_closedDirichlet_groundMinimizer m Y hBounded hNe
  have hDist : dist (c true) (c false) = r := by
    rw [dist_eq_norm, show c true - c false = r • e.val from hSep, norm_smul,
      Real.norm_eq_abs, abs_of_pos hrPos, e.property, mul_one]
  have hPair : Pairwise fun i j : Bool => r ≤ dist (c i) (c j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · rw [dist_comm, hDist]
    · rw [hDist]
    · exact (hij rfl).elim
  have hAllocation : (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
      fragmentThreshold (nuclearFragment m ν) Q m.electrons + ε := by
    change (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons) ≤ _
    rw [← hOpt]
    exact le_add_of_nonneg_right hε.le
  have hRadius : R₀ ≤ r / 10 := by linarith only [hzR₀.trans hzr]
  obtain ⟨u, hu, hMass, _, hEnergy, _⟩ := hCut Q (mem_singleton Q) Y c hShape
    (fun i j hij => (hzS.trans hzr).trans (hPair hij)) (r / 10) hRadius
    (fun i j hij => (show 4 * (r / 10) ≤ r by linarith only [hrPos]).trans (hPair hij))
    q hAllocation w hw hwM hwE t htCut htRoom
  have hPower : r ^ (6 : ℕ) = z ^ (96 : ℕ) := by
    simp only [r, ← pow_mul]
  have hLoss : C * Real.exp (-a * t) < (γ / 2) / z ^ (96 : ℕ) := by
    apply (lt_div_iff₀ (pow_pos hzPos _)).mpr
    rw [show -a * t = -(a * κ) * z by dsimp [t]; ring]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hzLoss
  have hRef := he Y c hSep hShape
  rw [hPower, ← hOpt] at hRef
  change closedFragmentEnergyForm m Y m.electrons u ≤
    closedDirichletGroundEnergy m Y A + C * Real.exp (-a * t) at hEnergy
  have hHalf : γ / z ^ (96 : ℕ) = 2 * ((γ / 2) / z ^ (96 : ℕ)) := by ring
  rw [hHalf] at hRef
  exact ⟨u, hu, hMass, by linarith only [hEnergy, hRef, hLoss]⟩

end Isomerization
