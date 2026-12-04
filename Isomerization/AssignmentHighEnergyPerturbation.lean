import Isomerization.OccupationTrueEnergyCutoffPerturbation
import Isomerization.GroundKineticFamily

noncomputable section
namespace Isomerization

private theorem groundFinrank_pos (m : Molecule) (Y : Configuration m) {n : ℕ}
    (hn : n ≤ m.electrons) : 0 < Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y n) := by
  let K := coulombHamiltonianGroundEigenspace m Y n
  letI : FiniteDimensional ℂ K := finiteDimensional_coulombHamiltonianGroundEigenspace_of_le_charge m Y hn
  obtain ⟨f, hf, hfG⟩ := coulombHamiltonian_groundEigen_of_le_charge m Y hn
  have hfK : f ∈ K := hfG
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨a, ha, hsf⟩ := Module.finrank_eq_zero_iff.mp h (⟨f, hfK⟩ : K)
  have hzero : a • f = 0 := congrArg Subtype.val hsf
  have h' : f = 0 := calc
    f = a⁻¹ • (a • f) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = 0 := by rw [hzero, smul_zero]
  simp only [h', norm_zero, zero_ne_one] at hf

set_option maxHeartbeats 2000000 in
/-- A product basis lift exists at every translated configuration. It supplies
the normalized trial used to bound the physical perturbation at the actual
occupation ground energy with the gap budget of the high block. -/
theorem exists_assignmentHighEnergyPerturbation
    {n : ℕ} (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons)
    {g : ℝ} (hg : 0 < g) :
    ∃ I r₀ : ℝ, 0 ≤ I ∧ ∀ (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ),
      r₀ ≤ r → ‖e‖ = 1 → c true - c false = r • e →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10) →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      let q := clusterAssignmentAllocation σ
      let δ := clusterCrossNormBound m n (r / 2) + |closedDirichletGroundEnergy m Y
        (clusterOccupationSector (r / 10) c q) - clusterOccupationThreshold m Y ν q|
      δ ≤ g / 4 ∧ δ ≤ I * r⁻¹ := by
  let S := electronicRegionIndices (some ∘ σ) false
  obtain ⟨A, B, hA, hB, hTrial⟩ :=
    exists_occupationBasisCutoff_trueEnergy_perturbation m ν S Z₁ Z₂ hn₁ hZ₁ hn₂ hZ₂
  let I := 2 * ((n : ℝ) + (m.electrons : ℝ)) ^ 2 + A
  let r₀ := max 5 (max (2 * B / (4 / 5)) (2 * I / (g / 2)))
  refine ⟨I, r₀, by dsimp only [I]; positivity, ?_⟩
  intro c Y e r hr he hsep hY hY₁ hY₂
  have hr₅ : (5 : ℝ) ≤ r := (le_max_left _ _).trans hr
  have hRadius : 2 * B ≤ (4 / 5 : ℝ) * r := by
    have h := (le_max_left (2 * B / (4 / 5)) (2 * I / (g / 2))).trans ((le_max_right 5 _).trans hr)
    exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 4 / 5)).mp h
  have hLarge : 2 * I / (g / 2) ≤ r := (le_max_right _ _).trans ((le_max_right 5 _).trans hr)
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := translate m₁ (c false) Z₁
  let Y₂ := translate m₂ (c true) Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
  let i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)) :=
    ⟨0, groundFinrank_pos m₁ Y₁ hZ₁⟩
  let j : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))) :=
    ⟨0, groundFinrank_pos m₂ Y₂ hZ₂⟩
  obtain ⟨p, hp⟩ := exists_fullProductGroundBasisFamilyLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hData := hTrial Y c e hr₅ hRadius he hsep hY hY₁ hY₂ (clusterAssignmentAllocation σ) σ rfl rfl
    hb₁ hb₂ i j (p (i, j)) (hp (i, j))
  exact ⟨(hData.2.2 (half_pos hg) hLarge).trans_eq (by ring), hData.2.1⟩

end Isomerization
