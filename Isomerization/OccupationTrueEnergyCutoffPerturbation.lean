import Isomerization.OccupationCutoffNormalizedTrial
open scoped InnerProductSpace
noncomputable section
namespace Isomerization
variable {n : ℕ}

set_option maxHeartbeats 1900000 in
/-- A concrete normalized cutoff trial supplies the small perturbation at the
actual interacting energy, with constants fixed before the translations. -/
theorem exists_occupationBasisCutoff_trueEnergy_perturbation
    (m : Molecule) (ν : Fin m.nuclei → Bool) (S : Finset (Fin n))
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial)
    {r : ℝ}, 5 ≤ r → 2 * B ≤ (4 / 5 : ℝ) * r → ‖e‖ = 1 → c true - c false = r • e →
      (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10) →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      ∀ (q : ElectronAllocation Bool n) (σ : Fin n → Bool), clusterAssignmentAllocation σ = q →
      S = electronicRegionIndices (some ∘ σ) false →
      let m₁ := nuclearFragment m ν false
      let m₂ := nuclearFragment m ν true
      let Y₁ := translate m₁ (c false) Z₁
      let Y₂ := translate m₂ (c true) Z₂
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
        (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)))
        (j : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))))
        (p : fullProductFormDomain S),
        fullProductAmbientEmbedding S p = spinorAmbientProduct S
          (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val
          (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val →
        let I := 2 * ((n : ℝ) + (m.electrons : ℝ)) ^ 2 + A
        let shift := closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c q) -
          clusterOccupationThreshold m Y ν q
        let δ := clusterCrossNormBound m n (r / 2) + |shift|
        0 ≤ δ ∧ δ ≤ I * r⁻¹ ∧ ∀ {g : ℝ}, 0 < g → 2 * I / g ≤ r → δ ≤ g / 2 := by
  obtain ⟨A, B, hA, hB, hTrial⟩ :=
    @exists_occupationBasisCutoffTrial_inv_fourth n m ν S Z₁ Z₂ hn₁ hZ₁ hn₂ hZ₂
  refine ⟨A, B, hA, hB, ?_⟩
  intro Y c e r hr₅ hBR he hDist hY hY₁ hY₂ q σ hσ hS
  dsimp only
  intro hb₁ hb₂ i j p hp
  have hr₁ : 1 ≤ r := (by norm_num : (1 : ℝ) ≤ 5).trans hr₅
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hGeo := clusterAssignment_tenth_geometry c e hr he hDist
  let hd := hGeo.2.1
  let hsep := hGeo.2.2.1
  let hFour := hGeo.2.2.2.1
  obtain ⟨u, hu, hm, hExcess⟩ :=
    hTrial Y c e hr₅ hBR he hDist hY hY₁ hY₂ q σ hσ hS hb₁ hb₂ i j p hp
  have hInv : r⁻¹ ≤ 1 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hr).2 (by simpa only [one_mul] using hr₁)
  have hPow : r⁻¹ ^ 4 ≤ r⁻¹ := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hr.le)
      (pow_le_one₀ (inv_nonneg.mpr hr.le) hInv)
  have hInput := (hExcess hd hsep hY).trans
    ((mul_le_mul_of_nonneg_left hPow hA).trans_eq (div_eq_mul_inv A r).symm)
  have hBound (g : ℝ) (hg : 0 < g) :=
    clusterPerturbation_trueEnergy_tenth_le m Y ν hr c q hsep hFour hY u hu hm hA hg hInput
  exact ⟨(hBound 1 (by norm_num)).1, (hBound 1 (by norm_num)).2.1,
    fun hg hlarge => (hBound _ hg).2.2 hlarge⟩

end Isomerization
