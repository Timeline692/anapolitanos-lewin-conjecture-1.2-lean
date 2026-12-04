import Isomerization.ClosePairSpectatorRawFirstContact
import Isomerization.NeutralThreeFragmentRawReferenceBudget

open Metric Set
open scoped BigOperators ContDiff

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The literal normalized grouped trial at the exact reference
first contact. The shape, supports and energy bounds use the same
nuclear configuration throughout. -/
def NeutralThreeRawReferenceAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (i j k : ι) (S : Finset (Fin m.electrons)) (τ : Fin S.card → Bool)
    (δ z : ℝ) (b : ι) (W : Configuration m) (d : ι → Spatial) : Prop :=
  let M := nuclearSubset m ν {i, j}
  let P := nuclearSubsetConfiguration m W ν {i, j}
  let N := nuclearFragment m ν k
  let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
  let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  let σ := closePairSpectatorFineAssignment i j k S τ
  let g (a : ι) : Bool := decide (a = k)
  (b = i ∨ b = j) ∧ (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
  dist (d i) (d j) = z ^ (16 : ℕ) ∧ dist (d k) (d b) = z ∧
  (∀ a ≠ k, z ≤ dist (d k) (d a)) ∧
  (∀ l, dist (W.val l) (d (ν l)) ≤ z / 32) ∧
  clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
  S = electronicRegionIndices (some ∘ (g ∘ σ)) false ∧
  ∃ (u : Spinor S.card) (v : Spinor (m.electrons - S.card)),
    let ψ := clusterProduct S u v
    unnormalizedFragmentEnergyForm m W m.electrons ψ < E - δ / z ^ (96 : ℕ) ∧
    (∀ t x, ψ t x ≠ 0 → x ∈ clusterAssignmentCell (z / 32) d σ) ∧
    testState v ∧
    fragmentEnergyForm N (nuclearFragmentConfiguration m W ν k) (m.electrons - S.card) v <
      F k + (δ / 2) / z ^ (96 : ℕ) ∧
    (∀ t x, v t x ≠ 0 → ∀ l, dist (x l) (d k) < z / 32) ∧
    ∃ hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t),
      mass u = 1 ∧
      (∀ t x, u t x ≠ 0 → x ∈ clusterAssignmentCell (z / 32) (d ∘ closePairFragmentLabel i j) τ) ∧
      ∃ old : FermionFormCore S.card,
        mass old.val = 1 ∧
        fragmentEnergyForm M P S.card u = fragmentEnergyForm M P S.card old.val ∧
        fragmentEnergyForm M P S.card old.val < F i + F j - 2 * δ / z ^ (96 : ℕ) ∧
        (∀ t x, old.val t x ≠ 0 → x ∈ clusterOccupationSector (z / 32) (d ∘ closePairFragmentLabel i j)
          (clusterAssignmentAllocation τ)) ∧
        smoothSpinorAmbientL2 u hu =
          (Real.sqrt (occupationAssignmentCellCount (clusterAssignmentAllocation τ) : ℝ) : ℂ) •
            occupationAssignmentPhysicalComponent (z / 32) (d ∘ closePairFragmentLabel i j) τ
              (formEmbedding S.card (formCoreToClosure S.card old))

open private sum_three_reference_labels from Isomerization.NeutralThreeFragmentReferenceContact in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 16000000 in
/-- The raw first-contact ray uses one fixed electronic splitting and
assignment, chosen before the scale or nuclear configuration. -/
theorem exists_neutralThreeFragment_reference_raw_first_contact
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let M := nuclearSubset m ν {i, j}
    let N := nuclearFragment m ν k
    let q := neutralFragmentAllocation m ν
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
    ∃ (S : Finset (Fin m.electrons)) (τ : Fin S.card → Bool) (δ Z L : ℝ),
      S.card = M.electrons ∧ m.electrons - S.card = N.electrons ∧
      (∀ a, (clusterAssignmentAllocation τ).val a = q.val (closePairFragmentLabel i j a)) ∧
      0 < δ ∧ 1 ≤ Z ∧ 1 ≤ L ∧ ∀ z ≥ Z, ∃ e : {e : Spatial // ‖e‖ = 1},
        ∀ (Y : Configuration m) (c : ι → Spatial), (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
          c j - c i = z ^ (16 : ℕ) • e.val →
          L * z ^ (96 : ℕ) ≤ dist (c i) (c k) → L * z ^ (96 : ℕ) ≤ dist (c j) (c k) →
          groundEnergy M (nuclearSubsetConfiguration m Y ν {i, j}) < F i + F j ∧
          ∃ (b : ι) (W : Configuration m) (d : ι → Spatial),
            JoinedIn {X | groundEnergy m X < E - δ / z ^ (96 : ℕ)} Y W ∧
            NeutralThreeRawReferenceAt m ν Q i j k S τ δ z b W d := by
  intro M N q E F
  classical
  let τN := nuclearSubsetInsertLabel m ν i {j}
  let p := neutralFragmentAllocation M τN
  have hCount : M.electrons + N.electrons = m.electrons := by
    rw [nuclearSubsetPair_electrons_eq m ν hij]
    change (nuclearFragment m ν i).electrons + (nuclearFragment m ν j).electrons +
      (nuclearFragment m ν k).electrons = m.electrons
    rw [← sum_three_reference_labels hij hik hjk hCover (fun a => (nuclearFragment m ν a).electrons),
      sum_nuclearFragment_electrons m ν]
  have hNP : M.electrons ≤ (Finset.univ : Finset (Fin m.electrons)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using (show M.electrons ≤ m.electrons by omega)
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hNP
  have hNS : m.electrons - S.card = N.electrons := by omega
  have hOcc (a : Bool) : p.val a = q.val (closePairFragmentLabel i j a) := by
    obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hij
    exact (electrons_reindex_nuclei _ _ (ρ a) (fun l => congrArg m.charge (hρ a l))).symm
  let pS : ElectronAllocation Bool S.card := ⟨p.val, p.property.trans hS.symm⟩
  obtain ⟨τ, hτ⟩ := exists_clusterAssignmentAllocation_eq pS
  have hCounts (a : Bool) : (clusterAssignmentAllocation τ).val a = q.val (closePairFragmentLabel i j a) :=
    (congrArg (fun q : ElectronAllocation Bool S.card => q.val a) hτ).trans (hOcc a)
  obtain ⟨δ, Z, L, hδ, hZ, hL, hRay⟩ :=
    exists_neutralThreeFragment_reference_raw_entrance_budget m ν hν hij hik hjk hCover Q hOpt
  refine ⟨S, τ, δ, Z, L, hS, hNS, hCounts, hδ, hZ, hL, fun z hz => ?_⟩
  have hz₁ : 1 ≤ z := hZ.trans hz
  have hz₀ : 0 < z := zero_lt_one.trans_le hz₁
  let r := z / 32
  let D := L * z ^ (96 : ℕ)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hRoom : 4 * r < z := by dsimp only [r]; linarith
  have hD : 0 < D := mul_pos (zero_lt_one.trans_le hL) (pow_pos hz₀ _)
  obtain ⟨e, hDir⟩ := hRay z hz
  refine ⟨e, fun Y c hY hSep hIK hJK => ?_⟩
  have hPairDist : dist (c i) (c j) = z ^ (16 : ℕ) := by
    rw [dist_comm, dist_eq_norm, hSep, norm_smul, Real.norm_of_nonneg (pow_nonneg hz₀.le _), e.property, mul_one]
  have hPairLong : z ≤ dist (c i) (c j) := by
    rw [hPairDist]
    simpa only [pow_one] using pow_le_pow_right₀ hz₁ (by decide : 1 ≤ (16 : ℕ))
  have hLong : z ≤ D := calc
    z = z ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ z ^ (96 : ℕ) := pow_le_pow_right₀ hz₁ (by decide)
    _ = 1 * z ^ (96 : ℕ) := (one_mul _).symm
    _ ≤ D := mul_le_mul_of_nonneg_right hL (pow_nonneg hz₀.le _)
  have hFine (u v : ι) (huv : u ≠ v) : z ≤ dist (c u) (c v) := by
    rcases hCover u with hu | hu | hu <;> rcases hCover v with hv | hv | hv
    all_goals try exact (huv (hu.trans hv.symm)).elim
    · rw [hu, hv]; exact hPairLong
    · rw [hu, hv]; exact hLong.trans hIK
    · rw [hu, hv, dist_comm (c j) (c i)]; exact hPairLong
    · rw [hu, hv]; exact hLong.trans hJK
    · rw [hu, hv, dist_comm (c k) (c i)]; exact hLong.trans hIK
    · rw [hu, hv, dist_comm (c k) (c j)]; exact hLong.trans hJK
  obtain ⟨hNuc, hOldPair, ψ, χ, hψ, hχ, hψSupp, hχSupp, hψE, hχE, hBudget⟩ :=
    hDir Y c hY hSep hIK hJK
  let old : FermionFormCore M.electrons := ⟨ψ, hψ.1, hψ.2.1⟩
  obtain ⟨b, v', W, hb, hMove, hCore, hWNuc, hAllNear, hTouch, hPath, hPayload⟩ :=
    neutralClosePairSpectator_reaches_raw_first_contact_of_supported_factors m Y ν hij hik hjk hCover
      c q p hOcc rfl S hS hNS τ hCounts (sub_self _) hr hRoom hD (hRoom.le.trans hLong)
      (fun a b hab => hRoom.le.trans (hFine a b hab)) (fun a ha => hFine k a ha.symm)
      hIK hJK hNuc old χ hψ.2.2 hχ hψSupp hχSupp hBudget
  obtain ⟨u, v, hσ, hSelect, hRaw, hSupp, hv, hu, huM, huE, hvE, huSupp, hvSupp, oldF, hOldFM,
    hOldFSupp, hOldFE, hRep⟩ := hPayload
  let d := ionicMovedCentres c k v'
  have hW : (W, d) ∈ fixedShapeCentreLayouts m ν Q :=
    fixedShapeCentreLayouts_ionicMoved m ν Q Y W c k v' hY hMove
  have hdi : d i = c i := by simp [d, ionicMovedCentres, hik]
  have hdj : d j = c j := by simp [d, ionicMovedCentres, hjk]
  have hDist : dist (d i) (d j) = z ^ (16 : ℕ) := by rw [hdi, hdj, hPairDist]
  have hOldNew : fragmentEnergyForm M (nuclearSubsetConfiguration m W ν {i, j}) S.card oldF.val <
      F i + F j - 2 * δ / z ^ (96 : ℕ) := by
    rw [hCore, hOldFE]
    exact hψE
  have hSame : fragmentEnergyForm M (nuclearSubsetConfiguration m W ν {i, j}) S.card u =
      fragmentEnergyForm M (nuclearSubsetConfiguration m W ν {i, j}) S.card oldF.val := by
    rw [hCore, huE, hOldFE]
  have hSpectator : fragmentEnergyForm N (nuclearFragmentConfiguration m W ν k) (m.electrons - S.card) v <
      F k + (δ / 2) / z ^ (96 : ℕ) := by
    rw [hvE]
    exact hχE
  exact ⟨hOldPair, b, W, d, hPath, hb, hW, hDist, hTouch, hAllNear, hWNuc, hσ, hSelect,
    u, v, hRaw, hSupp, hv, hSpectator, hvSupp, hu, huM, huSupp, oldF, hOldFM, hSame, hOldNew, hOldFSupp, hRep⟩

end Isomerization
