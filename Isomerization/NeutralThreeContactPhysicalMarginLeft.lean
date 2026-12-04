import Isomerization.NeutralThreeFragmentRawReference
import Isomerization.ClosePairContactEnsembleMargin
import Isomerization.ClosePairGroundEnsembleProjection
import Isomerization.ClosePairRawContactNearBudget
import Isomerization.ClosePairSmoothContactBudget
import Isomerization.FineOccupationAmbientContact
import Isomerization.SingleFragmentNormalizedGroundProjection
import Isomerization.OccupationSchurScalars

open Filter MeasureTheory Set
open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

private theorem mem_ambient_groundBasis_span_of_configuration_eq {n : ℕ}
    (m : Molecule) (X Y : Configuration m) (h : X = Y)
    (hX : FragmentBindingCondition m X n) (hY : FragmentBindingCondition m Y n)
    (u : FermionAmbientL2 n)
    (hu : u ∈ Submodule.span ℂ (Set.range (fun j => (coulombGroundBasisVectorOfBinding m Y hY j).val))) :
    u ∈ Submodule.span ℂ (Set.range (fun j => (coulombGroundBasisVectorOfBinding m X hX j).val)) := by
  subst Y
  exact hu

open private sum_three_reference_labels from Isomerization.NeutralThreeFragmentReferenceContact in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 38000000 in
/-- If the spectator contacts the first member of the old pair, its new
pair acquires a strict inverse-sixth Dirichlet margin at the exact contact
configuration. The constants are uniform in the contact state and direction. -/
theorem exists_neutralThreeContact_physical_margin_left
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ l, Configuration (nuclearFragment m ν l)) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a, a = i ∨ a = j ∨ a = k)
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (S : Finset (Fin m.electrons)) (τ : Fin S.card → Bool)
    (hN₂ : m.electrons - S.card = (nuclearFragment m ν k).electrons)
    (hCounts : ∀ l, (clusterAssignmentAllocation τ).val l = (nuclearFragment m ν (closePairFragmentLabel i j l)).electrons)
    (δold : ℝ) (hδold : 0 < δold) :
    let N := nuclearSubset m ν {i, k}
    let μ := nuclearSubsetInsertLabel m ν i {k}
    let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
    ∃ δ R : ℝ, 0 < δ ∧ 1 ≤ R ∧ ∀ z ≥ R, ∀ W d,
      NeutralThreeRawReferenceAt m ν Q i j k S τ δold z i W d →
      closedDirichletGroundEnergy N (nuclearSubsetConfiguration m W ν {i, k})
        (clusterOccupationSector (z / 10) (d ∘ closePairFragmentLabel i k) (neutralFragmentAllocation N μ)) ≤
        F i + F k - 2 * δ / z ^ (6 : ℕ) := by
  intro N μ F
  classical
  let n := m.electrons
  let M := nuclearSubset m ν {i, j}
  let νOld := nuclearSubsetInsertLabel m ν i {j}
  let O := nuclearFragment m ν k
  let T := electronicRegionIndices (some ∘ τ) false
  let q := clusterAssignmentAllocation τ
  let σ := closePairSpectatorFineAssignment i j k S τ
  let g (l : ι) : Bool := decide (l = k)
  have hg (l : ι) : g l = true ↔ l = k := by simp [g]
  let A (l : ι) := 2 * ((nuclearFragment m ν l).electrons : ℝ)
  have hA (l : ι) : 0 ≤ A l := by dsimp only [A]; positivity
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hij
  obtain ⟨ρ', hρ'⟩ := exists_nuclearSubsetPair_reindex m ν hik
  let H := closePairShapeRestriction m ν i j ρ Q
  let K := closePairShapeRestriction m ν i k ρ' Q
  have hOldElec (b : Bool) : (nuclearFragment M νOld b).electrons =
      (nuclearFragment m ν (closePairFragmentLabel i j b)).electrons :=
    (electrons_reindex_nuclei _ _ (ρ b) (fun l => congrArg m.charge (hρ b l))).symm
  have hNewElec (b : Bool) : (nuclearFragment N μ b).electrons =
      (nuclearFragment m ν (closePairFragmentLabel i k b)).electrons :=
    (electrons_reindex_nuclei _ _ (ρ' b) (fun l => congrArg m.charge (hρ' b l))).symm
  have hNuc (b : Bool) : 0 < (nuclearFragment N μ b).nuclei := by
    have hc := Fintype.card_congr (ρ' b)
    simp only [Fintype.card_fin] at hc
    rw [hc]
    obtain ⟨l, hl⟩ := hν (closePairFragmentLabel i k b)
    exact Finset.card_pos.mpr ⟨l, (mem_nuclearFragmentIndices _ _ _ _).mpr hl⟩
  have ht₁ : T.card = (nuclearFragment M νOld false).electrons :=
    (electronicRegionIndices_some_comp_card τ false).trans ((hCounts false).trans (hOldElec false).symm)
  have ht₂ : S.card - T.card = (nuclearFragment M νOld true).electrons :=
    (twoFragment_assignment_cards τ q rfl T rfl).2.trans ((hCounts true).trans (hOldElec true).symm)
  have hOldG (b : Bool) : fragmentGroundEnergy (nuclearFragment M νOld b) (H b)
      (nuclearFragment M νOld b).electrons = F (closePairFragmentLabel i j b) := by
    rw [hOldElec]
    exact (fragmentGroundEnergy_reindex_nuclei _ _ (H b) (Q (closePairFragmentLabel i j b))
      (ρ b) (fun l => congrArg m.charge (hρ b l)) (fun _ => rfl) _).symm
  have hNewG (b : Bool) : fragmentGroundEnergy (nuclearFragment N μ b) (K b)
      (nuclearFragment N μ b).electrons = F (closePairFragmentLabel i k b) := by
    rw [hNewElec]
    exact (fragmentGroundEnergy_reindex_nuclei _ _ (K b) (Q (closePairFragmentLabel i k b))
      (ρ' b) (fun l => congrArg m.charge (hρ' b l)) (fun _ => rfl) _).symm
  obtain ⟨g₁, hg₁, hProject⟩ := exists_closePair_normalized_ambientGroundEnsemble_near M νOld H τ ht₁.le ht₂.le
  let hbO := fragmentBindingCondition_of_le_charge O (Q k) hN₂.le
  obtain ⟨g₂, hg₂, hSpectator⟩ := exists_singleFragment_normalized_ambientGround_near O (Q k) hbO
  let β := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace
    (nuclearFragment M νOld true) (H true) (S.card - T.card)))
  let C₀ := 16 * (S.card : ℝ) * (M.electrons : ℝ) + 4 * A j * A k
  let C₁ := ((S.card : ℝ) + (M.electrons : ℝ)) ^ 2 / g₁
  let C₂ := (δold / 2) / g₂
  let C := C₀ + 2 * (4 * A i * A k) * (Real.sqrt C₁ + Real.sqrt C₂)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨σ', hσ', _, _, _, hs₁, hs₂⟩ := exists_neutralClusterAssignment N μ (hNuc false) (hNuc true)
  let T' := electronicRegionIndices (some ∘ σ') false
  have hL : T.card = T'.card := ht₁.trans ((hOldElec false).trans ((hNewElec false).symm.trans hs₁.symm))
  have hR : n - S.card = N.electrons - T'.card := hN₂.trans ((hNewElec true).symm.trans hs₂.symm)
  obtain ⟨δ, R₀, hδ, hR₀, hMargin⟩ := exists_closePair_contact_margin_of_smoothAssignedPairCross
    (n := n) (β := β) m ν hik K (hNuc false) (hNuc true) σ' hσ' hs₁ hs₂ C hC
  let R := max R₀ (max 2 (max (C₁ + 1) (C₂ + 1)))
  refine ⟨δ, R, hδ, hR₀.trans (le_max_left _ _), ?_⟩
  intro z hz W d hPacket
  have hz₁ : 1 ≤ z := (hR₀.trans (le_max_left _ _)).trans hz
  have hz₂ : 2 ≤ z := ((le_max_left (2 : ℝ) _).trans (le_max_right R₀ _)).trans hz
  have hzPos := zero_lt_one.trans_le hz₁
  have hScale (a : ℕ) (ha : 1 ≤ a) : z ≤ z ^ a := by
    simpa only [pow_one] using pow_le_pow_right₀ hz₁ ha
  have hScale16 := hScale 16 (by decide)
  have hLarger : 2 * z ≤ z ^ (16 : ℕ) := calc
    2 * z ≤ z * z := mul_le_mul_of_nonneg_right hz₂ hzPos.le
    _ = z ^ (2 : ℕ) := (pow_two _).symm
    _ ≤ _ := pow_le_pow_right₀ hz₁ (by decide)
  unfold NeutralThreeRawReferenceAt at hPacket
  obtain ⟨_, hLayout, hLong, hNear, _, hWNuc, hσ, hSelect, u, v, hFull, hSupport, hv, hvE, hvS,
    hu, huM, huS, old, hOldM, hOldEq, hOldE, hOldS, hRep⟩ := hPacket
  change clusterAssignmentAllocation σ = neutralFragmentAllocation m ν at hσ
  change S = electronicRegionIndices (some ∘ (g ∘ σ)) false at hSelect
  let W₀ := nuclearSubsetConfiguration m W ν {i, j}
  let cd := d ∘ closePairFragmentLabel i j
  let W' := nuclearSubsetConfiguration m W ν {i, k}
  let cd' := d ∘ closePairFragmentLabel i k
  let rk := z / 32
  let ℓ := z ^ (16 : ℕ)
  have hFar : ℓ / 2 ≤ dist (d j) (d k) := by
    have he := dist_triangle (d j) (d k) (d i)
    rw [dist_comm (d j) (d i), hLong, hNear] at he
    linarith only [he, hLarger]
  have hOldLayout := closePairShapeRestriction_layout m ν i j ρ hρ Q W d hLayout
  have hNewLayout := closePairShapeRestriction_layout m ν i k ρ' hρ' Q W d hLayout
  have hOldNuc (l : Fin M.nuclei) : dist (W₀.val l) (cd (νOld l)) ≤ rk := by
    let a := nuclearSubsetEmbedding m ν {i, j} l
    have hLabel : ν a = closePairFragmentLabel i j (νOld l) := by
      cases h : νOld l
      · exact (nuclearSubsetInsertLabel_eq_false m ν i {j} l).mp h
      · have hi := (nuclearSubsetInsertLabel_eq_true m ν i {j} l).mp h
        have hm := nuclearSubsetEmbedding_mem m ν {i, j} l
        exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hm).resolve_left hi)
    change dist (W.val a) (d (closePairFragmentLabel i j (νOld l))) ≤ z / 32
    rw [← hLabel]
    exact hWNuc a
  have hIsoOld : fragmentGroundEnergy (nuclearFragment M νOld false) (H false) T.card +
      fragmentGroundEnergy (nuclearFragment M νOld true) (H true) (S.card - T.card) = F i + F j := by
    rw [ht₂, ht₁, hOldG false, hOldG true]
    rfl
  have hOldThreshold : clusterOccupationThreshold M W₀ νOld q = F i + F j := by
    have hq₁ : q.val false = T.card := (electronicRegionIndices_some_comp_card τ false).symm
    have hq₂ : q.val true = S.card - T.card := (hCounts true).trans ((hOldElec true).symm.trans ht₂.symm)
    unfold clusterOccupationThreshold
    rw [Fintype.sum_bool, hq₁, hq₂, hOldLayout false, hOldLayout true, fragmentGroundEnergy_translate,
      fragmentGroundEnergy_translate, add_comm]
    exact hIsoOld
  have hOldForm : closedFragmentEnergyForm M W₀ S.card (formCoreToClosure S.card old) ≤
      fragmentGroundEnergy (nuclearFragment M νOld false) (H false) T.card +
      fragmentGroundEnergy (nuclearFragment M νOld true) (H true) (S.card - T.card) := by
    rw [closedFragmentEnergyForm_core, hIsoOld, unnormalizedFragmentEnergyForm_of_testState M W₀
      (show testState old.val from ⟨old.property.1, old.property.2, hOldM⟩)]
    exact hOldE.le.trans (sub_le_self _ (by positivity))
  have hOldDom : formCoreToClosure S.card old ∈ closedDirichletFormDomain (clusterOccupationSector rk cd q) :=
    Submodule.le_topologicalClosure _ ⟨old, hOldS, rfl⟩
  have hOldMass := (closedMass_core old).trans hOldM
  have hFour : Pairwise fun x y : Bool => 4 * rk ≤ dist (cd x) (cd y) := by
    intro x y hxy
    cases x <;> cases y
    · exact (hxy rfl).elim
    · exact (show 4 * rk ≤ ℓ by dsimp only [rk, ℓ]; linarith only [hScale16, hzPos]).trans hLong.ge
    · rw [dist_comm]; exact (show 4 * rk ≤ ℓ by dsimp only [rk, ℓ]; linarith only [hScale16, hzPos]).trans hLong.ge
    · exact (hxy rfl).elim
  have hSep : Pairwise fun x y : Bool => 2 * rk + ℓ / 2 ≤ dist (cd x) (cd y) := by
    intro x y hxy
    have h : 2 * rk + ℓ / 2 ≤ ℓ := by dsimp only [rk, ℓ]; linarith only [hScale16, hzPos]
    cases x <;> cases y
    · exact (hxy rfl).elim
    · exact h.trans hLong.ge
    · rw [dist_comm]; exact h.trans hLong.ge
    · exact (hxy rfl).elim
  have hDefect₁ : clusterCrossNormBound M S.card (ℓ / 2) / g₁ = C₁ / ℓ := by
    rw [clusterCrossNormBound_half_eq (show 0 < ℓ by dsimp only [ℓ]; positivity)]
    dsimp only [C₁]; ring
  have hC₁z : C₁ + 1 ≤ z := (le_max_left _ _).trans ((le_max_right (2 : ℝ) _).trans ((le_max_right R₀ _).trans hz))
  have hC₂z : C₂ + 1 ≤ z := (le_max_right _ _).trans ((le_max_right (2 : ℝ) _).trans ((le_max_right R₀ _).trans hz))
  have hSmall₁ : clusterCrossNormBound M S.card (ℓ / 2) / g₁ < 1 := by
    rw [hDefect₁]
    apply (div_lt_iff₀ (show 0 < ℓ by dsimp only [ℓ]; positivity)).mpr
    dsimp only [ℓ]; linarith only [hC₁z, hScale16]
  have hSmall₂ : ((δold / 2) / z ^ (96 : ℕ)) / g₂ < 1 := by
    rw [show ((δold / 2) / z ^ (96 : ℕ)) / g₂ = C₂ / z ^ (96 : ℕ) by dsimp only [C₂]; ring]
    apply (div_lt_iff₀ (pow_pos hzPos _)).mpr
    linarith only [hC₂z, hScale 96 (by decide)]
  obtain ⟨hB, U, hU, hUMass, hUNorm, hUNear⟩ := hProject W₀ cd hOldLayout rk (ℓ / 2) (by dsimp only [rk]; positivity)
    (by dsimp only [ℓ]; positivity) hSep hFour hOldNuc (formCoreToClosure S.card old) hOldDom hOldMass hOldForm hSmall₁
  let vF : FermionFormCore (n - S.card) := ⟨v, hv.1, hv.2.1⟩
  let vC := formCoreToClosure (n - S.card) vF
  have hvCM : closedMass vC = 1 := (closedMass_core vF).trans hv.2.2
  have hvCE : closedFragmentEnergyForm O (translate O (d k) (Q k)) (n - S.card) vC ≤
      fragmentGroundEnergy O (Q k) (n - S.card) + (δold / 2) / z ^ (96 : ℕ) := by
    have hSpecG : fragmentGroundEnergy O (Q k) (n - S.card) = F k := by rw [hN₂]
    rw [← hLayout k, closedFragmentEnergyForm_core, unnormalizedFragmentEnergyForm_of_testState _ _ hv, hSpecG]
    exact hvE.le
  obtain ⟨B, hBmem, hBNorm, hBNear⟩ := hSpectator (d k) vC ((δold / 2) / z ^ (96 : ℕ)) hvCM hvCE hSmall₂
  -- The remaining joins use the very same W and d with active electron set T.
  let aOld := fun l => (translateFermionL2 T.card (d i) (formEmbedding T.card
    (coulombGroundBasisFormOfBinding (nuclearFragment M νOld false) (H false)
      (fragmentBindingCondition_of_le_charge _ _ ht₁.le) l))).val
  let bOld := fun l : β => (translateFermionL2 (S.card - T.card) (d j) (formEmbedding (S.card - T.card)
    (coulombGroundBasisFormOfBinding (nuclearFragment M νOld true) (H true)
      (fragmentBindingCondition_of_le_charge _ _ ht₂.le) l))).val
  have hU' (l : β) : U l ∈ Submodule.span ℂ (Set.range aOld) := hU l
  have hB' : Orthonormal ℂ bOld := hB
  let uA := smoothSpinorAmbientL2 u hu
  let vA := (formEmbedding (n - S.card) vC).val
  let u' := ∑ l, spinorAmbientProduct T (U l) (bOld l)
  have huNear : ‖u' - uA‖ ≤ 2 * Real.sqrt (C₁ / z ^ (16 : ℕ)) := by
    rw [hDefect₁] at hUNear
    simpa only [u', uA, hRep] using hUNear
  have hvNear : ‖B - vA‖ ≤ 2 * Real.sqrt (C₂ / z ^ (96 : ℕ)) := by
    simpa only [vA, show ((δold / 2) / z ^ (96 : ℕ)) / g₂ = C₂ / z ^ (96 : ℕ) by dsimp only [C₂]; ring] using hBNear
  have huAN : ‖uA‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [show ‖uA‖ ^ 2 = mass u from smoothSpinorAmbientL2_norm_sq u hu, huM, one_pow]
  have hvAN : ‖vA‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    exact ((closedMass_eq_norm_sq_formEmbedding vC).symm.trans hvCM).trans (one_pow _).symm
  have hu'N : ‖u'‖ = 1 := hUNorm
  have hAct (l : T) : σ ((clusterInsideIndex S).symm l.val).val = i := by
    have hl : τ l.val = false := by simpa only [T, mem_electronicRegionIndices, Function.comp_apply, Option.some.injEq] using l.property
    rw [show σ _ = closePairFragmentLabel i j (τ l.val) from closePairSpectatorFineAssignment_inside i j k S τ l.val,
      hl]; rfl
  have hPart (l : {l : Fin S.card // l ∉ T}) :
      σ ((clusterInsideIndex S).symm l.val).val ≠ i ∧ σ ((clusterInsideIndex S).symm l.val).val ≠ k := by
    have hl : τ l.val = true := by
      cases he : τ l.val
      · exact (l.property (by simp [T, he])).elim
      · rfl
    rw [show σ _ = closePairFragmentLabel i j (τ l.val) from closePairSpectatorFineAssignment_inside i j k S τ l.val,
      hl]
    exact ⟨hij.symm, hjk⟩
  have hThird (l : {l : Fin n // l ∉ S}) : σ l.val = k := closePairSpectatorFineAssignment_outside i j k S τ l.property
  have hNucleus : ∀ l, dist (W.val l) (d (ν l)) ≤ z / 10 :=
    fun l => (hWNuc l).trans (by linarith only [hzPos])
  have hRawBudget := closePairRawContact_nearExpectation_le_inverseSixteenth m W ν σ d hij hik hjk hCover g hg
    z hz₁ ((dist_comm _ _).trans hNear).ge hFar hLong.ge hWNuc
  dsimp only at hRawBudget
  rw [← hSelect] at hRawBudget
  have hFullLe : unnormalizedFragmentEnergyForm m W n (clusterProduct S u v) ≤
      clusterOccupationThreshold M W₀ νOld q + fragmentGroundEnergy O (nuclearFragmentConfiguration m W ν k) (n - S.card) := by
    have hSum := (sum_three_reference_labels hij hik hjk hCover F).symm.trans hOpt
    have hSpectGround : fragmentGroundEnergy O (nuclearFragmentConfiguration m W ν k) (n - S.card) = F k := by
      rw [hLayout k, fragmentGroundEnergy_translate, hN₂]
    rw [hOldThreshold, hSpectGround, hSum]
    exact hFull.le.trans (sub_le_self _ (by positivity))
  have hNearRaw := hRawBudget hOldNuc q old u vF hu huM hv.2.2 hOldM hOldS hOldEq hSupport hFullLe
  have hAN (l : ι) : ((nuclearFragment m ν l).electrons : ℝ) + (clusterAssignmentAllocation σ).val l = A l := by
    rw [hσ]; change _ + ((nuclearFragment m ν l).electrons : ℝ) = 2 * _; ring
  have hNearAmbient :
      (∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m W ν σ x i k * ‖spinorAmbientProduct S uA vA t x‖ ^ 2) ≤
        C₀ / z ^ (16 : ℕ) := by
    have hVeq : vA = smoothSpinorAmbientL2 v hv.2.1 := by
      dsimp only [vA, vC]
      rw [formEmbedding_core]
      rfl
    have hw := smoothSpinorAmbientL2_clusterProduct_eq_ambientProduct S u v hu hv.2.1
    rw [hVeq, ← hw]
    have hExpect : (∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m W ν σ x i k *
        ‖smoothSpinorAmbientL2 (clusterProduct S u v) (clusterProduct_smooth_compact S hu hv.2.1) t x‖ ^ 2) =
        ∑ t : Spins n, ∫ x, assignedFragmentCrossCoulomb m W ν σ x i k * ‖clusterProduct S u v t x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun t _ => integral_congr_ae ?_
      filter_upwards [smoothSpinorAmbientL2_ae _ (clusterProduct_smooth_compact S hu hv.2.1) t] with x hx
      rw [hx]
    rw [hExpect]
    simpa only [C₀, hAN] using hNearRaw
  let L := clusterAssignmentCell rk cd τ
  let V := {x : Positions (n - S.card) | ∀ j, dist (x j) (d k) < rk}
  have hUS (t : Spins S.card) : ∀ᵐ x : Positions S.card ∂volume, x ∉ L → uA t x = 0 := by
    filter_upwards [smoothSpinorAmbientL2_ae u hu t] with x hx hn
    rw [show uA t x = u t x from hx]
    by_contra! h; exact hn (huS t x h)
  have hVS (t : Spins (n - S.card)) : ∀ᵐ x : Positions (n - S.card) ∂volume, x ∉ V → vA t x = 0 := by
    have h := fermionCoreToL2_coe vF t
    filter_upwards [h] with x hx hn
    rw [show vA t x = v t x from by simpa only [vA, vC, formEmbedding_core] using hx]
    by_contra! h; exact hn (hvS t x h)
  have hSm := smoothAssignedPairCross_contact_le_inverseSeventh m W ν d σ i k S T hAct hThird hz₁
    ((dist_comm _ _).trans hNear).ge hWNuc uA u' vA B huAN hu'N hvAN hBNorm hUS hVS
    (fun x => mem_closePairSpectatorFineAssignment_cell_of_split i j k d S τ rk x)
    hC₀ hC₁ hC₂ huNear hvNear hNearAmbient
  let hba := fragmentBindingCondition_of_le_charge (nuclearFragment M νOld false) (H false) ht₁.le
  let hbOld := fragmentBindingCondition_of_le_charge (nuclearFragment M νOld false)
    (nuclearFragmentConfiguration M W₀ νOld false) ht₁.le
  have hLeftCharge : T.card ≤ (nuclearFragment N μ false).electrons := hL.symm ▸ hs₁.le
  let hbNew := fragmentBindingCondition_of_le_charge (nuclearFragment N μ false) (K false) hLeftCharge
  let hbNew' := fragmentBindingCondition_of_le_charge (nuclearFragment N μ false) (K false) hs₁.le
  have hRightCharge : n - S.card ≤ (nuclearFragment N μ true).electrons := hR.symm ▸ hs₂.le
  let hcNew := fragmentBindingCondition_of_le_charge (nuclearFragment N μ true) (K true) hRightCharge
  let hcNew' := fragmentBindingCondition_of_le_charge (nuclearFragment N μ true) (K true) hs₂.le
  have hOldSpan := span_closePair_actualGround_eq_translated_newPair m ν i j i j W d Q hLayout false false
    rfl ρ hρ ρ hρ hbOld hba
  have hNewSpan := span_closePair_actualGround_eq_translated_newPair m ν i j i k W d Q hLayout false false
    rfl ρ hρ ρ' hρ' hbOld hbNew
  have hProjected (l : β) := castFermionAmbientL2_mem_translatedGroundSpan hL _ _ (d i) hbNew hbNew' (U l)
    ((hOldSpan.symm.trans hNewSpan) ▸ hU' l)
  have hbSpec : FragmentBindingCondition O (nuclearFragmentConfiguration m W ν k) (n - S.card) := by
    rw [hLayout k]
    exact fragmentBinding_translate O (Q k) (d k) hbO
  have hSpecSpan := span_original_actualGround_eq_translated_closePair m ν i k W d Q hLayout true ρ' hρ'
    hbSpec hcNew
  have hDold : B ∈ Submodule.span ℂ (Set.range (fun j =>
      (coulombGroundBasisVectorOfBinding O (nuclearFragmentConfiguration m W ν k) hbSpec j).val)) := by
    exact mem_ambient_groundBasis_span_of_configuration_eq O _ _ (hLayout k) hbSpec
      (fragmentBinding_translate O (Q k) (d k) hbO) B hBmem
  have hDnew : B ∈ Submodule.span ℂ (Set.range (fun j => (translateFermionL2 (n - S.card) (d k)
      (formEmbedding (n - S.card) (coulombGroundBasisFormOfBinding (nuclearFragment N μ true) (K true) hcNew j))).val)) :=
    hSpecSpan ▸ hDold
  have hDmem := castFermionAmbientL2_mem_translatedGroundSpan hR _ _ (d k) hcNew hcNew' B hDnew
  let e : {e : Spatial // ‖e‖ = 1} := ⟨z⁻¹ • (d k - d i), by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzPos), ← dist_eq_norm, hNear, inv_mul_cancel₀ hzPos.ne']⟩
  have hRel : d k - d i = z • e.val := by
    change _ = z • (z⁻¹ • (d k - d i))
    rw [smul_smul, mul_inv_cancel₀ hzPos.ne', one_smul]
  dsimp only at hSm
  rw [hAN i, hAN k] at hSm
  have hAt := hMargin z ((le_max_left _ _).trans hz) e W d hRel hNewLayout hNucleus σ S T hAct hPart hThird
    hL hR U bOld B hProjected hDmem hB' hUMass hBNorm hSm
  change closedDirichletGroundEnergy N W' (clusterOccupationSector (z / 10) cd' (neutralFragmentAllocation N μ)) ≤
    (∑ l, fragmentGroundEnergy (nuclearFragment N μ l) (K l) (nuclearFragment N μ l).electrons) -
      2 * δ / z ^ (6 : ℕ) at hAt
  simpa only [Fintype.sum_bool, hNewG true, hNewG false, closePairFragmentLabel, add_comm (F k) (F i)] using hAt

end Isomerization
