import Isomerization.ClosePairSpectatorRawEntranceBound
import Isomerization.FineOccupationSpectatorProduct
import Isomerization.FineOccupationNormalizedRawRepresentative
import Isomerization.ClosePairFineAssignment

open Set
open scoped ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

/-- At contact, the grouped physical trial retains the normalized raw
representative of the old pair and the normalized translated spectator. -/
def ClosePairSpectatorRawContactPayload {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (Y W : Configuration m) (ν : Fin m.nuclei → ι) (a b k : ι)
    (d : ι → Spatial) (q : ElectronAllocation ι m.electrons)
    (S : Finset (Fin m.electrons)) (τ : Fin S.card → Bool) (r h oldEnergy spectatorEnergy : ℝ) : Prop :=
  let M := nuclearSubset m ν {a, b}
  let Y₀ := nuclearSubsetConfiguration m Y ν {a, b}
  let N := nuclearFragment m ν k
  let σ := closePairSpectatorFineAssignment a b k S τ
  let g (j : ι) : Bool := decide (j = k)
  let VS := nuclearFragmentConfiguration m W ν k
  ∃ (u : Spinor S.card) (v : Spinor (m.electrons - S.card)),
    let ψ := clusterProduct S u v
    clusterAssignmentAllocation σ = q ∧ S = electronicRegionIndices (some ∘ (g ∘ σ)) false ∧
    unnormalizedFragmentEnergyForm m W m.electrons ψ < h ∧
    (∀ t x, ψ t x ≠ 0 → x ∈ clusterAssignmentCell r d σ) ∧
    testState v ∧ ∃ hu : ∀ t, ContDiff ℝ ∞ (u t) ∧ HasCompactSupport (u t),
      mass u = 1 ∧
      fragmentEnergyForm M Y₀ S.card u = oldEnergy ∧
      fragmentEnergyForm N VS (m.electrons - S.card) v = spectatorEnergy ∧
      (∀ t x, u t x ≠ 0 → x ∈ clusterAssignmentCell r (d ∘ closePairFragmentLabel a b) τ) ∧
      (∀ t x, v t x ≠ 0 → ∀ j, dist (x j) (d k) < r) ∧
      ∃ oldF : FermionFormCore S.card,
        mass oldF.val = 1 ∧
        (∀ t x, oldF.val t x ≠ 0 → x ∈ clusterOccupationSector r (d ∘ closePairFragmentLabel a b)
          (clusterAssignmentAllocation τ)) ∧
        fragmentEnergyForm M Y₀ S.card oldF.val = oldEnergy ∧
        smoothSpinorAmbientL2 u hu =
          (Real.sqrt (occupationAssignmentCellCount (clusterAssignmentAllocation τ) : ℝ) : ℂ) •
            occupationAssignmentPhysicalComponent r (d ∘ closePairFragmentLabel a b) τ
              (formEmbedding S.card (formCoreToClosure S.card oldF))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
/-- An actual buffered pair and an independent spectator reach first
contact with the exact grouped raw energy carried by the same old pair
representative and just the translated spectator. -/
theorem neutralClosePairSpectator_reaches_raw_first_contact_of_supported_factors
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) {a b k : ι}
    (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) (hAll : ∀ i, i = a ∨ i = b ∨ i = k)
    (c : ι → Spatial) (q : ElectronAllocation ι m.electrons) {np ns : ℕ} (p : ElectronAllocation Bool np)
    (hOcc : ∀ j, p.val j = q.val (closePairFragmentLabel a b j)) (hkCount : ns = q.val k)
    (S : Finset (Fin m.electrons)) (hS : S.card = np) (hNS : m.electrons - S.card = ns)
    (τ : Fin S.card → Bool)
    (hCounts : ∀ j, (clusterAssignmentAllocation τ).val j = q.val (closePairFragmentLabel a b j))
    (hNeutral : ((nuclearFragment m ν k).electrons : ℝ) - q.val k = 0)
    {r s D h : ℝ} (hr : 0 < r) (hs : 4 * r < s) (hD : 0 < D) (hrD : 4 * r ≤ D)
    (hFour : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hInitial : ∀ j ≠ k, s ≤ dist (c k) (c j))
    (hFar₁ : D ≤ dist (c a) (c k)) (hFar₂ : D ≤ dist (c b) (c k))
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (old : FermionFormCore np) (χ : Spinor ns) (hOldM : mass old.val = 1) (hχ : testState χ)
    (hOld : ∀ t x, old.val t x ≠ 0 → x ∈ clusterOccupationSector r (c ∘ closePairFragmentLabel a b) p)
    (hχSupp : ∀ t x, χ t x ≠ 0 → ∀ j, dist (x j) (c k) < r) :
    let M := nuclearSubset m ν {a, b}
    let Y₀ := nuclearSubsetConfiguration m Y ν {a, b}
    let N := nuclearFragment m ν k
    let A (j : ι) := ((nuclearFragment m ν j).electrons : ℝ) + q.val j
    fragmentEnergyForm M Y₀ np old.val + fragmentEnergyForm N (nuclearFragmentConfiguration m Y ν k) ns χ +
      (2 / D) * (A a + A b) * A k < h →
    ∃ (b₀ : ι) (z : Spatial) (W : Configuration m),
      let d := ionicMovedCentres c k z
      (b₀ = a ∨ b₀ = b) ∧
      (∀ j, W.val j = Y.val j + if ν j = k then z else 0) ∧
      nuclearSubsetConfiguration m W ν {a, b} = Y₀ ∧
      (∀ j, dist (W.val j) (d (ν j)) ≤ r) ∧
      (∀ j ≠ k, s ≤ dist (d k) (d j)) ∧ dist (d k) (d b₀) = s ∧
      JoinedIn {X : Configuration m | groundEnergy m X < h} Y W ∧
      ClosePairSpectatorRawContactPayload m Y W ν a b k d q S τ r h
        (fragmentEnergyForm M Y₀ np old.val) (fragmentEnergyForm N (nuclearFragmentConfiguration m Y ν k) ns χ) := by
  intro M Y₀ N A hBudget
  classical
  have hSpecCount : m.electrons - S.card = q.val k := hNS.trans hkCount
  clear hkCount
  subst np
  subst ns
  let cd := c ∘ closePairFragmentLabel a b
  have hOldFour : Pairwise fun i j : Bool => 4 * r ≤ dist (cd i) (cd j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hFour hab
    · exact hFour hab.symm
    · exact (hij rfl).elim
  have hτ : clusterAssignmentAllocation τ = p := by
    apply Subtype.ext
    funext j
    exact (hCounts j).trans (hOcc j).symm
  obtain ⟨u, hu, huM, huSupp, huAnti, huE, huRep⟩ := exists_fineOccupation_normalized_rawRepresentative
    M Y₀ hr cd hOldFour p τ hτ old hOldM hOld
  let σ := closePairSpectatorFineAssignment a b k S τ
  have hσ : clusterAssignmentAllocation σ = q :=
    clusterAssignmentAllocation_closePairSpectatorFineAssignment hab hak hbk hAll S τ q hCounts hSpecCount
  have hIn (i : Fin m.electrons) (hi : i ∈ S) : σ i ≠ k := by
    dsimp only [σ, closePairSpectatorFineAssignment]
    rw [dif_pos hi]
    cases τ (clusterInsideIndex S ⟨i, hi⟩) <;> assumption
  have hOut (i : Fin m.electrons) (hi : i ∉ S) : σ i = k := closePairSpectatorFineAssignment_outside a b k S τ hi
  let g (i : ι) : Bool := decide (i = k)
  have hg (i) : g i = true ↔ i = k := by simp [g]
  have hSelect : S = electronicRegionIndices (some ∘ (g ∘ σ)) false := by
    ext i
    simp only [mem_electronicRegionIndices, Function.comp_apply, Option.some.injEq]
    by_cases hi : i ∈ S
    · simp only [hi, true_iff]
      exact decide_eq_false (hIn i hi)
    · simp [hi, show g (σ i) = true from (hg _).mpr (hOut i hi)]
  have hUanti (f : Equiv.Perm (Fin S.card))
      (hf : ∀ i, σ ((clusterInsideIndex S).symm (f i)).val = σ ((clusterInsideIndex S).symm i).val) :
      ∀ t x, u (t ∘ f) (x ∘ f) = ((f.sign : ℤ) : ℂ) * u t x := by
    apply huAnti f
    funext i
    have h := hf i
    simp only [σ, closePairSpectatorFineAssignment_inside] at h
    have hLabel : Function.Injective (closePairFragmentLabel a b) := by
      intro j k hEq
      cases j <;> cases k <;> simp_all [closePairFragmentLabel]
    exact hLabel h
  have hUS (t : Spins S.card) (x : Positions S.card) (hx : u t x ≠ 0) (i : Fin S.card) :
      dist (x i) (c (σ ((clusterInsideIndex S).symm i).val)) < r := by
    simpa only [σ, closePairSpectatorFineAssignment_inside] using huSupp t x hx i
  obtain ⟨hSupport, hSign⟩ := clusterProduct_fineOccupation_support_and_sign σ k S hIn hOut c r u χ hUS hχSupp hUanti hχ.1
  have hInit := unnormalizedFragmentEnergyForm_groupedSpectator_le_induced_at_far_site m Y ν σ c hab hak hbk hAll g hg
    hD hrD hFar₁ hFar₂ hNuc
  dsimp only at hInit
  rw [← hSelect] at hInit
  have hRaw : unnormalizedFragmentEnergyForm m Y m.electrons
      (clusterProduct S u χ) ≤ fragmentEnergyForm M Y₀ S.card u +
        fragmentEnergyForm N (nuclearFragmentConfiguration m Y ν k) (m.electrons - S.card) χ +
        (2 / D) * (A a + A b) * A k := by
    simpa only [hσ] using hInit u χ hu hχ.2.1 huM hχ.2.2 hSupport
  have hUeq : fragmentEnergyForm M Y₀ S.card u = fragmentEnergyForm M Y₀ S.card old.val := by
    rw [closedFragmentEnergyForm_core] at huE
    simp only [unnormalizedFragmentEnergyForm, huM, hOldM, mul_one] at huE
    simp only [fragmentEnergyForm]
    linarith only [huE]
  rw [hUeq] at hRaw
  obtain ⟨b₀, z, W, hb, hAllNear, hTouch, hPlace, hPath, hEnd⟩ := neutralFineOccupation_rawTrial_reaches_first_contact
    m Y ν σ k q hσ hNeutral hr c hFour hNuc hs hInitial (clusterProduct S u χ)
    (clusterProduct_smooth_compact S hu hχ.2.1) (by rw [mass_clusterProduct, huM, hχ.2.2, mul_one])
    hSupport hSign (hRaw.trans_lt hBudget)
  let d := ionicMovedCentres c k z
  let v := translateSpinor z χ
  have hNewSpec : testState v := translateSpinor_testState hχ z
  have hOldPos : nuclearSubsetConfiguration m W ν {a, b} = Y₀ := by
    apply Subtype.ext
    funext i
    have hi := nuclearSubsetEmbedding_mem m ν {a, b} i
    have hNot : ν (nuclearSubsetEmbedding m ν {a, b} i) ≠ k := by
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h]; exact hak
      · rw [Finset.mem_singleton.mp h]; exact hbk
    simp only [nuclearSubsetConfiguration_apply, Y₀, hPlace, if_neg hNot, add_zero]
  have hWNuc (i) : dist (W.val i) (d (ν i)) ≤ r := by
    rw [hPlace i]
    exact (dist_add_right _ _ _).trans_le (hNuc i)
  have hVSupp (t x) (hx : v t x ≠ 0) (i) : dist (x i) (d k) < r := by
    have h := hχSupp t (x + fun _ => -z) hx i
    change dist (x i + -z) (c k) < r at h
    simpa only [d, ionicMovedCentres, if_true, add_assoc, neg_add_cancel, add_zero] using
      (dist_add_right (x i + -z) (c k) z).trans_lt h
  have hSpecPos : nuclearFragmentConfiguration m W ν k =
      translate N z (nuclearFragmentConfiguration m Y ν k) := by
    apply Subtype.ext
    funext i
    simp only [nuclearFragmentConfiguration_apply, hPlace, nuclearFragmentEmbedding_label, if_true]
    rfl
  have hSpecE := fragmentEnergyForm_translate N (nuclearFragmentConfiguration m Y ν k) z hχ
  have hcd : d ∘ closePairFragmentLabel a b = cd := by
    funext j
    cases j <;> simp [d, cd, ionicMovedCentres, closePairFragmentLabel, hak, hbk]
  have hUD (t x) (hx : u t x ≠ 0) (i) : dist (x i) (d (σ ((clusterInsideIndex S).symm i).val)) < r := by
    simpa only [d, ionicMovedCentres, if_neg (hIn _ ((clusterInsideIndex S).symm i).property), add_zero] using hUS t x hx i
  have hNewSupp := (clusterProduct_fineOccupation_support_and_sign σ k S hIn hOut d r u v
    hUD hVSupp hUanti hNewSpec.1).1
  rw [clusterProduct_ionicMovedCentres_displacement σ k S hIn hOut c z u χ] at hEnd
  refine ⟨b₀, z, W, (hAll b₀).elim Or.inl (fun p => Or.inr (p.resolve_right hb)),
    hPlace, hOldPos, hWNuc, hAllNear, hTouch, hPath, ?_⟩
  unfold ClosePairSpectatorRawContactPayload
  refine ⟨u, v, hσ, hSelect, hEnd, hNewSupp, hNewSpec, hu,
    huM, hUeq, ?_, ?_, hVSupp, old, hOldM, ?_, rfl, ?_⟩
  · rw [hSpecPos]; exact hSpecE
  · rw [hcd]; exact huSupp
  · rw [hcd, hτ]; exact hOld
  · rw [hcd, hτ]; exact huRep

end Isomerization
