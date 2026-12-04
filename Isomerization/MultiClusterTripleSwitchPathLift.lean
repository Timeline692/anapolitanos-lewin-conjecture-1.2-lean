import Isomerization.MultiClusterSameNeutralPairConnection

open Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem nuclearSubsetConfiguration_eq_of_centre_agreement
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (A : Finset ι) {X Y : Configuration m} {d c : ι → Spatial}
    (hX : (X, d) ∈ fixedShapeCentreLayouts m ν Q) (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q)
    (hSame : ∀ j ∈ A, d j = c j) :
    nuclearSubsetConfiguration m X ν A = nuclearSubsetConfiguration m Y ν A := by
  apply Subtype.ext
  funext l
  let j := nuclearSubsetEmbedding m ν A l
  have hj : ν j ∈ A := nuclearSubsetEmbedding_mem m ν A l
  have hRange : j ∈ Set.range (nuclearFragmentEmbedding m ν (ν j)) := by
    rw [nuclearFragmentEmbedding_range]
    rfl
  obtain ⟨k, hk⟩ := hRange
  change X.val j = Y.val j
  rw [← hk]
  have hFrag : nuclearFragmentConfiguration m X ν (ν j) = nuclearFragmentConfiguration m Y ν (ν j) := by
    rw [hX (ν j), hY (ν j)]
    exact congrArg (fun v => translate (nuclearFragment m ν (ν j)) v (Q (ν j))) (hSame _ hj)
  exact congrArg (fun P : Configuration (nuclearFragment m ν (ν j)) => P.val k) hFrag

set_option maxHeartbeats 6500000 in
private theorem uniform_parkBufferedNeutral_preserving_triple
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ j, Configuration (nuclearFragment m ν j))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ s ≥ S,
      ∀ (Y : Configuration m) (c : ι → Spatial) (a b k : ι),
      a ≠ b → a ≠ k → b ≠ k → IsBufferedNeutralPairContact m ν Q a b γ s Y c →
      ∀ site : NuclearSubsetSpectator ({a, b, k} : Finset ι) → Spatial,
      let H := s ^ (24 : ℕ) / 16
      (∀ j, 3 * H ≤ dist (site j) (c a)) →
      (∀ j, 2 * H ≤ dist (site j) (c k)) →
      (Pairwise fun i j => 2 * H ≤ dist (site i) (site j)) →
      ∃ X : Configuration m,
        nuclearSubsetConfiguration m X ν {a, b, k} = nuclearSubsetConfiguration m Y ν {a, b, k} ∧
        (∀ j : NuclearSubsetSpectator ({a, b, k} : Finset ι), nuclearFragmentConfiguration m X ν j.val =
          translate (nuclearFragment m ν j.val) (site j) (Q j.val)) ∧
        JoinedIn {X | groundEnergy m X < fragmentThreshold (nuclearFragment m ν) Q m.electrons} Y X := by
  obtain ⟨S, hS, hPark⟩ := uniform_contactPair_spectator_parking_of_buffer m ν Q hγ
  refine ⟨S, hS, ?_⟩
  intro s hs Y c a b k hab hak hbk hBuffered site H hCore hAnchor hSep
  let A : Finset ι := {a, b, k}
  let target (j : SpectatorOutsidePairIndex a b) : Spatial :=
    if h : j.val ∈ A then c k else site ⟨j.val, h⟩
  have hIsK (j : SpectatorOutsidePairIndex a b) (h : j.val ∈ A) : j.val = k := by
    simpa only [A, Finset.mem_insert, Finset.mem_singleton, j.property.1, j.property.2, false_or] using h
  have hHold : 3 * H ≤ dist (c k) (c a) := by
    have h := hBuffered.otherFar k a hak.symm (fun he => hak.symm he.1) (fun he => hbk.symm he.1)
    have hPos := pow_nonneg (zero_le_one.trans (hS.trans hs)) 24
    dsimp only [H]
    linarith only [h, hPos]
  have hTargetCore (j : SpectatorOutsidePairIndex a b) : 3 * H ≤ dist (target j) (c a) := by
    by_cases h : j.val ∈ A
    · rw [show target j = c k from dif_pos h]
      exact hHold
    · rw [show target j = site ⟨j.val, h⟩ from dif_neg h]
      exact hCore _
  have hTargetSep : Pairwise fun i j => 2 * H ≤ dist (target i) (target j) := by
    intro i j hij
    by_cases hi : i.val ∈ A <;> by_cases hj : j.val ∈ A
    · exact (hij (Subtype.ext ((hIsK i hi).trans (hIsK j hj).symm))).elim
    · rw [show target i = c k from dif_pos hi, show target j = site ⟨j.val, hj⟩ from dif_neg hj, dist_comm]
      exact hAnchor _
    · rw [show target i = site ⟨i.val, hi⟩ from dif_neg hi, show target j = c k from dif_pos hj]
      exact hAnchor _
    · rw [show target i = site ⟨i.val, hi⟩ from dif_neg hi, show target j = site ⟨j.val, hj⟩ from dif_neg hj]
      exact hSep (fun he => hij (Subtype.ext (congrArg (fun t : NuclearSubsetSpectator A => t.val) he)))
  obtain ⟨q, _, u, hu, hU⟩ := hBuffered.trial
  obtain ⟨X, hX, ha, hb, _, _, hPath, _⟩ := hPark s hs Y c hBuffered.shape a b hab
    hBuffered.pairUpper hBuffered.separated hBuffered.otherFar hBuffered.nuclearRadius q u hu _ hU
    target hTargetCore hTargetSep
  let d := spectatorCentreLayout c a b target
  have hk : d k = c k :=
    (spectatorCentreLayout_spectator c a b target ⟨k, hak.symm, hbk.symm⟩).trans (dif_pos (by simp [A]))
  have hSame : ∀ j ∈ A, d j = c j := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ha
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hb
    · rw [Finset.mem_singleton.mp hj]
      exact hk
  refine ⟨X, nuclearSubsetConfiguration_eq_of_centre_agreement m ν Q A hX hBuffered.shape hSame, ?_, hPath⟩
  intro j
  let hj : SpectatorOutsidePairIndex a b :=
    ⟨j.val, fun he => j.property (by simp [he]), fun he => j.property (by simp [he])⟩
  have hValue : target hj = site j := dif_neg (show hj.val ∉ A from j.property)
  have hSite : d j.val = site j :=
    (spectatorCentreLayout_spectator c a b target hj).trans hValue
  rw [← hSite]
  exact hX j.val

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
/-- A strict path through a three-label subsystem lifts between original
buffered full configurations. The extra spectators move to common distant
sites before the compact path and return to their original endpoint sites. -/
theorem exists_joinedIn_bufferedNeutral_of_threeFragment_path
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ j, Configuration (nuclearFragment m ν j))
    {a₀ b₀ k₀ a₁ b₁ k₁ : ι} (hab₀ : a₀ ≠ b₀) (hak₀ : a₀ ≠ k₀) (hbk₀ : b₀ ≠ k₀)
    (hab₁ : a₁ ≠ b₁) (hak₁ : a₁ ≠ k₁) (hbk₁ : b₁ ≠ k₁)
    (hA : ({a₁, b₁, k₁} : Finset ι) = {a₀, b₀, k₀})
    {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) :
    let A : Finset ι := {a₀, b₀, k₀}
    let M := nuclearSubset m ν A
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    let ns (j : NuclearSubsetSpectator A) := (nuclearFragment m ν j.val).electrons
    M.electrons + ∑ j, ns j = m.electrons →
    ∀ D : ℝ, D + (∑ j : NuclearSubsetSpectator A,
      fragmentGroundEnergy (nuclearFragment m ν j.val) (Q j.val) (ns j)) = E →
    ∃ S : ℝ, 1 ≤ S ∧ ∀ s₀ s₁ : ℝ, S ≤ s₀ → S ≤ s₁ →
      ∀ (Y₀ Y₁ : Configuration m) (c₀ c₁ : ι → Spatial),
      IsBufferedNeutralPairContact m ν Q a₀ b₀ γ₀ s₀ Y₀ c₀ →
      IsBufferedNeutralPairContact m ν Q a₁ b₁ γ₁ s₁ Y₁ c₁ →
      (∃ p : Path (nuclearSubsetConfiguration m Y₀ ν A) (nuclearSubsetConfiguration m Y₁ ν A),
        ∀ t, groundEnergy M (p t) < D) →
      JoinedIn {Y | groundEnergy m Y < E} Y₀ Y₁ := by
  intro A M E ns hCount D hLevel
  obtain ⟨S₀, hS₀, hPark₀⟩ := uniform_parkBufferedNeutral_preserving_triple m ν Q hγ₀
  obtain ⟨S₁, _, hPark₁⟩ := uniform_parkBufferedNeutral_preserving_triple m ν Q hγ₁
  let S := max S₀ S₁
  refine ⟨S, hS₀.trans (le_max_left _ _), ?_⟩
  intro s₀ s₁ hs₀ hs₁ Y₀ Y₁ c₀ c₁ h₀ h₁ hp
  obtain ⟨p, hp⟩ := hp
  let Z (j : NuclearSubsetSpectator A) := Q j.val
  obtain ⟨L, hL, hLift⟩ := exists_nuclearSubsetSpectators_strict_pathLift m ν A p Z M.electrons ns hCount D
    (fun t => by rw [fragmentGroundEnergy_neutral]; exact hp t)
  let H₀ := s₀ ^ (24 : ℕ) / 16
  let H₁ := s₁ ^ (24 : ℕ) / 16
  let B := max L (max (3 * H₀) (3 * H₁))
  let R := B + (‖c₀ a₀‖ + ‖c₁ a₁‖ + ‖c₀ k₀‖ + ‖c₁ k₁‖)
  have hR : B ≤ R := le_add_of_nonneg_right (by positivity)
  have hB₀ : 3 * H₀ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₁ : 3 * H₁ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  have hH₁ : 0 ≤ H₁ := by dsimp only [H₁]; positivity
  obtain ⟨site, hSite, hSep⟩ := exists_far_spectator_target_sites (κ := NuclearSubsetSpectator A) 0 0 R
  have hNorm (j : NuclearSubsetSpectator A) : R ≤ ‖site j‖ := by
    simpa only [dist_zero_right] using (hSite j).1
  have hFar (x : Spatial) (hx : B + ‖x‖ ≤ R) (j : NuclearSubsetSpectator A) : B ≤ dist (site j) x := by
    have hTriangle := dist_triangle (site j) x 0
    simp only [dist_zero_right] at hTriangle
    linarith only [hTriangle, hNorm j, hx]
  have hFar₀ := hFar (c₀ a₀) (by dsimp only [R]; linarith [norm_nonneg (c₁ a₁), norm_nonneg (c₀ k₀), norm_nonneg (c₁ k₁)])
  have hFar₁ := hFar (c₁ a₁) (by dsimp only [R]; linarith [norm_nonneg (c₀ a₀), norm_nonneg (c₀ k₀), norm_nonneg (c₁ k₁)])
  have hAnchor₀ := hFar (c₀ k₀) (by dsimp only [R]; linarith [norm_nonneg (c₀ a₀), norm_nonneg (c₁ a₁), norm_nonneg (c₁ k₁)])
  have hAnchor₁ := hFar (c₁ k₁) (by dsimp only [R]; linarith [norm_nonneg (c₀ a₀), norm_nonneg (c₁ a₁), norm_nonneg (c₀ k₀)])
  have hPairSep : Pairwise fun i j : NuclearSubsetSpectator A => B ≤ dist (site i) (site j) :=
    fun _ _ hij => hR.trans (hSep hij)
  have hSmall₀ : 2 * H₀ ≤ B := (by linarith only [hH₀] : 2 * H₀ ≤ 3 * H₀).trans hB₀
  have hSmall₁ : 2 * H₁ ≤ B := (by linarith only [hH₁] : 2 * H₁ ≤ 3 * H₁).trans hB₁
  obtain ⟨X₀, hx₀, hSpec₀, hPath₀⟩ := hPark₀ s₀ ((le_max_left _ _).trans hs₀) Y₀ c₀ a₀ b₀ k₀
    hab₀ hak₀ hbk₀ h₀ site (fun j => hB₀.trans (hFar₀ j)) (fun j => hSmall₀.trans (hAnchor₀ j))
    (fun _ _ hij => hSmall₀.trans (hPairSep hij))
  have hPark₁' := hPark₁ s₁ ((le_max_right _ _).trans hs₁) Y₁ c₁ a₁ b₁ k₁ hab₁ hak₁ hbk₁ h₁
  change ({a₁, b₁, k₁} : Finset ι) = A at hA
  rw [hA] at hPark₁'
  obtain ⟨X₁, hx₁, hSpec₁, hPath₁⟩ := hPark₁' site (fun j => hB₁.trans (hFar₁ j))
    (fun j => hSmall₁.trans (hAnchor₁ j)) (fun _ _ hij => hSmall₁.trans (hPairSep hij))
  have hLB : L ≤ B := le_max_left _ _
  obtain ⟨q, hq⟩ := hLift site (fun j => (hLB.trans hR).trans (hNorm j))
    (fun _ _ hij => hLB.trans (hPairSep hij)) X₀ X₁ hx₀ hx₁ hSpec₀ hSpec₁
  have hMiddle : JoinedIn {Y | groundEnergy m Y < E} X₀ X₁ :=
    ⟨q, fun t => (hq t).2.2.trans_eq hLevel⟩
  exact hPath₀.trans (hMiddle.trans hPath₁.symm)

end Isomerization
