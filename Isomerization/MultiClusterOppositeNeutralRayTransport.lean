import Isomerization.MultiClusterOppositeNeutralField
import Isomerization.OppositeNeutralReferenceRay

open Set

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 6000000 in
/-- An opposite charge can be moved in along the prepared ray of a
charged-neutral pair without leaving the true strict molecular
sublevel. At the endpoint the same normalized correlated occupation
trial gains a signed inverse-distance margin. -/
theorem rigidOccupation_oppositeNeutral_ray_of_margin
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (v : closedDirichletFormDomain (clusterOccupationSector r c q)) (hv : closedMass v.val = 1)
    {k a b : ι} (hak : a ≠ k) (hbk : b ≠ k) (hab : a ≠ b)
    (hOpp : (((nuclearFragment m ν k).electrons : ℝ) - q.val k) *
      (((nuclearFragment m ν a).electrons : ℝ) - q.val a) ≤ -1)
    (hNeutral : ((nuclearFragment m ν b).electrons : ℝ) - q.val b = 0)
    {s H : ℝ} (hrs : 4 * r < s) (hrH : 4 * r < H) (hsH : s ≤ 3 * H)
    (hScale : 16 * r * (2 * (m.electrons : ℝ)) ^ (2 : ℕ) ≤ s)
    (hStart : c k = oppositeNeutralReferenceRay (c a) (c b) (3 * H))
    (hFar : ∀ j, j ≠ k → j ≠ a → j ≠ b → ∀ t ≥ 0,
      H ≤ dist (oppositeNeutralReferenceRay (c a) (c b) t) (c j)) {h : ℝ} :
    let cost := (4 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
    let z := oppositeNeutralReferenceRay (c a) (c b) s - c k
    let c' := ionicMovedCentres c k z
    closedFragmentEnergyForm m Y m.electrons v.val + cost < h →
    ∃ W : Configuration m,
      (∀ j, W.val j = Y.val j + if ν j = k then z else 0) ∧
      dist (c' k) (c' a) = s ∧ dist (c' k) (c' b) = s + dist (c a) (c b) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W ∧
      ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector r c' q),
        closedMass w = 1 ∧ closedFragmentEnergyForm m W m.electrons w ≤
          closedFragmentEnergyForm m Y m.electrons v.val + cost - 1 / (2 * s) := by
  intro cost z c' hMargin
  let F := representativeIonicShiftField m Y ν σ k q
    (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons v.val))
  let J := closedFragmentEnergyForm m Y m.electrons v.val
  let θ := F 0 + (h - J)
  let B := (2 / H) * (2 * (m.electrons : ℝ)) ^ (2 : ℕ)
  let Δ (t : ℝ) := oppositeNeutralReferenceRay (c a) (c b) t - c k
  have hH : 0 < H := (by positivity : 0 < 4 * r).trans hrH
  have hs : 0 < s := (by positivity : 0 < 4 * r).trans hrs
  have hCore : c a ≠ c b := dist_pos.mp ((by positivity : 0 < 4 * r).trans_le (hc hab))
  have hCost : cost = 2 * B := by dsimp only [cost, B]; ring
  have hAt (t : ℝ) (ht : 0 ≤ t) : dist (Δ t) (c a - c k) = t := by
    dsimp only [Δ]
    rw [dist_sub_right, dist_oppositeNeutralReferenceRay_anchor hCore ht]
  have hComp (t : ℝ) (ht : 0 ≤ t) : dist (Δ t) (c b - c k) = t + dist (c a) (c b) := by
    dsimp only [Δ]
    rw [dist_sub_right, dist_oppositeNeutralReferenceRay_companion hCore ht]
  have htFar (t : ℝ) (ht : 0 ≤ t) (j : ι) (hjk : j ≠ k) (hja : j ≠ a) (hjb : j ≠ b) :
      H ≤ dist (Δ t) (c j - c k) := by simpa only [Δ, dist_sub_right] using hFar j hjk hja hjb t ht
  have hΔ0 : Δ (3 * H) = 0 := sub_eq_zero.mpr hStart.symm
  have hStartFar (j : ι) (hjk : j ≠ k) : H ≤ dist (0 : Spatial) (c j - c k) := by
    rw [← hΔ0]
    by_cases hja : j = a
    · subst j
      rw [hAt _ (by positivity)]
      linarith only [hH]
    by_cases hjb : j = b
    · subst j
      rw [hComp _ (by positivity)]
      linarith only [hH, dist_nonneg (x := c a) (y := c b)]
    exact htFar _ (by positivity) j hjk hja hjb
  have hLow : -B ≤ F 0 := by
    have hAbs := abs_representativeIonicShiftField_le_of_stationaryCentre_separation
      m Y ν σ k q hσ hr c hc hY v hrH.le hStartFar
    simp only [hv, mul_one] at hAbs
    exact (abs_le.mp hAbs).1
  have hSigned (t : ℝ) (ht : s ≤ t) : F (Δ t) ≤ -(1 / (2 * t)) + B := by
    have ht₀ : 0 ≤ t := hs.le.trans ht
    exact representativeIonicShiftField_le_oppositeNeutral_core
      m Y ν σ q hσ hr c hc hY v hv hak hbk hab hOpp hNeutral
      (hrs.le.trans ht) hrH.le (hScale.trans ht) (hAt t ht₀)
      ((le_add_of_nonneg_right dist_nonneg).trans_eq (hComp t ht₀).symm) (htFar t ht₀)
  let G := labelledBallExterior (fun b : {j : ι // j ≠ k} => c b.val - c k) (fun _ => 4 * r)
  have hLine : JoinedIn (Icc s (3 * H)) (3 * H) s :=
    ((convex_Icc s (3 * H)).isPathConnected ⟨s, left_mem_Icc.mpr hsH⟩).joinedIn
      _ (right_mem_Icc.mpr hsH) _ (left_mem_Icc.mpr hsH)
  have hPath : JoinedIn (G ∩ {w | F w < θ}) 0 z := by
    have hMapped := hLine.map (f := Δ) ((continuous_oppositeNeutralReferenceRay _ _).sub continuous_const)
    rw [hΔ0] at hMapped
    apply hMapped.mono
    rintro _ ⟨t, ht, rfl⟩
    have ht₀ : 0 < t := hs.trans_le ht.1
    refine ⟨?_, ?_⟩
    · intro j
      by_cases hja : j.val = a
      · change 4 * r < dist (Δ t) (c j.val - c k)
        rw [hja, hAt t ht₀.le]
        exact hrs.trans_le ht.1
      by_cases hjb : j.val = b
      · change 4 * r < dist (Δ t) (c j.val - c k)
        rw [hjb, hComp t ht₀.le]
        exact (hrs.trans_le ht.1).trans_le (le_add_of_nonneg_right dist_nonneg)
      exact hrH.trans_le (htFar t ht₀.le j.val j.property hja hjb)
    · have hUpper := hSigned t ht.1
      have hNeg : 0 < 1 / (2 * t) := by positivity
      change F (Δ t) < F 0 + (h - J)
      change J + cost < h at hMargin
      linarith only [hUpper, hLow, hNeg, hMargin, hCost]
  have hCut : J + (θ - F 0) ≤ h := by dsimp only [θ]; linarith
  obtain ⟨W, hW, hJoined⟩ := joinedIn_of_ionicShiftField_strict_cut
    m Y ν σ k q hσ hr c hc hY v hv hCut hPath
  have hSep (j : ι) (hj : j ≠ k) : 4 * r ≤ dist z (c j - c k) :=
    (hPath.target_mem.1 ⟨j, hj⟩).le
  obtain ⟨w, hw, hwM, hwE⟩ := rigidOccupationClosedTransport_energy_eq_ionicShiftField
    m Y W ν σ k q hσ hr c hc hY v z hSep hW
  refine ⟨W, hW, (dist_ionicMovedCentres_selected_eq c k a hak z).trans (hAt s hs.le),
    (dist_ionicMovedCentres_selected_eq c k b hbk z).trans (hComp s hs.le),
    hJoined, w, hw, hwM.trans hv, ?_⟩
  change closedFragmentEnergyForm m W m.electrons w = J + (F z - F 0) at hwE
  exact hwE.le.trans (by
    have hEnd : F z ≤ -(1 / (2 * s)) + B := hSigned s le_rfl
    linarith only [hEnd, hLow, hCost])

end Isomerization
