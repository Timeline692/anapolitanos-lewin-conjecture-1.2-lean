import Isomerization.MultiClusterIonicOpenExterior
import Isomerization.MultiClusterIonicRepresentativeContact

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- The centre layout after translating just the selected fragment. -/
def ionicMovedCentres (c : ι → Spatial) (a : ι) (z : Spatial) : ι → Spatial :=
  fun b => c b + if b = a then z else 0

omit [Fintype ι] in
private theorem ionicMovedCentres_pairwise {r : ℝ} (c : ι → Spatial) (a : ι)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    {z : Spatial} (hz : ∀ b ≠ a, 4 * r ≤ dist z (c b - c a)) :
    Pairwise fun i j => 4 * r ≤ dist (ionicMovedCentres c a z i) (ionicMovedCentres c a z j) := by
  intro i j hij
  have hTarget (b : ι) (hb : b ≠ a) :
      4 * r ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) := by
    simp only [dist_eq_norm] at hz
    simp [ionicMovedCentres, hb, dist_eq_norm]
    have he : c a + z - c b = z - (c b - c a) := by abel
    rw [he]
    exact hz b hb
  by_cases hi : i = a
  · subst i
    exact hTarget j hij.symm
  by_cases hj : j = a
  · subst j
    rw [dist_comm]
    exact hTarget i hi
  simpa only [ionicMovedCentres, if_neg hi, if_neg hj, add_zero] using hc hij

open private measurable_assignedFragmentCoulombField from Isomerization.MultiClusterIonicRepresentativeContact in
set_option maxHeartbeats 1800000 in
private theorem integrable_ionicMovedField_weight
    (m : Molecule) (W : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin n → ι)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial) (a : ι) (z : Spatial)
    (hc' : Pairwise fun i j => 4 * r ≤ dist (ionicMovedCentres c a z i) (ionicMovedCentres c a z j))
    (hW : ∀ j, dist (W.val j) (ionicMovedCentres c a z (ν j)) ≤ r)
    (q : ElectronAllocation ι n) (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (s : Spins n) :
    Integrable (fun x => assignedFragmentCoulombField m W ν σ (x + fun i => if σ i = a then z else 0) a *
      ‖occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val) s x‖ ^ 2) := by
  let c' := ionicMovedCentres c a z
  let d : Positions n := fun i => if σ i = a then z else 0
  let v := occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)
  let A (b : ι) := ((nuclearFragment m ν b).electrons : ℝ) + (clusterAssignmentAllocation σ).val b
  let B := ∑ b ∈ Finset.univ.erase a, (2 / (4 * r)) * A a * A b
  refine ((spinorL2_integrable_norm_sq (v s)).const_mul B).mono'
    (((measurable_assignedFragmentCoulombField m W ν σ a).comp
      (measurable_id.add measurable_const)).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable (v s)).norm.pow 2)) ?_
  filter_upwards [occupationAssignmentPhysicalComponent_ae r c σ (formEmbedding n u.val) s] with x hx
  by_cases hCell : x ∈ clusterAssignmentCell r c σ
  · have hd : assignmentCentreDisplacement σ c c' = d :=
      funext fun i => add_sub_cancel_left _ _
    have hx' : x + d ∈ clusterAssignmentCell r c' σ :=
      (mem_clusterAssignmentCell_sub_displacement r c c' σ (x + d)).mp (by
        rwa [hd, add_sub_cancel_right])
    have hSupport (k : Fin m.nuclei ⊕ Fin n) :
        dist (moleculeCoulombPosition m W k (x + d)) (c' (k.elim ν σ)) ≤ r := by
      cases k with
      | inl k => exact hW k
      | inr k => exact (hx' k).le
    have hBound : |assignedFragmentCoulombField m W ν σ (x + d) a| ≤ B := by
      unfold assignedFragmentCoulombField
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun b hb => ?_
      exact abs_assignedFragmentCrossCoulomb_le_of_far m W ν σ (x + d) c' a b
        (by positivity : 0 < 4 * r) le_rfl (hc' (Finset.mem_erase.mp hb).1.symm) hSupport
    change ‖assignedFragmentCoulombField m W ν σ (x + d) a * ‖v s x‖ ^ 2‖ ≤ B * ‖v s x‖ ^ 2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hBound (sq_nonneg _)
  · have hZero : v s x = 0 := hx.trans (indicator_of_notMem hCell _)
    change ‖assignedFragmentCoulombField m W ν σ (x + d) a * ‖v s x‖ ^ 2‖ ≤ B * ‖v s x‖ ^ 2
    simp [hZero]

set_option maxHeartbeats 3000000 in
/-- The analytic one-fragment field gives the exact change of closed
physical energy, evaluated in the arbitrarily translated occupation state. -/
theorem rigidOccupationClosedTransport_energy_eq_ionicShiftField
    (m : Molecule) (Y W : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin n → ι) (a : ι) (q : ElectronAllocation ι n) (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q))
    (z : Spatial) (hSep : ∀ b ≠ a, 4 * r ≤ dist z (c b - c a))
    (hN : ∀ j, W.val j = Y.val j + if ν j = a then z else 0) :
    let F := representativeIonicShiftField m Y ν σ a q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val))
    ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector r (ionicMovedCentres c a z) q),
      closedMass v = closedMass u.val ∧
      closedFragmentEnergyForm m W n v = closedFragmentEnergyForm m Y n u.val + (F z - F 0) := by
  intro F
  let c' := ionicMovedCentres c a z
  have hc' : Pairwise fun i j => 4 * r ≤ dist (c' i) (c' j) := ionicMovedCentres_pairwise c a hc hSep
  let T := rigidOccupationClosedTransport hr hc hc' q σ hσ
  refine ⟨(T u).val, (T u).property,
    (rigidOccupationClosedTransport_mass_and_kinetic hr hc hc' q σ hσ u).1, ?_⟩
  have hW (j : Fin m.nuclei) : dist (W.val j) (c' (ν j)) ≤ r := by
    rw [hN j]
    exact (dist_add_right _ _ _).trans_le (hY j)
  have hField0 : ∀ b ≠ a, 4 * r ≤ dist (0 : Spatial) (c b - c a) := by
    intro b hb
    rw [dist_comm, dist_zero_right, ← dist_eq_norm]
    exact hc hb
  have hc0 : Pairwise fun i j => 4 * r ≤ dist (ionicMovedCentres c a 0 i) (ionicMovedCentres c a 0 j) :=
    ionicMovedCentres_pairwise c a hc hField0
  have hY0 : ∀ j, Y.val j = Y.val j + if ν j = a then (0 : Spatial) else 0 := by
    intro j
    simp only [ite_self, add_zero]
  have hInt₁ := integrable_ionicMovedField_weight m W ν σ hr c a z hc' hW q u
  have hInt₀ (s : Spins n) : Integrable (fun x => assignedFragmentCoulombField m Y ν σ x a *
      ‖occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val) s x‖ ^ 2) := by
    have hY' : ∀ j, dist (Y.val j) (ionicMovedCentres c a 0 (ν j)) ≤ r := by
      simpa only [ionicMovedCentres, ite_self, add_zero] using hY
    simpa only [ite_self, ← Pi.zero_def, add_zero] using
      integrable_ionicMovedField_weight m Y ν σ hr c a 0 hc0 hY' q u s
  have h := rigidOccupationClosedTransport_energy_sub_eq_oneFieldExpectation hr c a z hc q σ hσ
    m ν Y W hN hY u hc'
  have hF₁ := representativeIonicShiftField_eq_physical_expectation m Y W ν σ a q hr c hY u z hSep hN
  have hF₀ := representativeIonicShiftField_eq_physical_expectation m Y Y ν σ a q hr c hY u 0 hField0 hY0
  dsimp only at hF₁ hF₀ h
  simp only [ite_self, ← Pi.zero_def, add_zero] at hF₀
  rw [show F z = _ from hF₁, show F 0 = _ from hF₀, ← mul_sub, ← Finset.sum_sub_distrib]
  have hSplit (s : Spins n) :
      (∫ x, (assignedFragmentCoulombField m W ν σ (x + fun i => if σ i = a then z else 0) a -
          assignedFragmentCoulombField m Y ν σ x a) *
        ‖occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val) s x‖ ^ 2) =
      (∫ x, assignedFragmentCoulombField m W ν σ (x + fun i => if σ i = a then z else 0) a *
        ‖occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val) s x‖ ^ 2) -
      ∫ x, assignedFragmentCoulombField m Y ν σ x a *
        ‖occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val) s x‖ ^ 2 := by
    simp only [sub_mul]
    exact integral_sub (hInt₁ s) (hInt₀ s)
  simp_rw [hSplit] at h
  change closedFragmentEnergyForm m W n (T u).val - _ = _ at h
  linarith only [h]

private def ionicMovedConfiguration (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial) (a : ι) (z : Spatial)
    (hc' : Pairwise fun i j => 4 * r ≤ dist (ionicMovedCentres c a z i) (ionicMovedCentres c a z j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r) : Configuration m := by
  let p (j : Fin m.nuclei) := Y.val j + if ν j = a then z else 0
  have hNear (j : Fin m.nuclei) : dist (p j) (ionicMovedCentres c a z (ν j)) ≤ r :=
    (dist_add_right _ _ _).trans_le (hY j)
  refine ⟨p, ?_⟩
  intro j k hjk
  by_cases hLabel : ν j = ν k
  · apply Y.property
    exact add_right_cancel (by simpa only [p, hLabel] using hjk)
  · have hTriangle := dist_triangle (ionicMovedCentres c a z (ν j)) (p j) (ionicMovedCentres c a z (ν k))
    rw [dist_comm (ionicMovedCentres c a z (ν j)) (p j), hjk] at hTriangle
    have hJ := hNear j
    rw [hjk] at hJ
    exfalso
    linarith only [hTriangle, hJ, hNear k, hc' hLabel, hr]

set_option maxHeartbeats 3200000 in
/-- Lift a displacement path at a strict field cutoff to the true
ground-energy sublevel, carrying a single original correlated trial.
The placement only moves the selected nuclear fragment. -/
theorem joinedIn_of_ionicShiftField_strict_cut
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {h θ : ℝ} {z : Spatial}
    (hCut :
      let F := representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
      closedFragmentEnergyForm m Y m.electrons u.val + (θ - F 0) ≤ h)
    (hPath :
      let F := representativeIonicShiftField m Y ν σ a q
        (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
      let G := labelledBallExterior (fun b : {b : ι // b ≠ a} => c b.val - c a) (fun _ => 4 * r)
      JoinedIn (G ∩ {y | F y < θ}) 0 z) :
    ∃ W : Configuration m,
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧
      JoinedIn {Z : Configuration m | groundEnergy m Z < h} Y W := by
  let F := representativeIonicShiftField m Y ν σ a q
    (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
  let G := labelledBallExterior (fun b : {b : ι // b ≠ a} => c b.val - c a) (fun _ => 4 * r)
  let A := G ∩ {z | F z < θ}
  change JoinedIn A 0 z at hPath
  have h0 : (0 : Spatial) ∈ A := hPath.source_mem
  have hPlaceSep (y : A) : ∀ b ≠ a, 4 * r ≤ dist y.val (c b - c a) :=
    fun b hb => (y.property.1 (⟨b, hb⟩ : {b : ι // b ≠ a})).le
  let place (y : A) := ionicMovedConfiguration m Y ν hr c a y.val
    (ionicMovedCentres_pairwise c a hc (hPlaceSep y)) hY
  have hPlaceCont : Continuous place :=
    (continuous_pi fun j => continuous_const.add
      (if hh : ν j = a then by simp [hh]; exact continuous_subtype_val
        else by simp only [if_neg hh]; exact continuous_const)).subtype_mk _
  have hStartPlace : place ⟨0, h0⟩ = Y := by
    apply Subtype.ext
    funext j
    change Y.val j + (if ν j = a then (0 : Spatial) else 0) = _
    simp only [ite_self, add_zero]
  have hEnergy (y : A) : groundEnergy m (place y) < h := by
    obtain ⟨v, _, hvM, hvE⟩ := rigidOccupationClosedTransport_energy_eq_ionicShiftField
      m Y (place y) ν σ a q hσ hr c hc hY u y.val (hPlaceSep y) (fun _ => rfl)
    have hStrict : closedFragmentEnergyForm m (place y) m.electrons v < h := by
      rw [hvE]
      have hy : F y.val < θ := y.property.2
      have hC : closedFragmentEnergyForm m Y m.electrons u.val + (θ - F 0) ≤ h := hCut
      change closedFragmentEnergyForm m Y m.electrons u.val + (F y.val - F 0) < h
      linarith only [hy, hC]
    have hOne : closedMass v = 1 := hvM.trans hu
    have hSq : ‖formEmbedding m.electrons v‖ ^ (2 : ℕ) = 1 :=
      (closedMass_eq_norm_sq_formEmbedding v).symm.trans hOne
    have hNorm : ‖formEmbedding m.electrons v‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hSq)
    have hGround : groundEnergy m (place y) ≤ closedFragmentEnergyForm m (place y) m.electrons v := by
      rw [← fragmentGroundEnergy_neutral,
        closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m (place y) _ 0 _ hOne]
      exact closedFragmentTrialEnergy_ge_ground_of_norm_one m (place y) _ 0 _ hNorm
    exact hGround.trans_lt hStrict
  let p := hPath.somePath
  let p' : Path (⟨0, h0⟩ : A) ⟨z, hPath.target_mem⟩ :=
    { toFun := fun t => ⟨p t, hPath.somePath_mem t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  have hLift : JoinedIn {Z : Configuration m | groundEnergy m Z < h}
      (place ⟨0, h0⟩) (place ⟨z, hPath.target_mem⟩) :=
    ⟨p'.map hPlaceCont, fun t => hEnergy (p' t)⟩
  exact ⟨place ⟨z, hPath.target_mem⟩, fun _ => rfl, hStartPlace ▸ hLift⟩

set_option maxHeartbeats 3300000 in
/-- Starting with a strict normalized trial in one occupation, the exact
rigid path keeps the true energy below the initial ceiling. It either
has endpoints at arbitrary displacement radii or enters a prescribed
contact shell with every spectator distance still above that shell. -/
theorem ionicPhysicalEscape_unbounded_or_contact_shell
    [Nontrivial ι] (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (σ : Fin m.electrons → ι) (a : ι) (q : ElectronAllocation ι m.electrons)
    (hσ : clusterAssignmentAllocation σ = q)
    {r : ℝ} (hr : 0 < r) (c : ι → Spatial)
    (hc : Pairwise fun i j => 4 * r ≤ dist (c i) (c j)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) (hu : closedMass u.val = 1)
    {h s : ℝ} (huE : closedFragmentEnergyForm m Y m.electrons u.val < h) (hs : 4 * r < s)
    (hInitial : ∀ b ≠ a, s ≤ dist (c a) (c b)) :
    let U := {W : Configuration m | groundEnergy m W < h}
    (∀ L : ℝ, ∃ (z : Spatial) (W : Configuration m), L ≤ ‖z‖ ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧ JoinedIn U Y W) ∨
    ∃ (z : Spatial) (W : Configuration m),
      (∀ b ≠ a, s ≤ dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b)) ∧
      (∃ b ≠ a, dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b) = s) ∧
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧ JoinedIn U Y W := by
  intro U
  let J := {b : ι // b ≠ a}
  letI : Nonempty J := ⟨⟨(exists_ne a).choose, (exists_ne a).choose_spec⟩⟩
  let centres (b : J) := c b.val - c a
  let G := labelledBallExterior centres (fun _ => 4 * r)
  let F := representativeIonicShiftField m Y ν σ a q
    (occupationAssignmentPhysicalComponent r c σ (formEmbedding m.electrons u.val))
  let θ := F 0 + (h - closedFragmentEnergyForm m Y m.electrons u.val)
  let A := G ∩ {z | F z < θ}
  have hStart (b : J) : s ≤ dist 0 (centres b) := by
    change s ≤ dist 0 (c b.val - c a)
    rw [dist_comm, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hInitial b.val b.property
  have hθ : F 0 < θ := lt_add_of_pos_right _ (sub_pos.mpr huE)
  have h0 : (0 : Spatial) ∈ A := ⟨fun b => hs.trans_le (hStart b), hθ⟩
  have hG : G ⊆ ionicShiftExterior c a r := fun _ hz b =>
    (show 2 * r < 4 * r by linarith only [hr]).trans (hz b)
  have hPhys := representativeIonicShiftField_continuousOn_and_localBallMean m Y ν σ a q c hY u
  have hPlaceSep (z : A) : ∀ b ≠ a, 4 * r ≤ dist z.val (c b - c a) :=
    fun b hb => (z.property.1 (⟨b, hb⟩ : J)).le
  let place (z : A) := ionicMovedConfiguration m Y ν hr c a z.val
    (ionicMovedCentres_pairwise c a hc (hPlaceSep z)) hY
  have hPlaceCont : Continuous place :=
    (continuous_pi fun j => continuous_const.add
      (if h : ν j = a then by simp [h]; exact continuous_subtype_val
        else by simp only [if_neg h]; exact continuous_const)).subtype_mk _
  have hStartPlace : place ⟨0, h0⟩ = Y := by
    apply Subtype.ext
    funext j
    change Y.val j + (if ν j = a then (0 : Spatial) else 0) = _
    simp only [ite_self, add_zero]
  have hEnergy (z : A) : place z ∈ U := by
    obtain ⟨v, _, hvM, hvE⟩ := rigidOccupationClosedTransport_energy_eq_ionicShiftField
      m Y (place z) ν σ a q hσ hr c hc hY u z.val (hPlaceSep z) (fun _ => rfl)
    have hStrict : closedFragmentEnergyForm m (place z) m.electrons v < h := by
      rw [hvE]
      have hz : F z.val < θ := z.property.2
      dsimp only [θ] at hz
      linarith only [hz]
    have hOne : closedMass v = 1 := hvM.trans hu
    have hSq : ‖formEmbedding m.electrons v‖ ^ (2 : ℕ) = 1 :=
      (closedMass_eq_norm_sq_formEmbedding v).symm.trans hOne
    have hNorm : ‖formEmbedding m.electrons v‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hSq)
    have hGround : groundEnergy m (place z) ≤ closedFragmentEnergyForm m (place z) m.electrons v := by
      rw [← fragmentGroundEnergy_neutral,
        closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m (place z) _ 0 _ hOne]
      exact closedFragmentTrialEnergy_ge_ground_of_norm_one m (place z) _ 0 _ hNorm
    exact hGround.trans_lt hStrict
  have hLift {z : Spatial} (hz : JoinedIn A 0 z) : ∃ W : Configuration m,
      (∀ j, W.val j = Y.val j + if ν j = a then z else 0) ∧ JoinedIn U Y W := by
    let p := hz.somePath
    let p' : Path (⟨0, h0⟩ : A) ⟨z, hz.target_mem⟩ :=
      { toFun := fun t => ⟨p t, hz.somePath_mem t⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    refine ⟨place ⟨z, hz.target_mem⟩, fun _ => rfl, ?_⟩
    rw [← hStartPlace]
    exact ⟨p'.map hPlaceCont, fun t => hEnergy (p' t)⟩
  rcases strict_component_unbounded_or_contact_shell_of_ballMean centres (fun _ => 4 * r) (fun _ => s)
      (fun _ => hs) (hPhys.1.mono hG) (fun z hz => hPhys.2 z (hG hz)) hStart hθ with hFar | hContact
  · left
    intro L
    obtain ⟨z, hz, hzL⟩ := hFar L
    obtain ⟨W, hW, hPath⟩ := hLift hz
    exact ⟨z, W, hzL, hW, hPath⟩
  · right
    obtain ⟨z, hz, hSeps, ⟨b, hb⟩⟩ := hContact
    obtain ⟨W, hW, hPath⟩ := hLift hz
    have hEq (b : J) : dist (ionicMovedCentres c a z a) (ionicMovedCentres c a z b.val) =
        dist z (centres b) := by
      simp [ionicMovedCentres, b.property, centres, dist_eq_norm,
        show c a + z - c b.val = z - (c b.val - c a) by abel]
    exact ⟨z, W, fun b hb => (hEq ⟨b, hb⟩).symm ▸ hSeps ⟨b, hb⟩,
      ⟨b.val, b.property, (hEq b).trans hb⟩, hW, hPath⟩

end Isomerization
