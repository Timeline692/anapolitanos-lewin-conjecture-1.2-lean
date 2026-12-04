import Isomerization.MultiClusterNeutralReferenceFamily
import Isomerization.MultiClusterSelectedOccupationContact
import Isomerization.MultiClusterChargedSelectedContactJoin

open Filter Metric Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

set_option maxRecDepth 9000 in
set_option maxHeartbeats 11000000 in
/-- Connectivity of the labelled neutral reference family suffices for
the fixed-shape connection, even if the selected optimal occupation
can be charged. An attractive charged reference enters the same
component through the neutral reference on that very pair. -/
theorem exists_multiCluster_fixedShape_connection_of_neutral_referenceFamily
    {ι : Type*} [Fintype ι] [Nontrivial ι] [LinearOrder ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    (Q : ∀ j, Configuration (nuclearFragment m ν j))
    (hConnect : ∀ (γ G L : ℝ), 0 < γ → 1 ≤ G → 1 ≤ L →
      ∃ F : NeutralPairReferenceFamily m ν Q γ G L,
        ∀ a b (hab : a ≠ b) i j (hij : i ≠ j), JoinedIn
          {Z | groundEnergy m Z < fragmentThreshold (nuclearFragment m ν) Q m.electrons}
          (F.reference a b hab) (F.reference i j hij)) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Y W : Configuration m) (c d : ι → Spatial),
      (Pairwise fun i j => R ≤ dist (c i) (c j)) → (Pairwise fun i j => R ≤ dist (d i) (d j)) →
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q → (W, d) ∈ fixedShapeCentreLayouts m ν Q →
      groundEnergy m Y < E → groundEnergy m W < E → JoinedIn {Z | groundEnergy m Z < E} Y W := by
  intro E
  classical
  obtain ⟨T, γ, hT, hγ, hContact⟩ := exists_fixedShape_isolatedOptimal_contact_branches m ν hν hn Q
  let sub := {Z | groundEnergy m Z < E}
  let Optimal (q : ElectronAllocation ι m.electrons) :=
    (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) = E
  let charge (q : ElectronAllocation ι m.electrons) (j : ι) : ℝ :=
    ((nuclearFragment m ν j).electrons : ℝ) - q.val j
  obtain ⟨i₀, j₀, h₀⟩ := exists_pair_ne ι
  have hDispatch :
      ∃ (G L S : ℝ) (F : NeutralPairReferenceFamily m ν Q γ G L),
        (∀ a b (hab : a ≠ b), JoinedIn sub (F.reference a b hab) (F.reference i₀ j₀ h₀)) ∧
        ∀ s ≥ S, 1 ≤ s → ∀ (W : Configuration m) (d : ι → Spatial)
          (q : ElectronAllocation ι m.electrons) (a b : ι),
          (W, d) ∈ fixedShapeCentreLayouts m ν Q → Optimal q → a ≠ b → charge q a ≠ 0 →
          (∀ j k, j ≠ k → ¬ (j = a ∧ k = b) → ¬ (j = b ∧ k = a) →
            s ^ (24 : ℕ) / 4 ≤ dist (d j) (d k)) →
          ((charge q a * charge q b < 0 ∧ dist (d a) (d b) = s) ∨
            (charge q b = 0 ∧ (Pairwise fun j k => s / 2 ≤ dist (d j) (d k)) ∧
              dist (d a) (d b) ≤ 2 * s ∧ (∀ j, dist (W.val j) (d (ν j)) ≤ 4 * Real.sqrt s) ∧
              ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * Real.sqrt s) d q),
                closedMass v = 1 ∧ closedFragmentEnergyForm m W m.electrons v < E - γ / s ^ (6 : ℕ))) →
          JoinedIn sub W (F.reference i₀ j₀ h₀) := by
    by_cases hIonic : ∃ q, Optimal q ∧ ∃ i j, charge q i * charge q j ≤ -1
    · obtain ⟨G, L, hG, hL, ref, hRef⟩ := exists_common_strictReference_of_optimal_oppositePair_layouts m ν hn Q hIonic
      obtain ⟨F, hF⟩ := hConnect γ G L hγ hG hL
      obtain ⟨p, hp, i, j, hOpp⟩ := hIonic
      have hij : i ≠ j := by
        intro h
        subst j
        linarith only [hOpp, mul_self_nonneg (charge p i)]
      have hJoin := hRef p i j hp hOpp _ (F.distance i j hij) _ _ (F.shape i j hij) (F.clearance i j hij)
      have hRefTarget : JoinedIn sub ref (F.reference i₀ j₀ h₀) := hJoin.symm.trans (hF i j hij i₀ j₀ h₀)
      obtain ⟨S, hChargeContact⟩ := exists_chargedFirstContact_join_of_reference m ν Q hG hγ ref hRef
      refine ⟨G, L, S, F, (fun a b hab => hF a b hab i₀ j₀ h₀), ?_⟩
      intro s hs hs₁ W d q a b hW hq hab ha hFar hCases
      exact (hChargeContact s hs hs₁ W d q a b hW hq hab ha hFar hCases).trans hRefTarget
    obtain ⟨F, hF⟩ := hConnect γ 1 1 hγ le_rfl le_rfl
    refine ⟨1, 1, 1, F, (fun a b hab => hF a b hab i₀ j₀ h₀), ?_⟩
    intro _ _ _ _ _ q a _ _ hq _ ha _ _
    exfalso
    have hNe : q ≠ neutralFragmentAllocation m ν := by
      intro h
      subst q
      exact ha (sub_self _)
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := exists_electronAllocation_lt_and_gt_of_ne hNe
    have hPos : 0 < charge q i := sub_pos.mpr (by exact_mod_cast hi)
    have hNeg : charge q j < 0 := sub_neg.mpr (by exact_mod_cast hj)
    exact hIonic ⟨q, hq, i, j, chargeProduct_le_neg_one_of_neg (mul_neg_of_pos_of_neg hPos hNeg)⟩
  obtain ⟨G, L, S, F, hReferenceJoin, hCharged⟩ := hDispatch
  have hPowLimit : Tendsto (fun r : ℝ => r ^ (1 / 24 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hPowLimit.eventually (eventually_ge_atTop (max S F.scale)))
  let R := max T B
  have hJoinOne (Y : Configuration m) (c : ι → Spatial)
      (hC : Pairwise fun i j => R ≤ dist (c i) (c j))
      (hY : (Y, c) ∈ fixedShapeCentreLayouts m ν Q) (hEnergy : groundEnergy m Y < E) :
      JoinedIn sub Y (F.reference i₀ j₀ h₀) := by
    let A := (Finset.univ : Finset ι).offDiag
    have hMem : (i₀, j₀) ∈ A := Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h₀⟩
    obtain ⟨p, hp, hpMin⟩ := Finset.exists_min_image A (fun k => dist (c k.1) (c k.2)) ⟨_, hMem⟩
    let r := dist (c p.1) (c p.2)
    have hRr : R ≤ r := hC (Finset.mem_offDiag.mp hp).2.2
    have hr : T ≤ r := (le_max_left _ _).trans hRr
    have hSep : Pairwise fun j k => r ≤ dist (c j) (c k) := fun j k hjk =>
      hpMin (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hjk⟩)
    let s := r ^ (1 / 24 : ℝ)
    have hsLarge : max S F.scale ≤ s := hB r ((le_max_right _ _).trans hRr)
    obtain ⟨hs, _, W, d, q, a, b, hW, hq, hab, hType, hFar, hPath, hCases⟩ :=
      hContact r hr Y c hY hSep ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2, rfl⟩ E hEnergy
    rcases hType with ha | hNeutral
    · exact hPath.trans (hCharged s ((le_max_left _ _).trans hsLarge) ((by norm_num : (1 : ℝ) ≤ 4).trans hs)
        W d q a b hW hq hab ha hFar hCases)
    rcases hCases with ⟨hOpp, _⟩ | ⟨_, hd, hNear, hNuc, u, hu, hm, he⟩
    · have hz : charge q a = 0 := hNeutral a
      change charge q a * charge q b < 0 at hOpp
      rw [hz, zero_mul] at hOpp
      exact (lt_irrefl _ hOpp).elim
    have hBuf : IsBufferedNeutralPairContact m ν Q a b γ s W d :=
      ⟨hW, hNear, hd, hFar, hNuc, q, hNeutral, ⟨u, hu⟩, hm, he⟩
    exact hPath.trans ((F.absorbs a b hab s ((le_max_right _ _).trans hsLarge) W d hBuf).trans (hReferenceJoin a b hab))
  exact ⟨R, hT.trans (le_max_left _ _), fun Y W c d hc hd hY hW hEY hEW =>
    (hJoinOne Y c hc hY hEY).trans (hJoinOne W d hd hW hEW).symm⟩

end Isomerization
