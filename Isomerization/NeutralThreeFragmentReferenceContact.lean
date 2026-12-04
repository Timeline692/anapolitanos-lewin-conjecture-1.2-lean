import Isomerization.ClosePairNeutralReferenceRay
import Isomerization.ClosePairNeutralSpectatorContact
import Isomerization.FragmentSupportedReferenceFactor

open Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι]

omit [Nontrivial ι] in
private theorem sum_three_reference_labels {A : Type*} [AddCommMonoid A]
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k) (f : ι → A) :
    (∑ l, f l) = f i + f j + f k := by
  have hAll : ({i, j, k} : Finset ι) = Finset.univ := by
    ext l
    simpa only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true] using hCover l
  rw [← hAll, Finset.sum_insert (show i ∉ ({j, k} : Finset ι) by simp [hij, hik]),
    Finset.sum_pair hjk, add_assoc]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
/-- A fixed all-neutral three-fragment reference pair of length
`z ^ 16` admits a distant product entrance. The actual spectator
reaches its first contact at distance `z`, with the pair untouched and
with a strict inverse-sixth margin at the original pair scale. -/
theorem exists_neutralThreeFragment_reference_first_contact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (Q : ∀ l, Configuration (nuclearFragment m ν l))
    (hOpt : (∑ l, fragmentGroundEnergy (nuclearFragment m ν l) (Q l) (nuclearFragment m ν l).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons) :
    let E := fragmentThreshold (nuclearFragment m ν) Q m.electrons
    ∃ δ Z L : ℝ, 0 < δ ∧ 1 ≤ Z ∧ 1 ≤ L ∧ ∀ z ≥ Z, ∃ e : {e : Spatial // ‖e‖ = 1},
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (Y, c) ∈ fixedShapeCentreLayouts m ν Q →
      c j - c i = z ^ (16 : ℕ) • e.val →
      L * z ^ (96 : ℕ) ≤ dist (c i) (c k) →
      L * z ^ (96 : ℕ) ≤ dist (c j) (c k) →
      ∃ (b : ι) (v : Spatial) (W : Configuration m),
        let d := ionicMovedCentres c k v
        (b = i ∨ b = j) ∧ (W, d) ∈ fixedShapeCentreLayouts m ν Q ∧
        (∀ l, W.val l = Y.val l + if ν l = k then v else 0) ∧
        nuclearSubsetConfiguration m W ν {i, j} = nuclearSubsetConfiguration m Y ν {i, j} ∧
        dist (d i) (d j) = z ^ (16 : ℕ) ∧ dist (d k) (d b) = z ∧
        (∀ a ≠ k, z ≤ dist (d k) (d a)) ∧
        (∀ l, dist (W.val l) (d (ν l)) ≤ z / 32) ∧
        JoinedIn {X : Configuration m | groundEnergy m X < E - δ / z ^ (96 : ℕ)} Y W ∧
        (∃ u ∈ closedDirichletFormDomain
            (clusterOccupationSector (z / 32) d (neutralFragmentAllocation m ν)),
          closedMass u = 1 ∧ closedFragmentEnergyForm m W m.electrons u < E - δ / z ^ (96 : ℕ)) ∧
        let M := nuclearSubset m ν {i, j}
        let S := nuclearFragment m ν k
        ∃ (ψ : Spinor M.electrons) (χ : Spinor S.electrons), testState ψ ∧ testState χ ∧
          (∀ t x, ψ t x ≠ 0 → x ∈ clusterOccupationSector (z / 32) (d ∘ closePairFragmentLabel i j)
            (neutralFragmentAllocation M (nuclearSubsetInsertLabel m ν i {j}))) ∧
          (∀ t x, χ t x ≠ 0 → ∀ l, dist (x l) (d k) < z / 32) ∧
          fragmentEnergyForm M (nuclearSubsetConfiguration m W ν {i, j}) M.electrons ψ <
            fragmentGroundEnergy (nuclearFragment m ν i) (Q i) (nuclearFragment m ν i).electrons +
              fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (nuclearFragment m ν j).electrons -
              (2 * δ) / z ^ (96 : ℕ) ∧
          fragmentEnergyForm S (nuclearFragmentConfiguration m W ν k) S.electrons χ <
            fragmentGroundEnergy S (Q k) S.electrons + (δ / 2) / z ^ (96 : ℕ) := by
  intro E
  classical
  let M := nuclearSubset m ν {i, j}
  let τ := nuclearSubsetInsertLabel m ν i {j}
  let q := neutralFragmentAllocation m ν
  let F (l : ι) := fragmentGroundEnergy (nuclearFragment m ν l) (Q l) (nuclearFragment m ν l).electrons
  let C := (M.electrons : ℝ) * (q.val k : ℝ) + (M.electrons : ℝ) * (nuclearFragment m ν k).electrons
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨ρ, hρ⟩ := exists_nuclearSubsetPair_reindex m ν hij
  have hElec (b : Bool) :
      (nuclearFragment M τ b).electrons = (nuclearFragment m ν (closePairFragmentLabel i j b)).electrons :=
    (electrons_reindex_nuclei _ _ (ρ b) (fun l => congrArg m.charge (hρ b l))).symm
  have hFineNuc (a : ι) : 0 < (nuclearFragment m ν a).nuclei := by
    obtain ⟨l, hl⟩ := hν a
    exact Finset.card_pos.mpr ⟨l, (mem_nuclearFragmentIndices _ _ _ _).mpr hl⟩
  have hSpectatorPos : 0 < q.val k :=
    nuclearFragment_electrons_pos_of_nuclei_pos m ν k (hFineNuc k)
  let κ : ℝ := 1 / 128
  have hκ : 0 < κ := by norm_num [κ]
  obtain ⟨δ, Z₀, hδ, hZ₀, hPairRef⟩ := exists_inducedClosePair_neutral_reference_ray
    m ν hν Q hij hOpt κ hκ
  obtain ⟨Z₁, hZ₁, hSpectator⟩ := exists_supported_singleFragment_trial_polynomial_margin
    (nuclearFragment m ν k) (Q k) hSpectatorPos le_rfl hκ
      (show 0 < δ / 4 by positivity) 96
  obtain ⟨B, _, hNucRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν)
    (K := {Q}) isCompact_singleton
  let Z := max Z₀ (max Z₁ (32 * B))
  let L := 8 * C / δ + 1
  have hL : 1 ≤ L := by
    dsimp only [L]
    linarith only [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hC) hδ.le]
  refine ⟨δ / 2, Z, L, half_pos hδ, hZ₀.trans (le_max_left _ _), hL, ?_⟩
  intro z hz
  have hz₀ : Z₀ ≤ z := (le_max_left _ _).trans hz
  have hzRest := (le_max_right Z₀ _).trans hz
  have hz₁ : Z₁ ≤ z := (le_max_left _ _).trans hzRest
  have hzOne : 1 ≤ z := hZ₀.trans hz₀
  have hzPos : 0 < z := zero_lt_one.trans_le hzOne
  obtain ⟨e, hPair⟩ := hPairRef z hz₀
  refine ⟨e, ?_⟩
  intro Y c hShape hRay hIK hJK
  let W := nuclearSubsetConfiguration m Y ν {i, j}
  let cp := c ∘ closePairFragmentLabel i j
  let p := neutralFragmentAllocation M τ
  let D := L * z ^ (96 : ℕ) / 2
  let r := 4 * (κ * z)
  have hR : r = z / 32 := by dsimp only [r, κ]; ring
  have hr : 0 < r := by rw [hR]; positivity
  have hD : 0 < D := div_pos (mul_pos (zero_lt_one.trans_le hL) (pow_pos hzPos _)) (by norm_num)
  have hRoom : 4 * r < z := by rw [hR]; linarith only [hzPos]
  have hCount : M.electrons + q.val k = m.electrons := by
    rw [nuclearSubsetPair_electrons_eq m ν hij]
    change (nuclearFragment m ν i).electrons + (nuclearFragment m ν j).electrons +
      (nuclearFragment m ν k).electrons = m.electrons
    rw [← sum_three_reference_labels hij hik hjk hCover (fun a => (nuclearFragment m ν a).electrons),
      sum_nuclearFragment_electrons m ν]
  have hSum : F i + F j + F k = E := (sum_three_reference_labels hij hik hjk hCover F).symm.trans hOpt
  have hRPair : dist (c i) (c j) = z ^ (16 : ℕ) := by
    rw [dist_comm (c i) (c j), dist_eq_norm, hRay, norm_smul, Real.norm_of_nonneg (pow_nonneg hzPos.le _),
      e.property, mul_one]
  have hLong : z ≤ L * z ^ (96 : ℕ) := calc
    z = z ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ z ^ (96 : ℕ) := pow_le_pow_right₀ hzOne (by decide)
    _ = 1 * z ^ (96 : ℕ) := by rw [one_mul]
    _ ≤ L * z ^ (96 : ℕ) := mul_le_mul_of_nonneg_right hL (pow_nonneg hzPos.le _)
  have hPairLong : z ≤ dist (c i) (c j) := by
    rw [hRPair]
    simpa only [pow_one] using (pow_le_pow_right₀ hzOne (by decide : (1 : ℕ) ≤ 16))
  have hFineSep : Pairwise fun a b => z ≤ dist (c a) (c b) := by
    intro a b hab
    rcases hCover a with ha | ha | ha <;> rcases hCover b with hb | hb | hb
    all_goals try (exact (hab (ha.trans hb.symm)).elim)
    · rw [ha, hb]; exact hPairLong
    · rw [ha, hb]; exact hLong.trans hIK
    · rw [ha, hb, dist_comm (c j) (c i)]; exact hPairLong
    · rw [ha, hb]; exact hLong.trans hJK
    · rw [ha, hb, dist_comm (c k) (c i)]; exact hLong.trans hIK
    · rw [ha, hb, dist_comm (c k) (c j)]; exact hLong.trans hJK
  have hDspace : 2 * r + D ≤ L * z ^ (96 : ℕ) := by
    dsimp only [D]
    rw [hR]
    linarith only [hLong, hzPos]
  have hNuclear : ∀ l, dist (Y.val l) (c (ν l)) ≤ r :=
    fun l => mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c
      (fun a j => (hNucRadius Q (mem_singleton _) a j).trans (by
        rw [hR]
        have hBz := (le_max_right Z₁ (32 * B)).trans hzRest
        linarith only [hBz])) hShape l)
  obtain ⟨⟨v, hv, hvM, hvE⟩, _⟩ := hPair Y c hShape hRay
  have hActive : (dirichletTrialEnergies M W (clusterOccupationSector r cp p)).Nonempty :=
    ⟨_, v, ⟨hv, hvM⟩, rfl⟩
  have hRayleigh := (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh M W hv
    (hvM.symm ▸ zero_lt_one)).2
  rw [hvM, div_one] at hRayleigh
  obtain ⟨ψ, hψ, hψSupp, hψEnergy⟩ := exists_supported_fragmentTrial_lt_of_closedDirichletGroundEnergy_lt
    M W _ hActive (hRayleigh.trans_lt hvE)
  have hψE : fragmentEnergyForm M W M.electrons ψ < F i + F j - δ / z ^ (96 : ℕ) := hψEnergy
  obtain ⟨χ, hχ, hχSupp, hχEnergy⟩ := hSpectator z hz₁ (c k)
  have hχE : fragmentEnergyForm (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) (q.val k) χ <
      F k + (δ / 4) / z ^ (96 : ℕ) := by
    rw [hShape k]
    exact hχEnergy
  have hCross : C / D ≤ (δ / 4) / z ^ (96 : ℕ) := by
    have hLC : 8 * C / δ ≤ L := le_add_of_nonneg_right zero_le_one
    have hLC' := (div_le_iff₀ hδ).mp hLC
    apply (div_le_div_iff₀ hD (pow_pos hzPos _)).mpr
    calc
      C * z ^ (96 : ℕ) ≤ (L * δ / 8) * z ^ (96 : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hLC']) (pow_nonneg hzPos.le _)
      _ = δ / 4 * D := by dsimp only [D]; ring
  have hAux : δ / z ^ (96 : ℕ) = 4 * ((δ / 4) / z ^ (96 : ℕ)) := by ring
  have hAux' : (δ / 2) / z ^ (96 : ℕ) = 2 * ((δ / 4) / z ^ (96 : ℕ)) := by ring
  have hBudget : fragmentEnergyForm M W M.electrons ψ +
      fragmentEnergyForm (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) (q.val k) χ +
      C / D < E - (δ / 2) / z ^ (96 : ℕ) := by
    linarith only [hψE, hχE, hCross, hSum, hAux, hAux']
  obtain ⟨b, v', W', hb, hW', hPlace, hCore, hTouch, hAll, hNuc', hPath, u, hu, huM, huE⟩ :=
    neutralClosePairSpectator_reaches_first_contact_of_supported_factors m Y ν hij hik hjk hCover
      Q c hShape q p hElec hCount (by simp [q, neutralFragmentAllocation]) hr hRoom hD
      (fun i j hij => hRoom.le.trans (hFineSep hij)) (fun a ha => hFineSep ha.symm)
      (hDspace.trans hIK) (hDspace.trans hJK) hNuclear hψ hχ hψSupp hχSupp hBudget
  let d := ionicMovedCentres c k v'
  have hi : d i = c i := by simp [d, ionicMovedCentres, hik]
  have hj : d j = c j := by simp [d, ionicMovedCentres, hjk]
  have hk : d k = c k + v' := by simp [d, ionicMovedCentres]
  have hPairPos : dist (d i) (d j) = z ^ (16 : ℕ) := by rw [hi, hj, hRPair]
  change (∀ l, dist (W'.val l) (d (ν l)) ≤ r) at hNuc'
  change u ∈ closedDirichletFormDomain (clusterOccupationSector r d q) at hu
  rw [hR] at hNuc' hu
  refine ⟨b, v', W', hb, hW', hPlace, hCore, hPairPos, hTouch, hAll, hNuc', hPath,
    ⟨u, hu, huM, huE⟩, ψ, translateSpinor v' χ, hψ, translateSpinor_testState hχ v', ?_, ?_, ?_, ?_⟩
  · have hCentres : d ∘ closePairFragmentLabel i j = c ∘ closePairFragmentLabel i j := by
      funext t
      cases t
      · exact hi
      · exact hj
    rw [hCentres]
    simpa only [hR, cp, p] using hψSupp
  · intro t x htx l
    have hSup := hχSupp t (x + fun _ => -v') htx l
    change dist (x l + -v') (c k) < r at hSup
    calc
      dist (x l) (d k) = dist ((x l + -v') + v') (c k + v') := by
        rw [hk, add_assoc, neg_add_cancel, add_zero]
      _ = dist (x l + -v') (c k) := dist_add_right _ _ _
      _ < z / 32 := hR ▸ hSup
  · change fragmentEnergyForm M (nuclearSubsetConfiguration m W' ν {i, j}) M.electrons ψ <
      F i + F j - (2 * (δ / 2)) / z ^ (96 : ℕ)
    rw [hCore, show 2 * (δ / 2) = δ by ring]
    exact hψE
  · have hRigid : nuclearFragmentConfiguration m W' ν k =
        translate (nuclearFragment m ν k) v' (nuclearFragmentConfiguration m Y ν k) := by
      apply Subtype.ext
      funext l
      let n := nuclearFragmentEmbedding m ν k l
      change W'.val n = Y.val n + v'
      rw [hPlace, if_pos (nuclearFragmentEmbedding_label m ν k l)]
    change fragmentEnergyForm (nuclearFragment m ν k) (nuclearFragmentConfiguration m W' ν k)
      (q.val k) (translateSpinor v' χ) < F k + (δ / 2 / 2) / z ^ (96 : ℕ)
    rw [hRigid, fragmentEnergyForm_translate _ _ _ hχ, show δ / 2 / 2 = δ / 4 by ring]
    exact hχE

end Isomerization
