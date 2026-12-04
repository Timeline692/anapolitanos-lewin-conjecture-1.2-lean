import Isomerization.MultiClusterExterior

open Filter MeasureTheory Set Metric
open scoped BigOperators Topology

noncomputable section

namespace Isomerization

private theorem fragmentThreshold_single (m : Molecule) (Y : Configuration m) (n : ℕ) :
    fragmentThreshold (nuclearFragment m (fun _ => ()))
      (nuclearFragmentConfiguration m Y (fun _ => ())) n = fragmentGroundEnergy m Y n := by
  let ν : Fin m.nuclei → Unit := fun _ => ()
  let M := nuclearFragment m ν ()
  let V := nuclearFragmentConfiguration m Y ν ()
  let E (_ : Unit) (k : ℕ) := fragmentGroundEnergy M V k
  obtain ⟨ρ, hρ⟩ := dissociationThreshold_attained E n
  have hocc : ρ.val () = n := by simpa using ρ.property
  change dissociationThreshold E n = fragmentGroundEnergy m Y n
  rw [← hρ, Fintype.sum_unique, hocc]
  let emb := nuclearFragmentEmbedding m ν ()
  have hRange : range emb = range (id : Fin m.nuclei → Fin m.nuclei) := by
    rw [nuclearFragmentEmbedding_range m ν (), range_id]
    simp [ν]
  obtain ⟨e, he⟩ := exists_nuclearReindex_of_range_eq emb id emb.injective Function.injective_id hRange
  exact (fragmentGroundEnergy_reindex_nuclei M m V Y e
    (fun i => congrArg m.charge (he i)) (fun i => congrArg Y.val (he i)) n).symm

/-- Every normalized smooth minimizing sequence has bounded kinetic energy. -/
theorem fragment_minimizing_sequence_kinetic_bounded (m : Molecule) (Y : Configuration m)
    {n : ℕ} {ψ : ℕ → Spinor n} (hψ : ∀ j, testState (ψ j))
    (hE : Tendsto (fun j => fragmentEnergyForm m Y n (ψ j)) atTop (𝓝 (fragmentGroundEnergy m Y n))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, kineticEnergy (ψ j) ≤ K := by
  obtain ⟨C, _, hC⟩ := fragment_form_uniform_lower m
  obtain ⟨T, hT⟩ := hE.isCompact_insert_range.bddAbove
  let K := 2 * (T - nuclearRepulsion m Y + C * (n : ℝ) * (m.electrons : ℝ))
  have hK (j : ℕ) : kineticEnergy (ψ j) ≤ K := by
    have h := hT (mem_insert_of_mem _ (mem_range_self j))
    dsimp only [K]
    linarith only [h, hC Y n (ψ j) (hψ j)]
  exact ⟨K, (kineticEnergy_nonneg _).trans (hK 0), hK⟩

private theorem ball_compl_eq_multiClusterExteriorRegion_single {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (ball (0 : Positions n) (2 * R))ᶜ = multiClusterExteriorRegion R (fun _ : Unit => 0) := by
  ext x
  have hR' : 0 < 2 * R := by positivity
  simp only [mem_compl_iff, mem_ball, dist_zero_right, pi_norm_lt_iff hR', not_forall,
    not_lt, multiClusterExteriorRegion, mem_setOf_eq]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, fun _ => hi⟩, fun ⟨i, hi⟩ => ⟨i, hi ()⟩⟩

/-- A positive one-electron binding gap prevents any mass of a minimizing
sequence from escaping to infinity. The vacuum has no exterior mass. -/
theorem fragment_minimizing_sequence_tight_of_binding (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hbinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1))
    {ψ : ℕ → Spinor n} (hψ : ∀ j, testState (ψ j))
    (hE : Tendsto (fun j => fragmentEnergyForm m Y n (ψ j)) atTop (𝓝 (fragmentGroundEnergy m Y n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop,
      (∑ s, ∫ x in (ball (0 : Positions n) r)ᶜ, ‖ψ j s x‖ ^ 2) ≤ ε := by
  by_cases hzero : n = 0
  · subst n
    have hball : ball (0 : Positions 0) 1 = univ := by
      ext x
      rw [Subsingleton.elim x (0 : Positions 0)]
      simp
    refine ⟨1, zero_lt_one, Eventually.of_forall fun j => ?_⟩
    rw [hball, compl_univ]
    simpa only [setIntegral_empty, Finset.sum_const_zero] using hε.le
  have hn : 0 < n := Nat.pos_of_ne_zero hzero
  let ν : Fin m.nuclei → Unit := fun _ => ()
  let c : Unit → Spatial := fun _ => 0
  let T := fragmentGroundEnergy m Y n
  let Tprev := fragmentGroundEnergy m Y (n - 1)
  let d := Tprev - T
  have hstrict := hbinding hn
  have hd : 0 < d := sub_pos.mpr hstrict
  let B : ℝ := ∑ a, ‖Y.val a‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hY (a : Fin m.nuclei) : dist (Y.val a) (c (ν a)) ≤ B := by
    rw [show c (ν a) = 0 from rfl, dist_zero_right]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (Y.val i)) (Finset.mem_univ a)
  obtain ⟨C, hC, hmass⟩ := fragmentEnergyForm_exteriorMass_bound m ν n
  have hδ : 0 < d * ε / 2 := by positivity
  obtain ⟨R, hR, hBR, herror⟩ := exists_clusterLocalization_radius n m.electrons hB hC hδ
  have hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b) :=
    fun a b hab => (hab (Subsingleton.elim a b)).elim
  refine ⟨2 * R, by positivity, ?_⟩
  have hnear : ∀ᶠ j in atTop, fragmentEnergyForm m Y n (ψ j) < T + d * ε / 2 :=
    (tendsto_order.mp hE).2 _ (lt_add_of_pos_right _ hδ)
  filter_upwards [hnear] with j hj
  have hm := hmass Y c hR hBR hsep hY (ψ j) (hψ j)
  dsimp only at hm
  rw [fragmentThreshold_single m Y n, fragmentThreshold_single m Y (n - 1)] at hm
  have hm' := hm hstrict.le
  rw [ball_compl_eq_multiClusterExteriorRegion_single hR]
  change multiClusterExteriorMass R c (ψ j) ≤ ε
  apply le_of_mul_le_mul_left _ hd
  change d * multiClusterExteriorMass R c (ψ j) ≤ d * ε
  linarith only [hm', hj, herror]

theorem fragmentGroundEnergy_lt_prev_of_le_charge (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hnZ : n ≤ m.electrons) (hn : 0 < n) :
    fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1) := by
  have h := fragmentGroundEnergy_succ_lt m Y (show n - 1 < m.electrons by omega)
  simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))] using h

theorem fragment_minimizing_sequence_tight (m : Molecule) (Y : Configuration m)
    {n : ℕ} (hnZ : n ≤ m.electrons)
    {ψ : ℕ → Spinor n} (hψ : ∀ j, testState (ψ j))
    (hE : Tendsto (fun j => fragmentEnergyForm m Y n (ψ j)) atTop (𝓝 (fragmentGroundEnergy m Y n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop,
      (∑ s, ∫ x in (ball (0 : Positions n) r)ᶜ, ‖ψ j s x‖ ^ 2) ≤ ε :=
  fragment_minimizing_sequence_tight_of_binding m Y
    (fragmentGroundEnergy_lt_prev_of_le_charge m Y hnZ) hψ hE hε

end Isomerization
