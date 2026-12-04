import Isomerization.ClosedCutoffEstimates
import Isomerization.ClusterDirichletDomain
import Isomerization.ClusterInteriorCutoff
import Isomerization.CoulombGroundState

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

/-- The interior region with every electron within radius `R` of at least
one centre. -/
def multiClusterInteriorRegion (R : ℝ) (c : ι → Spatial) : Set (Positions n) :=
  (multiClusterExteriorRegion (R / 2) c)ᶜ

omit [Fintype ι] [Nonempty ι] in
theorem mem_multiClusterInteriorRegion (R : ℝ) (c : ι → Spatial) (x : Positions n) :
    x ∈ multiClusterInteriorRegion R c ↔ ∀ i, ∃ a, dist (x i) (c a) < R := by
  classical
  have h : 2 * (R / 2) = R := by ring
  simp only [multiClusterInteriorRegion, mem_compl_iff, multiClusterExteriorRegion, mem_setOf_eq,
    h, not_exists, not_forall, not_le]

omit [Nonempty ι] in
theorem multiClusterInteriorRegion_isBounded (R : ℝ) (c : ι → Spatial) :
    Bornology.IsBounded (multiClusterInteriorRegion (n := n) R c) := by
  let B : ℝ := max 0 R + ∑ a, ‖c a‖
  have hB : 0 ≤ B := add_nonneg (le_max_left _ _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  apply (Metric.isBounded_closedBall (x := (0 : Positions n)) (r := B)).subset
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro i
  obtain ⟨a, ha⟩ := (mem_multiClusterInteriorRegion R c x).mp hx i
  have hdist := dist_triangle (x i) (c a) 0
  rw [dist_zero_right, dist_zero_right] at hdist
  exact hdist.trans (add_le_add (ha.le.trans (le_max_right _ _))
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)))

set_option maxHeartbeats 950000 in
/-- Uniform upper and lower bounds for the closed Dirichlet energy obtained
by restricting every electron to the union of the cluster balls. -/
theorem uniform_closedDirichletGroundEnergy_approximation_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L R₀ C : ℝ, 0 < a ∧ 0 < L ∧ 0 < R₀ ∧ 0 ≤ C ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ R : ℝ, R₀ ≤ R →
        (dirichletTrialEnergies m Y (multiClusterInteriorRegion (n := n) (4 * R) c)).Nonempty ∧
        fragmentGroundEnergy m Y n ≤ closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) (4 * R) c) ∧
        closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) (4 * R) c) ≤
          fragmentGroundEnergy m Y n + C * Real.exp (-2 * a * R) / R ^ 2 := by
  obtain ⟨a, L, M, ha, hL, hM, hTail⟩ := uniform_ground_exponential_exterior_tail_on_compact m ν hn hnZ hK hne
  obtain ⟨C₀, hC₀, hGrad⟩ := clusterInteriorCutoff_derivative_sq_sum_le n
  obtain ⟨D₀, _, hDer⟩ := clusterInteriorCutoff_derivative_le
  let H := 2 * (1 + Real.log ((n : ℝ) + 1)) + Real.log (Fintype.card ι : ℝ)
  have hNlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hClog : 0 ≤ Real.log (Fintype.card ι : ℝ) := Real.log_nonneg (by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty ι)))
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let R₀ := 1 + max H (M / a)
  have hmax : 0 ≤ max H (M / a) := hH.trans (le_max_left _ _)
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨a, L, R₀, 2 * C₀ * M, ha, hL, hR₀, by positivity, ?_⟩
  intro Q hQ Y c hY hsep R hR
  have hRpos : 0 < R := hR₀.trans_le hR
  have hRmax : max H (M / a) ≤ R := (le_add_of_nonneg_left zero_le_one).trans hR
  have hHle : H ≤ 2 * R := by linarith only [(le_max_left H (M / a)).trans hRmax, hRpos]
  let T := Real.exp (-2 * a * R) * M
  have hT0 : 0 ≤ T := mul_nonneg (Real.exp_nonneg _) hM
  have hT : T ≤ 1 / 2 := by
    have hMle := (div_le_iff₀ ha).mp ((le_max_right H (M / a)).trans hRmax)
    dsimp only [T]
    rw [show -2 * a * R = -(2 * a * R) by ring, Real.exp_neg, inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hMle, Real.add_one_le_exp (2 * a * R)]
  obtain ⟨u, hu⟩ := exists_closedFragment_groundMinimizer_of_coreCompact m Y n
    (coreMinimizingSeqPhysicalCompact_of_le_charge m Y hnZ)
  let f := clusterInteriorCutoff (n := n) R c
  have hf : ContDiff ℝ ∞ f := clusterInteriorCutoff_smooth R c
  have hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1 := clusterInteriorCutoff_mem_Icc R c
  have hB (x : Positions n) : ‖f x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hRange x).1]; exact (hRange x).2
  have hD (x : Positions n) (i : Fin n) (j : Fin 3) :
      ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D₀ / R := by
    simpa only [Real.norm_eq_abs] using hDer hRpos c x i j
  have hp : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x := clusterInteriorCutoff_perm R c
  let v := scalarMultiplier f hf hB hD hp u
  let A : Set (Positions n) := multiClusterExteriorRegion (R / 2) c
  have hA : MeasurableSet A := measurableSet_multiClusterExteriorRegion _ _
  have hnear (x : Positions n) (hx : x ∉ A) : ∀ i, ∃ j, dist (x i) (c j) ≤ R := by
    have hx' : x ∈ multiClusterInteriorRegion R c := hx
    exact fun i => let ⟨j, hj⟩ := (mem_multiClusterInteriorRegion R c x).mp hx' i; ⟨j, hj.le⟩
  have hMassBound : closedMassOn A u ≤ T := by
    apply closedMassOn_le_of_jetLIntegral_le A u hT0
    have ht := hTail Q hQ Y c hY hsep u hu (R / 2)
    simpa only [A, T, show -4 * a * (R / 2) = -2 * a * R by ring] using ht
  have hMassU : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hLoss := closedMass_sub_scalarMultiplier_le_massOn A hA f hf hB hD hp hRange
    (fun x hx => clusterInteriorCutoff_eq_one_of_near hRpos c x (hnear x hx)) u
  change closedMass u - closedMass v ≤ _ at hLoss
  have hMassv : (1 / 2 : ℝ) ≤ closedMass v := by linarith only [hLoss, hMassU, hMassBound, hT]
  have hMassv0 : 0 < closedMass v := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hMassv
  have hCscale : 0 ≤ C₀ / R ^ 2 := div_nonneg hC₀ (sq_nonneg R)
  have hEnergy := closedFragmentEnergyForm_scalarMultiplier_sub_le_massOn m Y u hu A hA f hf hCscale hB hD hp
    (fun x hx i j => by rw [clusterInteriorCutoff_fderiv_eq_zero_of_near hRpos c x (hnear x hx)]; rfl)
    (hGrad hRpos c)
  change closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v ≤ _ at hEnergy
  have hEnergy' := hEnergy.trans (mul_le_mul_of_nonneg_left hMassBound hCscale)
  have hv : v ∈ closedDirichletFormDomain (multiClusterInteriorRegion (4 * R) c) := by
    apply scalarMultiplier_mem_closedDirichletFormDomain _ f hf hB hD hp (u := u)
    intro x hx
    change x ∉ multiClusterExteriorRegion ((4 * R) / 2) c
    intro h
    apply hx
    apply clusterInteriorCutoff_eq_zero_of_far hRpos hHle c x
    simpa only [multiClusterExteriorRegion, mem_setOf_eq, show 2 * (4 * R / 2) = 4 * R by ring] using h
  have hRayleigh := fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Y hv hMassv0
  refine ⟨⟨_, div_energy_mem_dirichletTrialEnergies m Y hv hMassv0⟩, hRayleigh.1, hRayleigh.2.trans ?_⟩
  apply (div_le_iff₀ hMassv0).mpr
  have hq := mul_le_mul_of_nonneg_left hMassv (mul_nonneg (mul_nonneg zero_le_two hCscale) hT0)
  have heq : 2 * C₀ * M * Real.exp (-2 * a * R) / R ^ 2 = 2 * (C₀ / R ^ 2) * T := by
    dsimp only [T]
    ring
  rw [heq]
  nlinarith only [hEnergy', hq]

end Isomerization
