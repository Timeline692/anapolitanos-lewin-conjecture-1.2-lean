import Isomerization.ClusterDirichletApproximation
import Isomerization.CoulombComplementCoercivity

open Set
open scoped ContDiff ENNReal

noncomputable section

namespace Isomerization

universe u

variable {ι : Type u} [Fintype ι] [Nonempty ι] {n : ℕ}

omit [Nonempty ι] in
private theorem clusterInteriorCutoff_norm_le_one (R : ℝ) (c : ι → Spatial) (x : Positions n) :
    ‖clusterInteriorCutoff R c x‖ ≤ 1 := by
  have h := clusterInteriorCutoff_mem_Icc R c x
  simpa only [Real.norm_of_nonneg h.1] using h.2

private theorem clusterInteriorCutoff_derivative_norm_le {R : ℝ} (hR : 0 < R)
    (c : ι → Spatial) (x : Positions n) (i : Fin n) (j : Fin 3) :
    ‖fderiv ℝ (clusterInteriorCutoff R c) x (coordinateDirection i j)‖ ≤
      clusterInteriorCutoff_derivative_le.{u}.choose / R := by
  simpa only [Real.norm_eq_abs] using clusterInteriorCutoff_derivative_le.{u}.choose_spec.2 hR c x i j

/-- Multiply a form state by the smooth cutoff to the cluster interiors. -/
def clusterInteriorMultiplier (c : ι → Spatial) {R : ℝ} (hR : 0 < R) :
    sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n :=
  scalarMultiplier (clusterInteriorCutoff R c) (clusterInteriorCutoff_smooth R c)
    (clusterInteriorCutoff_norm_le_one R c) (clusterInteriorCutoff_derivative_norm_le hR c)
    (clusterInteriorCutoff_perm R c)

theorem clusterInteriorMultiplier_mem_closedDirichletFormDomain (c : ι → Spatial) {R : ℝ} (hR : 0 < R)
    (hlarge : 2 * (1 + Real.log ((n : ℝ) + 1)) + Real.log (Fintype.card ι : ℝ) ≤ 2 * R)
    (u : sobolevGraphClosure n) :
    clusterInteriorMultiplier c hR u ∈ closedDirichletFormDomain (multiClusterInteriorRegion (4 * R) c) := by
  unfold clusterInteriorMultiplier
  apply scalarMultiplier_mem_closedDirichletFormDomain
  intro x hx
  change x ∉ multiClusterExteriorRegion ((4 * R) / 2) c
  intro h
  apply hx (clusterInteriorCutoff_eq_zero_of_far hR hlarge c x ?_)
  simpa only [multiClusterExteriorRegion, mem_setOf_eq, show 2 * (4 * R / 2) = 4 * R by ring] using h

/-- The cutoff approximates every normalized ground vector in the physical
norm with an error uniform on compact internal cluster shapes. -/
theorem uniform_clusterInteriorMultiplier_embedding_close_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L M : ℝ, 0 < a ∧ 0 < L ∧ 0 ≤ M ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ {R : ℝ} (hR : 0 < R) (u : sobolevGraphClosure n),
      IsClosedFragmentGroundMinimizer m Y n u →
      ‖formEmbedding n u - formEmbedding n (clusterInteriorMultiplier c hR u)‖ ^ 2 ≤
        Real.exp (-2 * a * R) * M := by
  obtain ⟨a, L, M, ha, hL, hM, hTail⟩ := uniform_ground_exponential_exterior_tail_on_compact m ν hn hnZ hK hne
  refine ⟨a, L, M, ha, hL, hM, fun Q hQ Y c hY hsep R hR u hu => ?_⟩
  let A : Set (Positions n) := multiClusterExteriorRegion (R / 2) c
  have hA : MeasurableSet A := measurableSet_multiClusterExteriorRegion _ _
  have hOne (x : Positions n) (hx : x ∉ A) : clusterInteriorCutoff R c x = 1 := by
    apply clusterInteriorCutoff_eq_one_of_near hR c x
    have hx' : x ∈ multiClusterInteriorRegion R c := hx
    exact fun i => let ⟨j, hj⟩ := (mem_multiClusterInteriorRegion R c x).mp hx' i; ⟨j, hj.le⟩
  have hA_bound : closedMassOn A u ≤ Real.exp (-2 * a * R) * M := by
    apply closedMassOn_le_of_jetLIntegral_le A u (mul_nonneg (Real.exp_nonneg _) hM)
    simpa only [A, show -4 * a * (R / 2) = -2 * a * R by ring] using hTail Q hQ Y c hY hsep u hu (R / 2)
  have hClose := closedMass_difference_scalarMultiplier_le_massOn A hA
    (clusterInteriorCutoff R c) (clusterInteriorCutoff_smooth R c) (clusterInteriorCutoff_norm_le_one R c)
    (clusterInteriorCutoff_derivative_norm_le hR c) (clusterInteriorCutoff_perm R c)
    (clusterInteriorCutoff_mem_Icc R c) hOne u
  change closedMass (u - clusterInteriorMultiplier c hR u) ≤ _ at hClose
  rw [closedMass_eq_norm_sq_formEmbedding, map_sub] at hClose
  exact hClose.trans hA_bound

/-- Strictly subunit physical cutoff error on normalized ground states
preserves the dimension of the trial ground space. -/
theorem cutoff_embedding_injOn_groundSpace (m : Molecule) (Y : Configuration m)
    (F : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n) {δ : ℝ} (hδ : δ < 1)
    (hcut : ∀ u, IsClosedFragmentGroundMinimizer m Y n u →
      ‖formEmbedding n u - formEmbedding n (F u)‖ ^ 2 ≤ δ) :
    InjOn (fun u => formEmbedding n (F u)) (closedFragmentGroundSpace m Y n) := by
  intro u hu v hv heq
  by_contra huv
  let w := u - v
  have hw : w ∈ closedFragmentGroundSpace m Y n := (closedFragmentGroundSpace m Y n).sub_mem hu hv
  have hwne : w ≠ 0 := sub_ne_zero.mpr huv
  have hNonzero : ‖formEmbedding n w‖ ≠ 0 := by
    intro h
    apply hwne (formEmbedding_injective n ((norm_eq_zero.mp h).trans (map_zero _).symm))
  let t : ℝ := ‖formEmbedding n w‖⁻¹
  let z := (t : ℂ) • w
  have ht : 0 < t := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hNonzero.symm)
  have hzNorm : ‖formEmbedding n z‖ = 1 := by
    rw [show z = (t : ℂ) • w from rfl, map_smul, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    exact inv_mul_cancel₀ hNonzero
  have hz : IsClosedFragmentGroundMinimizer m Y n z :=
    isClosedFragmentGroundMinimizer_of_mem_groundSpace ((closedFragmentGroundSpace m Y n).smul_mem _ hw) hzNorm
  have hCutZero : formEmbedding n (F z) = 0 := by
    change formEmbedding n (F u) = formEmbedding n (F v) at heq
    dsimp only [z, w]
    rw [map_smul, map_smul, map_sub, map_sub, heq, sub_self, smul_zero]
  have h := hcut z hz
  rw [hCutZero, sub_zero, hzNorm, one_pow] at h
  exact (not_le_of_gt hδ) h

/-- At each fixed shape and separated configuration, the orthogonal
complement of the cutoff ground space retains a strictly positive form gap
for all sufficiently large cutoff radii. -/
theorem clusterInteriorMultiplier_complementGap_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ L : ℝ, 0 < L ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => L ≤ dist (c j) (c k)) →
      ∃ g R₀ : ℝ, 0 < g ∧ 0 < R₀ ∧ ∀ {R : ℝ} (hR : 0 < R), R₀ ≤ R →
        ∀ v : sobolevGraphClosure n,
          (∀ u, IsClosedFragmentGroundMinimizer m Y n u →
            inner ℂ (formEmbedding n (clusterInteriorMultiplier c hR u)) (formEmbedding n v) = 0) →
          (fragmentGroundEnergy m Y n + g) * closedMass v ≤ closedFragmentEnergyForm m Y n v := by
  obtain ⟨a, L, M, ha, hL, hM, hClose⟩ := uniform_clusterInteriorMultiplier_embedding_close_on_compact m ν hn hnZ hK hne
  refine ⟨L, hL, fun Q hQ Y c hY hsep => ?_⟩
  obtain ⟨g, hg, hGap⟩ := coulombHamiltonian_dirichletComplementGap_of_le_charge m Y hnZ
  let R₀ := 1 + M / a
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; positivity
  refine ⟨g / 2, R₀, half_pos hg, hR₀, ?_⟩
  intro R hR hRge v hv
  have hsmall : Real.exp (-2 * a * R) * M ≤ 1 / 2 := by
    have hRM : M / a ≤ R := (le_add_of_nonneg_left zero_le_one).trans hRge
    have hMle := (div_le_iff₀ ha).mp hRM
    rw [show -2 * a * R = -(2 * a * R) by ring, Real.exp_neg, inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hMle, Real.add_one_le_exp (2 * a * R)]
  have h := (hGap (clusterInteriorMultiplier c hR) (δ := 1 / 2) (by norm_num)
    (fun u hu => (hClose Q hQ Y c hY hsep hR u hu).trans hsmall)).2 v hv
  linarith only [h]

/-- On the same complement, the excess form controls the full graph norm. -/
theorem clusterInteriorMultiplier_complementCoercive_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ L : ℝ, 0 < L ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => L ≤ dist (c j) (c k)) →
      ∃ ε R₀ : ℝ, 0 < ε ∧ 0 < R₀ ∧ ∀ {R : ℝ} (hR : 0 < R), R₀ ≤ R →
        ∀ v : sobolevGraphClosure n,
          (∀ u, IsClosedFragmentGroundMinimizer m Y n u →
            inner ℂ (formEmbedding n (clusterInteriorMultiplier c hR u)) (formEmbedding n v) = 0) →
          ε * ‖v‖ ^ 2 ≤ (closedFragmentGroundExcessPair m Y n v v).re := by
  obtain ⟨L, hL, hGap⟩ := clusterInteriorMultiplier_complementGap_on_compact m ν hn hnZ hK hne
  refine ⟨L, hL, fun Q hQ Y c hY hsep => ?_⟩
  obtain ⟨g, R₀, hg, hR₀, h⟩ := hGap Q hQ Y c hY hsep
  refine ⟨coulombComplementCoercivityConstant m Y n g, R₀,
    coulombComplementCoercivityConstant_pos m Y n hg, hR₀, fun hR hRge v hv => ?_⟩
  apply closedFragmentGroundExcessPair_coercive_of_massGap m Y hg v
  rw [closedFragmentGroundExcessPair_diag_re]
  have hMass := h hR hRge v hv
  linarith only [hMass]

end Isomerization
