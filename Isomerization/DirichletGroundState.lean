import Isomerization.DirichletL2Compactness
import Isomerization.ClusterDirichletApproximation
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set
open scoped Topology ComplexConjugate

noncomputable section

namespace Isomerization

variable {n : ℕ}

def dirichletExcessPair (m : Molecule) (Y : Configuration m) (A : Set (Positions n)) :
    sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  closedShiftedElectronicPair m Y n (coulombFormShift m n) -
    ((closedDirichletGroundEnergy m Y A - nuclearEnergyShift m Y n : ℝ) : ℂ) • closedMassPair n

def dirichletExcess (m : Molecule) (Y : Configuration m) (A : Set (Positions n))
    (u : sobolevGraphClosure n) : ℝ := (dirichletExcessPair m Y A u u).re

theorem dirichletExcess_eq (m : Molecule) (Y : Configuration m) (A : Set (Positions n))
    (u : sobolevGraphClosure n) : dirichletExcess m Y A u =
      closedFragmentEnergyForm m Y n u - closedDirichletGroundEnergy m Y A * closedMass u := by
  rw [closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n)]
  simp only [dirichletExcess, dirichletExcessPair, closedMass, nuclearEnergyShift,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem dirichletExcess_nonneg (m : Molecule) (Y : Configuration m) {A : Set (Positions n)}
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain A) :
    0 ≤ dirichletExcess m Y A u := by
  have hm : 0 ≤ closedMass u := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  rcases eq_or_lt_of_le hm with hz | hp
  · have hNorm : ‖formEmbedding n u‖ ^ 2 = 0 := (closedMass_eq_norm_sq_formEmbedding u).symm.trans hz.symm
    have hz' : formEmbedding n u = 0 := norm_eq_zero.mp (pow_eq_zero hNorm)
    have hZero : u = 0 := formEmbedding_injective n (hz'.trans (map_zero _).symm)
    simp [hZero, dirichletExcess]
  · have h := (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Y hu hp).2
    rw [dirichletExcess_eq]
    exact sub_nonneg.mpr ((le_div_iff₀ hp).mp h)

theorem dirichletGraph_distance_sq_le (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} {u v : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain A) (hv : v ∈ closedDirichletFormDomain A) :
    dist u v ^ 2 ≤ 4 * (dirichletExcess m Y A u + dirichletExcess m Y A v) +
      (2 * (closedDirichletGroundEnergy m Y A - nuclearEnergyShift m Y n)) *
        dist (formEmbedding n u) (formEmbedding n v) ^ 2 := by
  have hcoerc := ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y (u - v)).1
  change ‖u - v‖ ^ 2 / 2 ≤
    (closedShiftedElectronicPair m Y n (coulombFormShift m n) (u - v) (u - v)).re at hcoerc
  have hpar : dirichletExcess m Y A (u + v) + dirichletExcess m Y A (u - v) =
      2 * (dirichletExcess m Y A u + dirichletExcess m Y A v) := by
    simp only [dirichletExcess, map_add, map_sub, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, Complex.add_re, Complex.sub_re]
    ring
  have hnonneg := dirichletExcess_nonneg m Y ((closedDirichletFormDomain A).add_mem hu hv)
  have hdiff := dirichletExcess_eq m Y A (u - v)
  rw [closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n),
    closedMass_eq_norm_sq_formEmbedding, (formEmbedding n).map_sub] at hdiff
  simp only [dist_eq_norm]
  unfold nuclearEnergyShift
  linarith only [hpar, hnonneg, hcoerc, hdiff]

theorem dirichlet_minimizingSeq_graph_cauchy (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (u : ℕ → sobolevGraphClosure n)
    (hu : ∀ j, u j ∈ closedDirichletFormDomain A) (hm : ∀ j, closedMass (u j) = 1)
    (hE : Tendsto (fun j => closedFragmentEnergyForm m Y n (u j)) atTop
      (𝓝 (closedDirichletGroundEnergy m Y A)))
    (hL2 : CauchySeq (fun j => formEmbedding n (u j))) : CauchySeq u := by
  have hExc : Tendsto (fun j => dirichletExcess m Y A (u j)) atTop (𝓝 0) := by
    simp_rw [dirichletExcess_eq, hm, mul_one]
    simpa only [sub_self] using hE.sub (tendsto_const_nhds (x := closedDirichletGroundEnergy m Y A))
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2
    (fun j => eventually_atTop.2 ⟨(j, j), fun p hp => hp.1⟩)
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := tendsto_atTop.2
    (fun j => eventually_atTop.2 ⟨(j, j), fun p hp => hp.2⟩)
  have hPhys := cauchySeq_iff_tendsto_dist_atTop_0.mp hL2
  have hRight : Tendsto (fun p : ℕ × ℕ =>
      4 * (dirichletExcess m Y A (u p.1) + dirichletExcess m Y A (u p.2)) +
        (2 * (closedDirichletGroundEnergy m Y A - nuclearEnergyShift m Y n)) *
          dist (formEmbedding n (u p.1)) (formEmbedding n (u p.2)) ^ 2) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hExc.comp hfst).add (hExc.comp hsnd)).const_mul 4).add
        ((hPhys.pow 2).const_mul (2 * (closedDirichletGroundEnergy m Y A - nuclearEnergyShift m Y n)))
  have hSq : Tendsto (fun p : ℕ × ℕ => dist (u p.1) (u p.2) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun p => dirichletGraph_distance_sq_le m Y (hu p.1) (hu p.2)) hRight
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hSqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  have he : (Real.sqrt ∘ fun p : ℕ × ℕ => dist (u p.1) (u p.2) ^ 2) =
      fun p => dist (u p.1) (u p.2) := funext (fun _ => Real.sqrt_sq dist_nonneg)
  rw [he, Real.sqrt_zero] at hSqrt
  exact hSqrt

/-- The Rayleigh infimum of a nontrivial bounded Dirichlet domain is taken
by a physical mass-one vector in its completed form domain. -/
theorem exists_closedDirichlet_groundMinimizer (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A)
    (hne : (dirichletTrialEnergies m Y A).Nonempty) :
    ∃ u ∈ closedDirichletFormDomain A, closedMass u = 1 ∧
      closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y A := by
  let E := closedDirichletGroundEnergy m Y A
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hTrial (j : ℕ) : ∃ v ∈ closedDirichletFormDomain A, closedMass v = 1 ∧
      closedFragmentEnergyForm m Y n v < E + ε j := by
    obtain ⟨_, ⟨v, ⟨hv, hm⟩, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right E (hε j))
    exact ⟨v, hv, hm, h⟩
  choose u hu hm hEn using hTrial
  have hFloor (j : ℕ) : E ≤ closedFragmentEnergyForm m Y n (u j) :=
    csInf_le ⟨_, fun _ => fragmentGroundEnergy_le_of_mem_dirichletTrialEnergies m Y⟩ ⟨u j, ⟨hu j, hm j⟩, rfl⟩
  have hUp : Tendsto (fun j => E + ε j) atTop (𝓝 E) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := E)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hE : Tendsto (fun j => closedFragmentEnergyForm m Y n (u j)) atTop (𝓝 E) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp hFloor (fun j => (hEn j).le)
  obtain ⟨U, hU⟩ := hE.isCompact_insert_range.bddAbove
  let R := Real.sqrt (max (2 * (U - nuclearEnergyShift m Y n)) 0)
  have hBound (j : ℕ) : ‖u j‖ ≤ R := by
    have hcoerc := ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y (u j)).1
    change ‖u j‖ ^ 2 / 2 ≤
      (closedShiftedElectronicPair m Y n (coulombFormShift m n) (u j) (u j)).re at hcoerc
    have he := closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n) (u j)
    rw [hm j, mul_one] at he
    have heU := hU (mem_insert_of_mem _ (mem_range_self j))
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (le_max_right _ _)]
    unfold nuclearEnergyShift
    have hb := le_max_left (2 * (U - nuclearEnergyShift m Y n)) 0
    unfold nuclearEnergyShift at hb
    linarith only [hcoerc, he, heU, hb]
  obtain ⟨φ, v, hφ, hL2⟩ := exists_dirichlet_physical_subsequence A hA u hu hBound
  have hc := dirichlet_minimizingSeq_graph_cauchy m Y (u ∘ φ) (fun j => hu (φ j))
    (fun j => hm (φ j)) (hE.comp hφ.tendsto_atTop) hL2.cauchySeq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hClosed : IsClosed (closedDirichletFormDomain A : Set (sobolevGraphClosure n)) :=
    Submodule.isClosed_topologicalClosure _
  refine ⟨w, hClosed.mem_of_tendsto hw (Eventually.of_forall fun j => hu (φ j)), ?_, ?_⟩
  · have hlim := (continuous_closedMass n).continuousAt.tendsto.comp hw
    change Tendsto (fun j => closedMass (u (φ j))) atTop (𝓝 (closedMass w)) at hlim
    exact tendsto_nhds_unique hlim (by simpa only [hm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  · exact tendsto_nhds_unique ((continuous_closedFragmentEnergyForm m Y n).continuousAt.tendsto.comp hw)
      (hE.comp hφ.tendsto_atTop)

set_option maxHeartbeats 1200000 in
/-- A normalized Dirichlet minimizer satisfies the weak eigen-equation
against every vector in its closed Dirichlet form domain. -/
theorem closedDirichlet_groundMinimizer_weakEigen (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} {u v : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain A) (hm : closedMass u = 1)
    (he : closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y A)
    (hv : v ∈ closedDirichletFormDomain A) :
    closedShiftedElectronicPair m Y n (coulombFormShift m n) v u =
      ((closedDirichletGroundEnergy m Y A - nuclearEnergyShift m Y n : ℝ) : ℂ) *
        inner ℂ (formEmbedding n v) (formEmbedding n u) := by
  let B := dirichletExcessPair m Y A
  have hHerm (x y : sobolevGraphClosure n) : conj (B x y) = B y x := by
    change conj (dirichletExcessPair m Y A x y) = dirichletExcessPair m Y A y x
    simp only [dirichletExcessPair, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub, map_mul, Complex.conj_ofReal]
    change star (closedShiftedElectronicPair m Y n (coulombFormShift m n) x y) -
      _ * star (closedMassPair n x y) = _
    exact congrArg₂ (fun (p q : ℂ) => p -
      ((closedDirichletGroundEnergy m Y A - nuclearEnergyShift m Y n : ℝ) : ℂ) * q)
      (closedShiftedElectronicPair_hermitian m Y (coulombFormShift m n) x y)
      (closedMassPair_hermitian x y)
  have hpos (w : sobolevGraphClosure n) (hw : w ∈ closedDirichletFormDomain A) :
      0 ≤ (B w w).re := dirichletExcess_nonneg m Y hw
  have hzero : (B u u).re = 0 := by
    change dirichletExcess m Y A u = 0
    rw [dirichletExcess_eq, hm, he, mul_one, sub_self]
  have h := hermitianForm_pair_eq_zero_of_diag_zero_on_submodule B hHerm
    (closedDirichletFormDomain A) hpos u v hu hv hzero
  change dirichletExcessPair m Y A v u = 0 at h
  simpa only [dirichletExcessPair, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, closedMassPair_eq_physical, sub_eq_zero] using h

/-- For the cluster interiors, the exponentially close Dirichlet value is
attained by a normalized vector of the closed form. -/
theorem uniform_exists_clusterDirichlet_groundMinimizer_on_compact
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a L R₀ C : ℝ, 0 < a ∧ 0 < L ∧ 0 < R₀ ∧ 0 ≤ C ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
        (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
        (Pairwise fun j k => L ≤ dist (c j) (c k)) → ∀ R : ℝ, R₀ ≤ R →
          ∃ u ∈ closedDirichletFormDomain (multiClusterInteriorRegion (n := n) (4 * R) c),
            closedMass u = 1 ∧ closedFragmentEnergyForm m Y n u =
              closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) (4 * R) c) ∧
            fragmentGroundEnergy m Y n ≤ closedFragmentEnergyForm m Y n u ∧
            closedFragmentEnergyForm m Y n u ≤ fragmentGroundEnergy m Y n + C * Real.exp (-2 * a * R) / R ^ 2 := by
  obtain ⟨a, L, R₀, C, ha, hL, hR₀, hC, hApprox⟩ :=
    uniform_closedDirichletGroundEnergy_approximation_on_compact m ν hn hnZ hK hne
  refine ⟨a, L, R₀, C, ha, hL, hR₀, hC, fun Q hQ Y c hY hsep R hR => ?_⟩
  obtain ⟨htrials, hLow, hUpper⟩ := hApprox Q hQ Y c hY hsep R hR
  obtain ⟨u, hu, hm, he⟩ := exists_closedDirichlet_groundMinimizer m Y
    (multiClusterInteriorRegion_isBounded (n := n) (4 * R) c) htrials
  exact ⟨u, hu, hm, he, hLow.trans he.ge, he.le.trans hUpper⟩

end Isomerization
