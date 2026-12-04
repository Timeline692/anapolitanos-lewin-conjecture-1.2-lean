import Isomerization.VariationalCompactness

open Set Filter
open scoped Topology

noncomputable section

namespace Isomerization

/-- Compactness of normalized smooth minimizing sequences in physical L². -/
def CoreMinimizingSeqPhysicalCompact (m : Molecule) (Y : Configuration m) (n : ℕ) : Prop :=
  ∀ ψ : ℕ → FermionFormCore n, (∀ k, mass (ψ k).val = 1) →
    Tendsto (fun k => fragmentEnergyForm m Y n (ψ k).val) atTop (𝓝 (fragmentGroundEnergy m Y n)) →
    ∃ (φ : ℕ → ℕ) (f : FermionHilbertL2 n), StrictMono φ ∧
      Tendsto (fun k => fermionCoreToL2 n (ψ (φ k))) atTop (𝓝 f)

/-- A normalized minimizer of the closed Coulomb form. -/
def IsClosedFragmentGroundMinimizer (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) : Prop :=
  ‖formEmbedding n u‖ = 1 ∧
    closedFragmentTrialEnergy m Y n (coulombFormShift m n) u = fragmentGroundEnergy m Y n

private theorem exists_core_approx_energy_and_value (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) (hu : ‖formEmbedding n u‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : FermionFormCore n, mass ψ.val = 1 ∧
      dist (formEmbedding n u) (fermionCoreToL2 n ψ) < ε ∧
      dist (closedFragmentTrialEnergy m Y n (coulombFormShift m n) u)
        (fragmentEnergyForm m Y n ψ.val) < ε := by
  let F (v : sobolevGraphClosure n) : FermionHilbertL2 n × ℝ :=
    (formEmbedding n v, closedFragmentTrialEnergy m Y n (coulombFormShift m n) v)
  have hF : Continuous F := (formEmbedding n).continuous.prodMk
    (continuous_closedFragmentTrialEnergy m Y n (coulombFormShift m n))
  have hu' : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu, one_pow]
  have hCl := mem_closure_image hF.continuousAt (mem_closure_normalizedGraphCore hu')
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hCl ε hε
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩ := hz
  change dist (F u) (F (formCoreToClosure n ψ)) < ε at hdist
  rw [Prod.dist_eq] at hdist
  simp only [F, formEmbedding_core, closedFragmentTrialEnergy_core m Y (coulombFormShift m n) ψ hψ] at hdist
  exact ⟨ψ, hψ, (le_max_left _ _).trans_lt hdist, (le_max_right _ _).trans_lt hdist⟩

/-- Normalized-core density transfers physical compactness to closed-form
minimizing sequences. -/
theorem closedMinimizingSeq_exists_physicalSubsequence (m : Molecule) (Y : Configuration m) (n : ℕ)
    (hcompact : CoreMinimizingSeqPhysicalCompact m Y n) (u : ℕ → sobolevGraphClosure n)
    (hu : ∀ k, ‖formEmbedding n (u k)‖ = 1)
    (hEnergy : Tendsto (fun k => closedFragmentTrialEnergy m Y n (coulombFormShift m n) (u k))
      atTop (𝓝 (fragmentGroundEnergy m Y n))) :
    ∃ (φ : ℕ → ℕ) (f : FermionHilbertL2 n), StrictMono φ ∧
      Tendsto (fun k => formEmbedding n (u (φ k))) atTop (𝓝 f) := by
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := one_div_pos.mpr (by positivity)
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ψ hψ hL2 hE using fun k => exists_core_approx_energy_and_value m Y n (u k) (hu k) (hδ k)
  have hEdist : Tendsto (fun k => dist (closedFragmentTrialEnergy m Y n (coulombFormShift m n) (u k))
      (fragmentEnergyForm m Y n (ψ k).val)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun k => (hE k).le) hδ₀
  obtain ⟨φ, f, hφ, hf⟩ := hcompact ψ hψ (hEnergy.congr_dist hEdist)
  have hL2dist : Tendsto (fun k => dist (fermionCoreToL2 n (ψ k)) (formEmbedding n (u k))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun k => by rw [dist_comm]; exact (hL2 k).le) hδ₀
  exact ⟨φ, f, hφ, hf.congr_dist (hL2dist.comp hφ.tendsto_atTop)⟩

/-- With physical compactness, every normalized closed-form minimizing
sequence has a graph-norm convergent subsequence to a ground minimizer. -/
theorem closedMinimizingSeq_exists_groundSubsequence (m : Molecule) (Y : Configuration m) (n : ℕ)
    (hcompact : CoreMinimizingSeqPhysicalCompact m Y n) (u : ℕ → sobolevGraphClosure n)
    (hu : ∀ k, ‖formEmbedding n (u k)‖ = 1)
    (hEnergy : Tendsto (fun k => closedFragmentTrialEnergy m Y n (coulombFormShift m n) (u k))
      atTop (𝓝 (fragmentGroundEnergy m Y n))) :
    ∃ (φ : ℕ → ℕ) (v : sobolevGraphClosure n), StrictMono φ ∧
      Tendsto (fun k => u (φ k)) atTop (𝓝 v) ∧ IsClosedFragmentGroundMinimizer m Y n v := by
  obtain ⟨φ, f, hφ, hf⟩ := closedMinimizingSeq_exists_physicalSubsequence m Y n hcompact u hu hEnergy
  have hm (k : ℕ) : closedMass (u (φ k)) = 1 := by
    rw [closedMass_eq_norm_sq_formEmbedding, hu (φ k), one_pow]
  obtain ⟨v, hv, hn, he⟩ := exists_closedFragment_minimizer_of_cauchySeq m Y n
    (u ∘ φ) hm (hEnergy.comp hφ.tendsto_atTop) hf.cauchySeq
  exact ⟨φ, v, hφ, hv, hn, he⟩

theorem exists_closedFragment_groundMinimizer_of_coreCompact (m : Molecule) (Y : Configuration m) (n : ℕ)
    (hcompact : CoreMinimizingSeqPhysicalCompact m Y n) :
    ∃ u : sobolevGraphClosure n, IsClosedFragmentGroundMinimizer m Y n u := by
  obtain ⟨ψ, hψ, hEnergy⟩ := exists_fragmentCore_minimizingSeq m Y n
  obtain ⟨φ, f, hφ, hf⟩ := hcompact ψ hψ hEnergy
  obtain ⟨u, _, _, hn, he⟩ := exists_closedFragment_minimizer_of_core_subsequence m Y ψ hψ hEnergy
    φ hφ.tendsto_atTop hf
  exact ⟨u, hn, he⟩

/-- Under physical compactness of smooth minimizing sequences, the normalized
closed form has a positive gap on the orthogonal complement of its ground minimizers. -/
theorem exists_closedFragment_groundGap_of_coreCompact (m : Molecule) (Y : Configuration m) (n : ℕ)
    (hcompact : CoreMinimizingSeqPhysicalCompact m Y n) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : sobolevGraphClosure n, ‖formEmbedding n v‖ = 1 →
      (∀ u : sobolevGraphClosure n, IsClosedFragmentGroundMinimizer m Y n u →
        inner ℂ (formEmbedding n u) (formEmbedding n v) = 0) →
      fragmentGroundEnergy m Y n + g ≤ closedFragmentTrialEnergy m Y n (coulombFormShift m n) v := by
  by_contra! hgap
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := one_div_pos.mpr (by positivity)
  choose u hu horth hup using fun k => hgap (δ k) (hδ k)
  have hUpLim : Tendsto (fun k => fragmentGroundEnergy m Y n + δ k) atTop
      (𝓝 (fragmentGroundEnergy m Y n)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := fragmentGroundEnergy m Y n)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have he : Tendsto (fun k => closedFragmentTrialEnergy m Y n (coulombFormShift m n) (u k))
      atTop (𝓝 (fragmentGroundEnergy m Y n)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpLim
      (fun k => closedFragmentTrialEnergy_ge_ground_of_norm_one m Y n (coulombFormShift m n) (u k) (hu k))
      (fun k => (hup k).le)
  obtain ⟨φ, v, _, hv, hGround⟩ := closedMinimizingSeq_exists_groundSubsequence m Y n hcompact u hu he
  have hInn : Continuous (fun x : sobolevGraphClosure n => inner ℂ (formEmbedding n v) (formEmbedding n x)) :=
    continuous_inner.comp (continuous_const.prodMk (formEmbedding n).continuous)
  have hlim : Tendsto (fun k => inner ℂ (formEmbedding n v) (formEmbedding n (u (φ k)))) atTop
      (𝓝 (inner ℂ (formEmbedding n v) (formEmbedding n v))) := hInn.continuousAt.tendsto.comp hv
  have hzero : inner ℂ (formEmbedding n v) (formEmbedding n v) = 0 := tendsto_nhds_unique hlim
    (by simpa only [horth _ v hGround] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))
  have hzero' : formEmbedding n v = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp hzero
  have hvNorm := hGround.1
  simp [hzero'] at hvNorm

/-- The same gap applies to vectors perpendicular to all normalized
ground-energy eigenvectors of the actual Coulomb Hamiltonian. -/
theorem exists_closedFragment_groundEigenGap_of_coreCompact (m : Molecule) (Y : Configuration m) (n : ℕ)
    (hcompact : CoreMinimizingSeqPhysicalCompact m Y n) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : sobolevGraphClosure n, ‖formEmbedding n v‖ = 1 →
      (∀ f : FermionHilbertL2 n, ‖f‖ = 1 →
        (f, (fragmentGroundEnergy m Y n : ℂ) • f) ∈ (coulombHamiltonian m Y n).graph →
        inner ℂ f (formEmbedding n v) = 0) →
      fragmentGroundEnergy m Y n + g ≤ closedFragmentTrialEnergy m Y n (coulombFormShift m n) v := by
  obtain ⟨g, hg, h⟩ := exists_closedFragment_groundGap_of_coreCompact m Y n hcompact
  exact ⟨g, hg, fun v hv horth => h v hv (fun u hu => horth (formEmbedding n u) hu.1
    (coulombHamiltonian_graph_of_groundMinimizer m Y n u hu.1 hu.2))⟩

/-- Pull back the ground eigenspace of the physical Hamiltonian to the closed form domain. -/
def closedFragmentGroundSpace (m : Molecule) (Y : Configuration m) (n : ℕ) :
    Submodule ℂ (sobolevGraphClosure n) :=
  (coulombHamiltonian m Y n).graph.comap ((formEmbedding n).toLinearMap.prod
    ((fragmentGroundEnergy m Y n : ℂ) • (formEmbedding n).toLinearMap))

theorem mem_closedFragmentGroundSpace (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) :
    u ∈ closedFragmentGroundSpace m Y n ↔
      (formEmbedding n u, (fragmentGroundEnergy m Y n : ℂ) • formEmbedding n u) ∈
        (coulombHamiltonian m Y n).graph := Iff.rfl

private theorem mem_closedFragmentGroundSpace_of_minimizer {m : Molecule} {Y : Configuration m} {n : ℕ}
    {u : sobolevGraphClosure n} (hu : IsClosedFragmentGroundMinimizer m Y n u) :
    u ∈ closedFragmentGroundSpace m Y n :=
  (mem_closedFragmentGroundSpace m Y n u).mpr (coulombHamiltonian_graph_of_groundMinimizer m Y n u hu.1 hu.2)

private theorem isClosedFragmentGroundMinimizer_of_mem_groundSpace {m : Molecule} {Y : Configuration m} {n : ℕ}
    {u : sobolevGraphClosure n} (hu : u ∈ closedFragmentGroundSpace m Y n) (hNorm : ‖formEmbedding n u‖ = 1) :
    IsClosedFragmentGroundMinimizer m Y n u := by
  refine ⟨hNorm, ?_⟩
  have h := (coulombHamiltonian_graph_iff_form m Y n u
    ((fragmentGroundEnergy m Y n : ℂ) • formEmbedding n u)).mp
      ((mem_closedFragmentGroundSpace m Y n u).mp hu) u
  rw [inner_smul_right] at h
  have hRe : (inner ℂ (formEmbedding n u) (formEmbedding n u)).re = 1 := by
    change RCLike.re (inner ℂ (formEmbedding n u) (formEmbedding n u)) = 1
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), hNorm, one_pow]
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hRe, mul_one] at hre
  change closedFragmentTrialEnergy m Y n (coulombFormShift m n) u = _
  unfold closedFragmentTrialEnergy
  unfold nuclearEnergyShift at hre
  linarith only [hre]

private theorem formEmbedding_norm_real_smul (n : ℕ) (u : sobolevGraphClosure n) (a : ℝ) :
    ‖formEmbedding n ((a : ℂ) • u)‖ = |a| * ‖formEmbedding n u‖ := by
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]

set_option maxHeartbeats 1500000 in
/-- Under physical compactness of minimizing sequences, the ground eigenspace
in the form domain is finite-dimensional. -/
theorem finiteDimensional_closedFragmentGroundSpace_of_coreCompact (m : Molecule)
    (Y : Configuration m) (n : ℕ) (hcompact : CoreMinimizingSeqPhysicalCompact m Y n) :
    FiniteDimensional ℂ (closedFragmentGroundSpace m Y n) := by
  classical
  let S := closedFragmentGroundSpace m Y n
  change FiniteDimensional ℂ S
  apply FiniteDimensional.of_isCompact_closedBall₀ ℂ (zero_lt_one : (0 : ℝ) < 1)
  apply IsSeqCompact.isCompact
  intro u hu
  let r (k : ℕ) := ‖formEmbedding n (u k).val‖
  have hr (k : ℕ) : r k ∈ Icc 0 ‖formEmbedding n‖ := by
    refine ⟨norm_nonneg _, ?_⟩
    have hNorm : ‖(u k).val‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hu k
    exact ((formEmbedding n).le_opNorm (u k).val).trans
      (mul_le_of_le_one_right (norm_nonneg _) hNorm)
  obtain ⟨b, _, φ, hφ, hb⟩ := isCompact_Icc.isSeqCompact hr
  obtain ⟨v₀, hv₀⟩ := exists_closedFragment_groundMinimizer_of_coreCompact m Y n hcompact
  let v₁ : S := ⟨v₀, mem_closedFragmentGroundSpace_of_minimizer hv₀⟩
  let z (k : ℕ) : S := if r (φ k) = 0 then v₁ else (((r (φ k))⁻¹ : ℝ) : ℂ) • u (φ k)
  have hz (k : ℕ) : IsClosedFragmentGroundMinimizer m Y n (z k).val := by
    apply isClosedFragmentGroundMinimizer_of_mem_groundSpace (z k).property
    dsimp only [z]
    split_ifs with hk
    · exact hv₀.1
    · change ‖formEmbedding n ((((r (φ k))⁻¹ : ℝ) : ℂ) • (u (φ k)).val)‖ = 1
      have hr0 : 0 ≤ r (φ k) := norm_nonneg _
      rw [formEmbedding_norm_real_smul, abs_of_nonneg (inv_nonneg.mpr hr0)]
      exact inv_mul_cancel₀ hk
  have hrel (k : ℕ) : (r (φ k) : ℂ) • z k = u (φ k) := by
    by_cases hk : r (φ k) = 0
    · have hz0 : (u (φ k)).val = 0 := formEmbedding_injective n
        ((norm_eq_zero.mp hk).trans (map_zero _).symm)
      have hu0 : u (φ k) = 0 := Subtype.ext hz0
      simp [hk, hu0]
    · dsimp only [z]
      rw [if_neg hk, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hk, Complex.ofReal_one, one_smul]
  have hzE : Tendsto (fun k => closedFragmentTrialEnergy m Y n (coulombFormShift m n) (z k).val) atTop
      (𝓝 (fragmentGroundEnergy m Y n)) := by
    simpa only [(hz _).2] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => fragmentGroundEnergy m Y n) atTop (𝓝 (fragmentGroundEnergy m Y n)))
  obtain ⟨σ, v, hσ, hv, hvG⟩ := closedMinimizingSeq_exists_groundSubsequence m Y n hcompact
    (fun k => (z k).val) (fun k => (hz k).1) hzE
  let v' : S := ⟨v, mem_closedFragmentGroundSpace_of_minimizer hvG⟩
  have hsub : Tendsto (fun k => z (σ k)) atTop (𝓝 v') := tendsto_subtype_rng.mpr hv
  have hsc : Tendsto (fun k => (r (φ (σ k)) : ℂ)) atTop (𝓝 (b : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hb.comp hσ.tendsto_atTop)
  have ht : Tendsto (fun k => u (φ (σ k))) atTop (𝓝 ((b : ℂ) • v')) :=
    (hsc.smul hsub).congr (fun k => hrel (σ k))
  exact ⟨(b : ℂ) • v', Metric.isClosed_closedBall.mem_of_tendsto ht (.of_forall (fun k => hu (φ (σ k)))),
    φ ∘ σ, hφ.comp hσ, ht⟩

end Isomerization
