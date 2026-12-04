import Isomerization.DirichletGroundState

open Filter Set
open scoped Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The ground eigenspace of the weak Dirichlet form equation. -/
def closedDirichletGroundSpace (m : Molecule) (Y : Configuration m) (A : Set (Positions n)) :
    Submodule ℂ (sobolevGraphClosure n) :=
  closedDirichletFormDomain A ⊓
    ⨅ v : closedDirichletFormDomain A, LinearMap.ker ((dirichletExcessPair m Y A v.val).toLinearMap)

theorem mem_closedDirichletGroundSpace (m : Molecule) (Y : Configuration m)
    (A : Set (Positions n)) (u : sobolevGraphClosure n) :
    u ∈ closedDirichletGroundSpace m Y A ↔
      u ∈ closedDirichletFormDomain A ∧
        ∀ v ∈ closedDirichletFormDomain A, dirichletExcessPair m Y A v u = 0 := by
  rw [closedDirichletGroundSpace, Submodule.mem_inf, Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.forall]

theorem closedDirichletGroundSpace_excess_eq_zero (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletGroundSpace m Y A) :
    dirichletExcess m Y A u = 0 := by
  have h := (mem_closedDirichletGroundSpace m Y A u).mp hu
  rw [dirichletExcess, h.2 u h.1, Complex.zero_re]

theorem closedDirichletGroundSpace_mem_of_minimizer (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain A)
    (hm : closedMass u = 1)
    (he : closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y A) :
    u ∈ closedDirichletGroundSpace m Y A := by
  apply (mem_closedDirichletGroundSpace m Y A u).mpr
  refine ⟨hu, fun v hv => ?_⟩
  have h := closedDirichlet_groundMinimizer_weakEigen m Y hu hm he hv
  simp only [dirichletExcessPair, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, closedMassPair_eq_physical, h, sub_self]

/-- The physical values of the full Dirichlet ground eigenspace. -/
def closedDirichletPhysicalGroundSpace (m : Molecule) (Y : Configuration m) (A : Set (Positions n)) :
    Submodule ℂ (FermionHilbertL2 n) :=
  (closedDirichletGroundSpace m Y A).map (formEmbedding n).toLinearMap

theorem closedDirichletPhysicalGroundSpace_nonzero (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A)
    (hne : (dirichletTrialEnergies m Y A).Nonempty) :
    ∃ f ∈ closedDirichletPhysicalGroundSpace m Y A, ‖f‖ = 1 := by
  obtain ⟨u, hu, hm, he⟩ := exists_closedDirichlet_groundMinimizer m Y hA hne
  refine ⟨formEmbedding n u, ⟨u, closedDirichletGroundSpace_mem_of_minimizer m Y hu hm he, rfl⟩, ?_⟩
  rw [closedMass_eq_norm_sq_formEmbedding] at hm
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hm)

/-- The Dirichlet form domain restricted to physical vectors perpendicular
to every Dirichlet ground state. -/
def closedDirichletComplementFormDomain (m : Molecule) (Y : Configuration m)
    (A : Set (Positions n)) : Submodule ℂ (sobolevGraphClosure n) :=
  closedDirichletFormDomain A ⊓
    (closedDirichletPhysicalGroundSpace m Y A)ᗮ.comap (formEmbedding n).toLinearMap

theorem mem_closedDirichletComplementFormDomain (m : Molecule) (Y : Configuration m)
    (A : Set (Positions n)) (u : sobolevGraphClosure n) :
    u ∈ closedDirichletComplementFormDomain m Y A ↔
      u ∈ closedDirichletFormDomain A ∧
        formEmbedding n u ∈ (closedDirichletPhysicalGroundSpace m Y A)ᗮ := Iff.rfl

theorem isClosed_closedDirichletComplementFormDomain (m : Molecule) (Y : Configuration m)
    (A : Set (Positions n)) :
    IsClosed (closedDirichletComplementFormDomain m Y A : Set (sobolevGraphClosure n)) := by
  change IsClosed ((closedDirichletFormDomain A : Set (sobolevGraphClosure n)) ∩
    formEmbedding n ⁻¹' ((closedDirichletPhysicalGroundSpace m Y A)ᗮ : Set (FermionHilbertL2 n)))
  exact (Submodule.isClosed_topologicalClosure _).inter
    ((Submodule.isClosed_orthogonal _).preimage (formEmbedding n).continuous)

private theorem dirichletMinimizingSeq_exists_graphSubsequence (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A) (u : ℕ → sobolevGraphClosure n)
    (hu : ∀ j, u j ∈ closedDirichletFormDomain A) (hm : ∀ j, closedMass (u j) = 1)
    (hE : Tendsto (fun j => closedFragmentEnergyForm m Y n (u j)) atTop
      (𝓝 (closedDirichletGroundEnergy m Y A))) :
    ∃ φ : ℕ → ℕ, ∃ w : sobolevGraphClosure n, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 w) ∧
      closedMass w = 1 ∧ closedFragmentEnergyForm m Y n w = closedDirichletGroundEnergy m Y A := by
  obtain ⟨U, hU⟩ := hE.isCompact_insert_range.bddAbove
  let R := Real.sqrt (max (2 * (U - nuclearEnergyShift m Y n)) 0)
  have hBound (j : ℕ) : ‖u j‖ ≤ R := by
    have hc := ((closedShiftedElectronicPair_bounds m n).choose_spec.2 Y (u j)).1
    change ‖u j‖ ^ 2 / 2 ≤
      (closedShiftedElectronicPair m Y n (coulombFormShift m n) (u j) (u j)).re at hc
    have he := closedFragmentEnergyForm_eq_shifted m Y n (coulombFormShift m n) (u j)
    rw [hm j, mul_one] at he
    have heU := hU (mem_insert_of_mem _ (mem_range_self j))
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (le_max_right _ _)]
    have hb := le_max_left (2 * (U - nuclearEnergyShift m Y n)) 0
    unfold nuclearEnergyShift at hb ⊢
    linarith only [hc, he, heU, hb]
  obtain ⟨φ, _, hφ, hL2⟩ := exists_dirichlet_physical_subsequence A hA u hu hBound
  have hc := dirichlet_minimizingSeq_graph_cauchy m Y (u ∘ φ) (fun j => hu (φ j))
    (fun j => hm (φ j)) (hE.comp hφ.tendsto_atTop) hL2.cauchySeq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨φ, w, hφ, hw, ?_, ?_⟩
  · have hlim := (continuous_closedMass n).continuousAt.tendsto.comp hw
    change Tendsto (fun j => closedMass (u (φ j))) atTop (𝓝 (closedMass w)) at hlim
    exact tendsto_nhds_unique hlim (by simpa only [hm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  · exact tendsto_nhds_unique ((continuous_closedFragmentEnergyForm m Y n).continuousAt.tendsto.comp hw)
      (hE.comp hφ.tendsto_atTop)

set_option maxHeartbeats 1000000 in
/-- Compactness at bounded Dirichlet support gives a positive normalized
form gap above the full weak Dirichlet ground space. -/
theorem closedDirichletComplement_gap_of_mass_one (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A) :
    ∃ g > 0, ∀ v ∈ closedDirichletComplementFormDomain m Y A, closedMass v = 1 →
      closedDirichletGroundEnergy m Y A + g ≤ closedFragmentEnergyForm m Y n v := by
  by_contra! h
  let E := closedDirichletGroundEnergy m Y A
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := one_div_pos.mpr (by positivity)
  choose u hu hm hSmall using fun j => h (ε j) (hε j)
  have hDom (j : ℕ) : u j ∈ closedDirichletFormDomain A := (hu j).1
  have hFloor (j : ℕ) : E ≤ closedFragmentEnergyForm m Y n (u j) := by
    have hpos := dirichletExcess_nonneg m Y (hDom j)
    rwa [dirichletExcess_eq, hm j, mul_one, sub_nonneg] at hpos
  have hUp : Tendsto (fun j => E + ε j) atTop (𝓝 E) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := E)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hE : Tendsto (fun j => closedFragmentEnergyForm m Y n (u j)) atTop (𝓝 E) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp hFloor (fun j => (hSmall j).le)
  obtain ⟨φ, w, _, hw, hmW, heW⟩ := dirichletMinimizingSeq_exists_graphSubsequence m Y hA u hDom hm hE
  have hwComp : w ∈ closedDirichletComplementFormDomain m Y A :=
    (isClosed_closedDirichletComplementFormDomain m Y A).mem_of_tendsto hw
      (Eventually.of_forall fun j => hu (φ j))
  have hwGround := closedDirichletGroundSpace_mem_of_minimizer m Y hwComp.1 hmW heW
  have hPhys : formEmbedding n w ∈ closedDirichletPhysicalGroundSpace m Y A := ⟨w, hwGround, rfl⟩
  have hzero := (inner_self_eq_zero (𝕜 := ℂ)).mp (hwComp.2 (formEmbedding n w) hPhys)
  rw [closedMass_eq_norm_sq_formEmbedding, hzero, norm_zero, zero_pow (by decide)] at hmW
  exact zero_ne_one hmW

set_option maxHeartbeats 1000000 in
/-- The same gap, homogeneous in the physical mass, for arbitrary vectors
in the graph-domain complement. -/
theorem closedDirichletComplement_massGap (m : Molecule) (Y : Configuration m)
    {A : Set (Positions n)} (hA : Bornology.IsBounded A) :
    ∃ g > 0, ∀ v ∈ closedDirichletComplementFormDomain m Y A,
      g * closedMass v ≤ (dirichletExcessPair m Y A v v).re := by
  obtain ⟨g, hg, hgap⟩ := closedDirichletComplement_gap_of_mass_one m Y hA
  refine ⟨g, hg, fun v hv => ?_⟩
  have hm : 0 ≤ closedMass v := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  rcases eq_or_lt_of_le hm with hz | hpos
  · change g * closedMass v ≤ dirichletExcess m Y A v
    rw [← hz, mul_zero]
    exact dirichletExcess_nonneg m Y hv.1
  let r := (Real.sqrt (closedMass v))⁻¹
  have hr : r ^ 2 = (closedMass v)⁻¹ := by dsimp only [r]; rw [inv_pow, Real.sq_sqrt hm]
  have hmass : closedMass ((r : ℂ) • v) = 1 := by
    rw [closedMass_smul_real, hr, inv_mul_cancel₀ hpos.ne']
  have hE := hgap ((r : ℂ) • v) ((closedDirichletComplementFormDomain m Y A).smul_mem _ hv) hmass
  rw [closedFragmentEnergyForm_smul_real, hr, inv_mul_eq_div] at hE
  have hbound := (le_div_iff₀ hpos).mp hE
  change g * closedMass v ≤ dirichletExcess m Y A v
  rw [dirichletExcess_eq]
  linarith only [hbound]

end Isomerization
