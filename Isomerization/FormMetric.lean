import Isomerization.PotentialControl
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

namespace Isomerization

noncomputable section

/-- The linear core used in the fermionic Coulomb form. -/
def FermionFormCore (n : ℕ) : Submodule ℂ (Spinor n) where
  carrier := {ψ | antisymmetric ψ ∧ ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)}
  zero_mem' := by
    constructor
    · intro p s x
      simp
    · intro s
      exact ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' := by
    rintro ψ φ ⟨hψ, hψs⟩ ⟨hφ, hφs⟩
    constructor
    · intro p s x
      change ψ (s ∘ p) (x ∘ p) + φ (s ∘ p) (x ∘ p) =
        ((p.sign : ℤ) : ℂ) * (ψ s x + φ s x)
      rw [hψ, hφ, mul_add]
    · intro s
      exact ⟨(hψs s).1.add (hφs s).1, (hψs s).2.add (hφs s).2⟩
  smul_mem' := by
    rintro c ψ ⟨hψ, hψs⟩
    constructor
    · intro p s x
      change c * ψ (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * (c * ψ s x)
      rw [hψ, mul_left_comm c]
    · intro s
      refine ⟨(hψs s).1.const_smul c, (hψs s).2.mono ?_⟩
      intro x hx hzero
      apply hx
      change c * ψ s x = 0
      rw [hzero, mul_zero]

abbrev SpinorL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (Positions n))

abbrev JetIndex (n : ℕ) := Spins n × Option (Fin n × Fin 3)

abbrev SobolevJet (n : ℕ) := PiLp 2 (fun _ : JetIndex n => SpinorL2 n)

private def jetEntry {n : ℕ} (ψ : Spinor n) : JetIndex n → Positions n → ℂ
  | (s, none) => ψ s
  | (s, some (i, j)) => fun x => fderiv ℝ (ψ s) x (coordinateDirection i j)

private theorem jetEntry_smooth {n : ℕ} (ψ : FermionFormCore n) (a : JetIndex n) :
    Continuous (jetEntry ψ.val a) ∧ HasCompactSupport (jetEntry ψ.val a) := by
  have hs (s : Spins n) : ContDiff ℝ ∞ (ψ.val s) ∧ HasCompactSupport (ψ.val s) :=
    ψ.property.2 s
  rcases a with ⟨s, _ | ⟨i, j⟩⟩
  · exact ⟨(hs s).1.continuous, (hs s).2⟩
  · exact ⟨((hs s).1.continuous_fderiv (by simp)).clm_apply continuous_const,
      (hs s).2.fderiv_apply ℝ (coordinateDirection i j)⟩

private theorem jetEntry_memLp {n : ℕ} (ψ : FermionFormCore n) (a : JetIndex n) :
    MemLp (jetEntry ψ.val a) 2 volume :=
  (jetEntry_smooth ψ a).1.memLp_of_hasCompactSupport (jetEntry_smooth ψ a).2

private theorem jetEntry_add {n : ℕ} (ψ φ : FermionFormCore n) (a : JetIndex n) :
    jetEntry (ψ + φ).val a = jetEntry ψ.val a + jetEntry φ.val a := by
  rcases a with ⟨s, _ | ⟨i, j⟩⟩
  · rfl
  · funext x
    change fderiv ℝ (ψ.val s + φ.val s) x (coordinateDirection i j) = _
    rw [fderiv_add ((ψ.property.2 s).1.differentiable (by simp) x)
      ((φ.property.2 s).1.differentiable (by simp) x)]
    rfl

private theorem jetEntry_smul {n : ℕ} (c : ℂ) (ψ : FermionFormCore n) (a : JetIndex n) :
    jetEntry (c • ψ).val a = c • jetEntry ψ.val a := by
  rcases a with ⟨s, _ | ⟨i, j⟩⟩
  · rfl
  · funext x
    change fderiv ℝ (c • ψ.val s) x (coordinateDirection i j) = _
    rw [fderiv_const_smul ((ψ.property.2 s).1.differentiable (by simp) x) c]
    rfl

/-- Send each core spinor to its values and all its first partial derivatives in L². -/
def formCoreGraph (n : ℕ) : FermionFormCore n →ₗ[ℂ] SobolevJet n where
  toFun ψ := WithLp.toLp 2 (fun a => (jetEntry_memLp ψ a).toLp _)
  map_add' ψ φ := by
    apply PiLp.ext
    intro a
    change (jetEntry_memLp (ψ + φ) a).toLp _ =
      (jetEntry_memLp ψ a).toLp _ + (jetEntry_memLp φ a).toLp _
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall (congrFun (jetEntry_add ψ φ a)))
  map_smul' c ψ := by
    apply PiLp.ext
    intro a
    change (jetEntry_memLp (c • ψ) a).toLp _ = c • (jetEntry_memLp ψ a).toLp _
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall (congrFun (jetEntry_smul c ψ a)))

theorem formCoreGraph_massEntry {n : ℕ} (ψ : FermionFormCore n) (s : Spins n) :
    (formCoreGraph n ψ (s, none) : Positions n → ℂ) =ᵐ[volume] ψ.val s :=
  MemLp.coeFn_toLp (jetEntry_memLp ψ (s, none))

theorem formCoreGraph_derivativeEntry {n : ℕ} (ψ : FermionFormCore n) (s : Spins n)
    (i : Fin n) (j : Fin 3) :
    (formCoreGraph n ψ (s, some (i, j)) : Positions n → ℂ) =ᵐ[volume]
      fun x => fderiv ℝ (ψ.val s) x (coordinateDirection i j) :=
  MemLp.coeFn_toLp (jetEntry_memLp ψ (s, some (i, j)))

theorem formCoreGraph_injective (n : ℕ) : Function.Injective (formCoreGraph n) := by
  intro ψ φ h
  apply Subtype.ext
  funext s
  apply ((ψ.property.2 s).1.continuous.ae_eq_iff_eq volume
    (φ.property.2 s).1.continuous).mp
  have he : formCoreGraph n ψ (s, none) = formCoreGraph n φ (s, none) :=
    congrArg (fun f : SobolevJet n => f (s, none)) h
  refine (formCoreGraph_massEntry ψ s).symm.trans ?_
  rw [he]
  exact formCoreGraph_massEntry φ s

/-- The completion of the derivative graph inside the finite product of L² spaces. -/
def sobolevGraphClosure (n : ℕ) : Submodule ℂ (SobolevJet n) :=
  (LinearMap.range (formCoreGraph n)).topologicalClosure

instance (n : ℕ) : CompleteSpace (sobolevGraphClosure n) := by
  unfold sobolevGraphClosure
  infer_instance

/-- The canonical injection of the smooth core into its completed derivative graph. -/
def formCoreToClosure (n : ℕ) : FermionFormCore n →ₗ[ℂ] sobolevGraphClosure n :=
  (formCoreGraph n).codRestrict (sobolevGraphClosure n)
    (fun ψ => (LinearMap.range (formCoreGraph n)).le_topologicalClosure ⟨ψ, rfl⟩)

@[simp] theorem formCoreToClosure_val {n : ℕ} (ψ : FermionFormCore n) :
    (formCoreToClosure n ψ).val = formCoreGraph n ψ :=
  rfl

theorem formCoreToClosure_denseRange (n : ℕ) : DenseRange (formCoreToClosure n) := by
  intro x
  rw [closure_subtype, ← Set.range_comp]
  exact x.property

private theorem norm_toLp_two_sq {n : ℕ} {f : Positions n → ℂ} (h : MemLp f 2 volume) :
    ‖h.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp, h.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  norm_num only [ENNReal.toReal_ofNat, one_div, ENNReal.toReal_ofReal,
    Real.rpow_nonneg hnn]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num [Real.rpow_two]

theorem formCoreGraph_norm_sq {n : ℕ} (ψ : FermionFormCore n) :
    ‖formCoreGraph n ψ‖ ^ 2 = mass ψ.val + kineticEnergy ψ.val := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ a, ‖(jetEntry_memLp ψ a).toLp _‖ ^ 2) = _
  simp_rw [norm_toLp_two_sq]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option, Fintype.sum_prod_type, jetEntry]
  rw [Finset.sum_add_distrib, mass, kineticEnergy]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro i _
  symm
  unfold electronKineticEnergy
  apply integral_finset_sum
  intro j _
  exact continuous_compact_mass_integrable
    (jetEntry_smooth ψ (s, some (i, j))).1 (jetEntry_smooth ψ (s, some (i, j))).2

/-- The electronic Coulomb form with an additional mass shift. -/
def shiftedElectronicForm (m : Molecule) (Y : Configuration m) (n : ℕ)
    (C : ℝ) (ψ : FermionFormCore n) : ℝ :=
  kineticEnergy ψ.val +
    (electronRepulsionEnergy ψ.val - fragmentElectronNuclearAttraction m Y n ψ.val) +
    (C + 1) * mass ψ.val

theorem shiftedElectronicForm_energyForm (m : Molecule) (Y : Configuration m) (C : ℝ)
    (ψ : FermionFormCore m.electrons) (hψ : mass ψ.val = 1) :
    shiftedElectronicForm m Y m.electrons C ψ =
      energyForm m Y ψ.val - nuclearRepulsion m Y + (C + 1) := by
  have ht : testState ψ.val := ⟨ψ.property.1, ψ.property.2, hψ⟩
  rw [← fragmentEnergyForm_neutral m Y ht]
  unfold shiftedElectronicForm fragmentEnergyForm
  rw [hψ]
  ring

/-- A single mass shift gives equivalent squared norms uniformly in the nuclear coordinates. -/
theorem shiftedElectronicForm_bounds (m : Molecule) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (ψ : FermionFormCore n),
      ‖formCoreGraph n ψ‖ ^ 2 / 2 ≤ shiftedElectronicForm m Y n C ψ ∧
      shiftedElectronicForm m Y n C ψ ≤ (2 * C + 2) * ‖formCoreGraph n ψ‖ ^ 2 := by
  obtain ⟨C, hC, hform⟩ :=
    electronic_potential_form_infinitesimal m n (show 0 < (1 / 2 : ℝ) by norm_num)
  refine ⟨C, hC, fun Y ψ => ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hform Y ψ.val ψ.property.2)
  have hmass : 0 ≤ mass ψ.val :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hk := kineticEnergy_nonneg ψ.val
  rw [formCoreGraph_norm_sq]
  unfold shiftedElectronicForm
  constructor
  · linarith
  · nlinarith [mul_nonneg hC hk]

theorem shiftedElectronicForm_cauchySeq_iff (m : Molecule) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (u : ℕ → FermionFormCore n),
      CauchySeq (fun i => formCoreGraph n (u i)) ↔
        ∀ ε > 0, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, shiftedElectronicForm m Y n C (u i - u j) < ε := by
  obtain ⟨C, hC, hbounds⟩ := shiftedElectronicForm_bounds m n
  refine ⟨C, hC, fun Y u => ?_⟩
  have hK : 0 < 2 * C + 2 := by linarith
  have hd (i j : ℕ) :
      dist (formCoreGraph n (u i)) (formCoreGraph n (u j)) =
        ‖formCoreGraph n (u i - u j)‖ := by rw [dist_eq_norm_sub, map_sub]
  rw [Metric.cauchySeq_iff]
  constructor
  · intro hu ε hε
    obtain ⟨N, hN⟩ := hu (Real.sqrt (ε / (2 * C + 2)))
      (Real.sqrt_pos.2 (div_pos hε hK))
    refine ⟨N, fun i hi j hj => ?_⟩
    have hsq := (sq_lt_sq₀ (norm_nonneg (formCoreGraph n (u i - u j)))
      (Real.sqrt_nonneg _)).2 ((hd i j) ▸ hN i hi j hj)
    rw [Real.sq_sqrt (div_nonneg hε.le hK.le)] at hsq
    exact (hbounds Y (u i - u j)).2.trans_lt ((lt_div_iff₀' hK).mp hsq)
  · intro hu ε hε
    obtain ⟨N, hN⟩ := hu (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [hd]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    linarith [(hbounds Y (u i - u j)).1, hN i hi j hj]

end

end Isomerization
