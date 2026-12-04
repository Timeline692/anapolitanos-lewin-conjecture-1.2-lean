import Isomerization.ClusterDirichletDomain
import Isomerization.GlobalL2Compactness

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Isomerization

section ScalarSupport

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}

/-- The image of zero extension consists of the L² functions vanishing almost
everywhere on the complement. -/
theorem mem_range_extendLpTwoByZero_iff (hA : MeasurableSet A) (f : Lp ℂ 2 μ) :
    f ∈ Set.range (extendLpTwoByZero (μ := μ) hA) ↔
      (f : X → ℂ) =ᵐ[μ.restrict Aᶜ] (fun _ => 0) := by
  constructor
  · rintro ⟨g, rfl⟩
    have hcoe : (extendLpTwoByZero (μ := μ) hA g : X → ℂ) =ᵐ[μ] A.indicator g :=
      MemLp.coeFn_toLp _
    refine hcoe.restrict.trans (ae_restrict_of_forall_mem hA.compl fun x hx => ?_)
    exact indicator_of_notMem hx _
  · intro hz
    let g := ((Lp.memLp f).restrict A).toLp f
    have hind : A.indicator g =ᵐ[μ] A.indicator f :=
      (ae_eq_restrict_iff_indicator_ae_eq hA).mp (MemLp.coeFn_toLp _)
    have hcoe : (extendLpTwoByZero (μ := μ) hA g : X → ℂ) =ᵐ[μ] A.indicator g :=
      MemLp.coeFn_toLp _
    have hfix : A.indicator f =ᵐ[μ] (f : X → ℂ) := by
      have hx := (ae_restrict_iff' hA.compl).mp hz
      filter_upwards [hx] with x hzero
      by_cases ha : x ∈ A
      · exact indicator_of_mem ha _
      · rw [indicator_of_notMem ha, hzero ha]
    exact ⟨g, Lp.ext (hcoe.trans (hind.trans hfix))⟩

theorem isClosed_LpTwo_ae_zero_on_compl (hA : MeasurableSet A) :
    IsClosed {f : Lp ℂ 2 μ | (f : X → ℂ) =ᵐ[μ.restrict Aᶜ] (fun _ => 0)} := by
  have heq : Set.range (extendLpTwoByZero (μ := μ) hA) =
      {f : Lp ℂ 2 μ | (f : X → ℂ) =ᵐ[μ.restrict Aᶜ] (fun _ => 0)} :=
    Set.ext (mem_range_extendLpTwoByZero_iff hA)
  rw [← heq]
  exact (isometry_extendLpTwoByZero hA).isUniformInducing.isComplete_range.isClosed

end ScalarSupport

variable {n : ℕ} {A B : Set (Positions n)} {u : sobolevGraphClosure n}

private theorem dirichlet_jetEntry_ae_zero_of_core (hB : MeasurableSet B)
    (hu : u ∈ closedDirichletFormDomain A) (j : JetIndex n)
    (hcore : ∀ ψ : FermionFormCore n, (∀ s x, ψ.val s x ≠ 0 → x ∈ A) →
      (formCoreGraph n ψ j : Positions n → ℂ) =ᵐ[volume.restrict Bᶜ] (fun _ => 0)) :
    (u.val j : Positions n → ℂ) =ᵐ[volume.restrict Bᶜ] (fun _ => 0) := by
  let F (v : sobolevGraphClosure n) := v.val j
  have hF : Continuous F :=
    (PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) j).comp continuous_subtype_val
  let Z := F ⁻¹' {f : SpinorL2 n | (f : Positions n → ℂ) =ᵐ[volume.restrict Bᶜ] (fun _ => 0)}
  have hZ : IsClosed Z := (isClosed_LpTwo_ae_zero_on_compl hB).preimage hF
  have hsubset : formCoreToClosure n '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ A} ⊆ Z := by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hcore ψ hψ
  have hu' : u ∈ closure (formCoreToClosure n '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ A}) := by
    rw [← closedDirichletFormDomain_carrier]
    exact hu
  exact closure_minimal hsubset hZ hu'

theorem closedDirichletFormDomain_massEntry_ae_zero_of_subset (hB : MeasurableSet B)
    (hAB : A ⊆ B) (hu : u ∈ closedDirichletFormDomain A) (s : Spins n) :
    (u.val (s, none) : Positions n → ℂ) =ᵐ[volume.restrict Bᶜ] (fun _ => 0) := by
  apply dirichlet_jetEntry_ae_zero_of_core hB hu (s, none)
  intro ψ hψ
  refine (formCoreGraph_massEntry ψ s).restrict.trans (ae_restrict_of_forall_mem hB.compl ?_)
  exact fun x hx => not_ne_iff.mp (fun hne => hx (hAB (hψ s x hne)))

theorem closedDirichletFormDomain_massEntry_ae_zero (hA : MeasurableSet A)
    (hu : u ∈ closedDirichletFormDomain A) (s : Spins n) :
    (u.val (s, none) : Positions n → ℂ) =ᵐ[volume.restrict Aᶜ] (fun _ => 0) :=
  closedDirichletFormDomain_massEntry_ae_zero_of_subset hA (Subset.refl A) hu s

theorem closedDirichletFormDomain_formEmbedding_ae_zero (hA : MeasurableSet A)
    (hu : u ∈ closedDirichletFormDomain A) (s : Spins n) :
    ((formEmbedding n u).val s : Positions n → ℂ) =ᵐ[volume.restrict Aᶜ] (fun _ => 0) :=
  closedDirichletFormDomain_massEntry_ae_zero hA hu s

theorem closedDirichletFormDomain_derivativeEntry_ae_zero_of_closure_subset (hB : MeasurableSet B)
    (hAB : closure A ⊆ B) (hu : u ∈ closedDirichletFormDomain A)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    (u.val (s, some (i, j)) : Positions n → ℂ) =ᵐ[volume.restrict Bᶜ] (fun _ => 0) := by
  apply dirichlet_jetEntry_ae_zero_of_core hB hu (s, some (i, j))
  intro ψ hψ
  refine (formCoreGraph_derivativeEntry ψ s i j).restrict.trans
    (ae_restrict_of_forall_mem hB.compl fun x hx => ?_)
  have hsupport : tsupport (ψ.val s) ⊆ B := (closure_mono (hψ s)).trans hAB
  have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hsupport h))
  change fderiv ℝ (ψ.val s) x (coordinateDirection i j) = 0
  rw [hzero, ContinuousLinearMap.zero_apply]

theorem closedDirichletFormDomain_derivativeEntry_ae_zero (hu : u ∈ closedDirichletFormDomain A)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    (u.val (s, some (i, j)) : Positions n → ℂ) =ᵐ[volume.restrict (closure A)ᶜ] (fun _ => 0) :=
  closedDirichletFormDomain_derivativeEntry_ae_zero_of_closure_subset isClosed_closure.measurableSet
    (Subset.refl _) hu s i j

/-- Every L² jet entry of a Dirichlet state on a closed set vanishes almost
everywhere off that set. -/
theorem closedDirichletFormDomain_jetEntry_ae_zero (hA : IsClosed A)
    (hu : u ∈ closedDirichletFormDomain A) (j : JetIndex n) :
    (u.val j : Positions n → ℂ) =ᵐ[volume.restrict Aᶜ] (fun _ => 0) := by
  rcases j with ⟨s, _ | ⟨i, j⟩⟩
  · exact closedDirichletFormDomain_massEntry_ae_zero hA.measurableSet hu s
  · simpa only [hA.closure_eq] using closedDirichletFormDomain_derivativeEntry_ae_zero hu s i j

end Isomerization
