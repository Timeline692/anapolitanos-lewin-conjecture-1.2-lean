import Isomerization.DirichletSupport

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ} {A B : Set (Positions n)}

private theorem spinorL2_inner_eq_zero_of_disjoint {f g : SpinorL2 n}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    (hf : (f : Positions n → ℂ) =ᵐ[volume.restrict Aᶜ] (fun _ => 0))
    (hg : (g : Positions n → ℂ) =ᵐ[volume.restrict Bᶜ] (fun _ => 0)) :
    inner ℂ f g = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have hzero : (fun x => inner ℂ (f x) (g x)) =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [(ae_restrict_iff' hA.compl).mp hf,
      (ae_restrict_iff' hB.compl).mp hg] with x hfx hgx
    by_cases hx : x ∈ A
    · have hxb : x ∉ B := fun hb => Set.disjoint_left.mp hAB hx hb
      rw [hgx hxb, inner_zero_right]
    · rw [hfx hx, inner_zero_left]
  exact (integral_congr_ae hzero).trans (by simp)

/-- The physical pairing vanishes between Dirichlet states on disjoint measurable sets. -/
theorem closedMassPair_eq_zero_of_disjoint (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) {u v : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain A) (hv : v ∈ closedDirichletFormDomain B) :
    closedMassPair n u v = 0 := by
  rw [closedMassPair_apply]
  exact Finset.sum_eq_zero fun s _ => spinorL2_inner_eq_zero_of_disjoint hA hB hAB
    (closedDirichletFormDomain_massEntry_ae_zero hA hu s)
    (closedDirichletFormDomain_massEntry_ae_zero hB hv s)

/-- All graph coordinates, including the derivative coordinates, are orthogonal
when the closures of the two regions are disjoint. -/
theorem dirichletGraph_inner_eq_zero_of_disjoint_closures (hAB : Disjoint (closure A) (closure B))
    {u v : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain A)
    (hv : v ∈ closedDirichletFormDomain B) : inner ℂ u v = 0 := by
  have hjet {S : Set (Positions n)} {w : sobolevGraphClosure n}
      (hw : w ∈ closedDirichletFormDomain S) (j : JetIndex n) :
      (w.val j : Positions n → ℂ) =ᵐ[volume.restrict (closure S)ᶜ] (fun _ => 0) := by
    rcases j with ⟨s, _ | ⟨i, j⟩⟩
    · exact closedDirichletFormDomain_massEntry_ae_zero_of_subset
        isClosed_closure.measurableSet subset_closure hw s
    · exact closedDirichletFormDomain_derivativeEntry_ae_zero hw s i j
  change inner ℂ u.val v.val = 0
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun j _ => spinorL2_inner_eq_zero_of_disjoint
    isClosed_closure.measurableSet isClosed_closure.measurableSet hAB (hjet hu j) (hjet hv j)

private theorem electronicPotentialPair_eq_zero_of_core_disjoint (m : Molecule)
    (Y : Configuration m) (hAB : Disjoint A B) {ψ φ : FermionFormCore n}
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ A) (hφ : ∀ s x, φ.val s x ≠ 0 → x ∈ B) :
    electronicPotentialPair m Y ψ.val φ.val = 0 := by
  unfold electronicPotentialPair
  apply Finset.sum_eq_zero
  intro s _
  have hz (x : Positions n) : electronicPotentialPairDensity m Y ψ.val φ.val s x = 0 := by
    by_cases h : ψ.val s x = 0
    · simp [electronicPotentialPairDensity, h]
    · have h' : φ.val s x = 0 := by
        by_contra hn
        exact Set.disjoint_left.mp hAB (hψ s x h) (hφ s x hn)
      simp [electronicPotentialPairDensity, h']
  simp only [hz, integral_zero]

/-- The closed Coulomb potential pairing is zero across disjoint Dirichlet regions. -/
theorem closedElectronicPotentialPair_eq_zero_of_disjoint (m : Molecule) (Y : Configuration m)
    (hAB : Disjoint A B) {u v : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain A)
    (hv : v ∈ closedDirichletFormDomain B) : closedElectronicPotentialPair m Y n u v = 0 := by
  let P := closedElectronicPotentialPair m Y n
  change P u v = 0
  have hU : u ∈ closure (formCoreToClosure n '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ A}) :=
    (closedDirichletFormDomain_carrier A).le hu
  have hV : v ∈ closure (formCoreToClosure n '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ B}) :=
    (closedDirichletFormDomain_carrier B).le hv
  refine closure_minimal (s := formCoreToClosure n '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ A})
    (t := {x | P x v = 0}) ?_ (isClosed_eq (P.continuous.clm_apply continuous_const) continuous_const) hU
  rintro _ ⟨ψ, hψ, rfl⟩
  refine closure_minimal (s := formCoreToClosure n '' {φ | ∀ s x, φ.val s x ≠ 0 → x ∈ B})
    (t := {y | P (formCoreToClosure n ψ) y = 0}) ?_
    (isClosed_eq (P (formCoreToClosure n ψ)).continuous continuous_const) hV
  rintro _ ⟨φ, hφ, rfl⟩
  change closedElectronicPotentialPair m Y n (formCoreToClosure n ψ) (formCoreToClosure n φ) = 0
  rw [closedElectronicPotentialPair_core]
  exact electronicPotentialPair_eq_zero_of_core_disjoint m Y hAB hψ hφ

/-- The mass pairing also vanishes for separated regions without a measurability premise. -/
theorem closedMassPair_eq_zero_of_disjoint_closures (hAB : Disjoint (closure A) (closure B))
    {u v : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain A)
    (hv : v ∈ closedDirichletFormDomain B) : closedMassPair n u v = 0 := by
  rw [closedMassPair_apply]
  apply Finset.sum_eq_zero
  intro s _
  exact spinorL2_inner_eq_zero_of_disjoint isClosed_closure.measurableSet
    isClosed_closure.measurableSet hAB
    (closedDirichletFormDomain_massEntry_ae_zero_of_subset isClosed_closure.measurableSet
      subset_closure hu s)
    (closedDirichletFormDomain_massEntry_ae_zero_of_subset isClosed_closure.measurableSet
      subset_closure hv s)

/-- The full Coulomb form has no mixed term between separated Dirichlet regions. -/
theorem closedShiftedElectronicPair_eq_zero_of_disjoint_closures (m : Molecule) (Y : Configuration m)
    (C : ℝ) (hAB : Disjoint (closure A) (closure B)) {u v : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain A) (hv : v ∈ closedDirichletFormDomain B) :
    closedShiftedElectronicPair m Y n C u v = 0 := by
  have hMass := closedMassPair_eq_zero_of_disjoint_closures hAB hu hv
  have hPotential := closedElectronicPotentialPair_eq_zero_of_disjoint m Y
    (hAB.mono subset_closure subset_closure) hu hv
  have hGraph := dirichletGraph_inner_eq_zero_of_disjoint_closures hAB hu hv
  simp only [closedShiftedElectronicPair, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, innerSL_apply, hGraph, hMass, hPotential, smul_zero, add_zero]

end Isomerization
