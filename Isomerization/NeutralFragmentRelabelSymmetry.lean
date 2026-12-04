import Isomerization.TwoClusterNeutralQuadrupoleDipoleBoundary

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section
namespace Isomerization

/-- Successive relabelings transport each recovered shape by the composed
label equivalence. -/
theorem relabelFragmentShape_trans
    {α β γ : Type*} (m : Molecule) (ν : Fin m.nuclei → γ)
    (ξ : β ≃ γ) (e : α ≃ β) (Z : ∀ b, Configuration (nuclearFragment m ν b)) (a : α) :
    relabelFragmentShape m (ξ.symm ∘ ν) e (relabelFragmentShape m ν ξ Z) a =
      relabelFragmentShape m ν (e.trans ξ) Z a := by
  unfold relabelFragmentShape
  rw [cast_cast]
  rfl

private def electronAllocationRelabelEquiv
    {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (n : ℕ) :
    ElectronAllocation β n ≃ ElectronAllocation α n where
  toFun p := ⟨p.val ∘ e, (e.sum_comp p.val).trans p.property⟩
  invFun p := ⟨p.val ∘ e.symm, (e.symm.sum_comp p.val).trans p.property⟩
  left_inv p := Subtype.ext (funext fun b => congrArg p.val (e.apply_symm_apply b))
  right_inv p := Subtype.ext (funext fun a => congrArg p.val (e.symm_apply_apply a))

private theorem fragmentGroundEnergy_relabel
    {α β : Type*} (m : Molecule) (ν : Fin m.nuclei → β) (e : α ≃ β)
    (Z : ∀ b, Configuration (nuclearFragment m ν b)) (a : α) (n : ℕ) :
    fragmentGroundEnergy (nuclearFragment m (e.symm ∘ ν) a) (relabelFragmentShape m ν e Z a) n =
      fragmentGroundEnergy (nuclearFragment m ν (e a)) (Z (e a)) n := by
  have hCast {M N : Molecule} (h : M = N) (q : Configuration N) :
      fragmentGroundEnergy M (cast (congrArg Configuration h.symm) q) n = fragmentGroundEnergy N q n := by
    subst M
    rfl
  exact hCast (nuclearFragment_relabel m ν e a) (Z (e a))

/-- Strict optimality of the neutral allocation is invariant under each
bijection of labels, with all fragment shapes held fixed. -/
theorem strictNeutralFragmentAllocation_relabel_iff
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (m : Molecule) (ν : Fin m.nuclei → β) (e : α ≃ β)
    (Z : ∀ b, Configuration (nuclearFragment m ν b)) :
    let ν' := e.symm ∘ ν
    let Z' := relabelFragmentShape m ν e Z
    (∀ p : ElectronAllocation α m.electrons, p ≠ neutralFragmentAllocation m ν' →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν' a) (Z' a) (nuclearFragment m ν' a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν' a) (Z' a) (p.val a)) ↔
    (∀ p : ElectronAllocation β m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ b, fragmentGroundEnergy (nuclearFragment m ν b) (Z b) (nuclearFragment m ν b).electrons) <
        ∑ b, fragmentGroundEnergy (nuclearFragment m ν b) (Z b) (p.val b)) := by
  intro ν' Z'
  let R := electronAllocationRelabelEquiv e m.electrons
  let energy (p : ElectronAllocation β m.electrons) :=
    ∑ b, fragmentGroundEnergy (nuclearFragment m ν b) (Z b) (p.val b)
  let energy' (p : ElectronAllocation α m.electrons) :=
    ∑ a, fragmentGroundEnergy (nuclearFragment m ν' a) (Z' a) (p.val a)
  have hNeutral : R (neutralFragmentAllocation m ν) = neutralFragmentAllocation m ν' := by
    apply Subtype.ext
    funext a
    exact congrArg Molecule.electrons (nuclearFragment_relabel m ν e a).symm
  have hEnergy (p : ElectronAllocation β m.electrons) : energy' (R p) = energy p := by
    calc
      _ = ∑ a, fragmentGroundEnergy (nuclearFragment m ν (e a)) (Z (e a)) (p.val (e a)) :=
        Finset.sum_congr rfl fun a _ => fragmentGroundEnergy_relabel m ν e Z a (p.val (e a))
      _ = _ := e.sum_comp (fun b => fragmentGroundEnergy (nuclearFragment m ν b) (Z b) (p.val b))
  change (∀ p, p ≠ neutralFragmentAllocation m ν' →
      energy' (neutralFragmentAllocation m ν') < energy' p) ↔
    (∀ p, p ≠ neutralFragmentAllocation m ν → energy (neutralFragmentAllocation m ν) < energy p)
  rw [← hNeutral]
  constructor
  · intro h p hp
    have hRelabel := h (R p) (fun he => hp (R.injective he))
    rwa [hEnergy, hEnergy] at hRelabel
  · intro h p hp
    obtain ⟨p₀, rfl⟩ := R.surjective p
    rw [hEnergy, hEnergy]
    exact h p₀ (fun he => hp (congrArg R he))

private def isolatedAxialChargeMoment (f : Molecule) (Z : Configuration f)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) (d : ℕ) {n : ℕ} (x : Positions n) : ℂ :=
  complexCoulombChargeMoment e
    (Sum.elim (fun j : Fin f.nuclei => (f.charge j : ℝ)) (fun _ : Fin n => -1))
    (fun i => U (Sum.elim Z.val x i)) d

private theorem bodyFrameComplexAxialChargeMoment_eq_isolated
    (m : Molecule) (ν : Fin m.nuclei → Bool) (a : Bool) (Z : Configuration (nuclearFragment m ν a))
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Fin 3 → ℂ) (d : ℕ) {n : ℕ} (x : Positions n) :
    bodyFrameComplexAxialChargeMoment m ν a Z U e d x =
      isolatedAxialChargeMoment (nuclearFragment m ν a) Z U e d x := by
  have hCharge : (fragmentPointCharge m ν a : FragmentChargeIndex m ν a n → ℝ) =
      Sum.elim (fun i => ((nuclearFragment m ν a).charge i : ℝ)) (fun _ => -1) := by
    funext l
    cases l <;> rfl
  have hPosition : (fun l : FragmentChargeIndex m ν a n => U (bodyFrameChargePosition m ν a Z x l)) =
      fun l => U (Sum.elim Z.val x l) := by
    funext l
    cases l <;> rfl
  rw [bodyFrameComplexAxialChargeMoment, isolatedAxialChargeMoment, hCharge, hPosition]

private def isolatedAxialMoment
    {ι : Type*} [Fintype ι] {n : ℕ} (ρ : GroundCoefficientMixture ι)
    (f : Molecule) (Z : Configuration f) (u : ι → sobolevGraphClosure n) (e : Fin 3 → ℂ) (d : ℕ) : ℂ :=
  ∑ a, (ρ.weight a : ℂ) * ∑ ij : ι × ι, conj (ρ.coefficient a ij.1) *
    (∑ s : Spins n, ∫ x, (conj ((u ij.1).val (s, none) x) * (u ij.2).val (s, none) x) *
      isolatedAxialChargeMoment f Z (LinearIsometryEquiv.refl ℝ Spatial) e d x) * ρ.coefficient a ij.2

open private bodyFrameComplexAxialSpinMatrixEntry from Isomerization.GroundCoulombNullIntegration in
private theorem groundMixture_axialMoment_eq_isolated
    {ι : Type*} [Fintype ι] {n : ℕ} (ρ : GroundCoefficientMixture ι)
    (m : Molecule) (ν : Fin m.nuclei → Bool) (a : Bool) (Z : Configuration (nuclearFragment m ν a))
    (u : ι → sobolevGraphClosure n) (e : Fin 3 → ℂ) (d : ℕ) :
    ρ.axialMoment m ν a Z u e d = isolatedAxialMoment ρ (nuclearFragment m ν a) Z u e d := by
  simp only [GroundCoefficientMixture.axialMoment, bodyFrameComplexAxialMixedMoment,
    bodyFrameComplexAxialGroundMatrix, bodyFrameComplexAxialSpinMatrixEntry,
    bodyFrameComplexAxialChargeMoment_eq_isolated, isolatedAxialMoment]

private def HasMaximalIsolatedGroundAxialOrder (f : Molecule) (Z : Configuration f) (p : ℕ) : Prop :=
  let hb := fragmentBindingCondition_of_le_charge f Z (le_rfl : f.electrons ≤ f.electrons)
  let u := coulombGroundBasisFormOfBinding f Z hb
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace f Z f.electrons))
  (∃ ρ : GroundCoefficientMixture I, ∀ e ∈ complexNullCone, ∀ d < p, isolatedAxialMoment ρ f Z u e d = 0) ∧
    ∀ τ : GroundCoefficientMixture I,
      (∀ e ∈ complexNullCone, ∀ d < p, isolatedAxialMoment τ f Z u e d = 0) →
      ∃ e ∈ complexNullCone, isolatedAxialMoment τ f Z u e p ≠ 0

private theorem hasMaximalNeutralGroundAxialOrder_iff_isolated
    (m : Molecule) (ν : Fin m.nuclei → Bool) (a : Bool)
    (Z : Configuration (nuclearFragment m ν a)) (p : ℕ) :
    HasMaximalNeutralGroundAxialOrder m ν a Z p ↔
      HasMaximalIsolatedGroundAxialOrder (nuclearFragment m ν a) Z p := by
  simp only [HasMaximalNeutralGroundAxialOrder, HasMaximalIsolatedGroundAxialOrder,
    groundMixture_axialMoment_eq_isolated]

/-- The maximal axial order on the actual canonical neutral ground
family depends on the physical fragment, so exchanging labels preserves it. -/
theorem hasMaximalNeutralGroundAxialOrder_relabel
    (m : Molecule) (ν : Fin m.nuclei → Bool) (e : Bool ≃ Bool)
    (Z : ∀ b, Configuration (nuclearFragment m ν b)) (a : Bool) (p : ℕ) :
    HasMaximalNeutralGroundAxialOrder m (e.symm ∘ ν) a (relabelFragmentShape m ν e Z a) p ↔
      HasMaximalNeutralGroundAxialOrder m ν (e a) (Z (e a)) p := by
  rw [hasMaximalNeutralGroundAxialOrder_iff_isolated, hasMaximalNeutralGroundAxialOrder_iff_isolated]
  have hCast {M N : Molecule} (h : M = N) (q : Configuration N) :
      HasMaximalIsolatedGroundAxialOrder M (cast (congrArg Configuration h.symm) q) p ↔
        HasMaximalIsolatedGroundAxialOrder N q p := by
    subst M
    rfl
  exact hCast (nuclearFragment_relabel m ν e a) (Z (e a))

end Isomerization
