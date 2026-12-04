import Isomerization.FineOccupationRawTrial

open Filter MeasureTheory
open scoped ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

set_option maxHeartbeats 6400000 in
/-- Restricting an actual normalized sector trial to one assignment, then
normalizing that component, preserves its mass and exact physical energy. -/
theorem exists_fineOccupation_normalized_rawRepresentative
    {ι : Type*} [Fintype ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m) {R : ℝ} (hR : 0 < R) (c : ι → Spatial)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (ψ : FermionFormCore n) (hMass : mass ψ.val = 1)
    (hSupp : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) :
    ∃ (v : Spinor n) (hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s)),
      mass v = 1 ∧ (∀ s x, v s x ≠ 0 → x ∈ clusterAssignmentCell R c σ) ∧
      (∀ p : Equiv.Perm (Fin n), σ ∘ p = σ → ∀ s x,
        v (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * v s x) ∧
      unnormalizedFragmentEnergyForm m Y n v = closedFragmentEnergyForm m Y n (formCoreToClosure n ψ) ∧
      smoothSpinorAmbientL2 v hv = (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
        occupationAssignmentPhysicalComponent R c σ (formEmbedding n (formCoreToClosure n ψ)) := by
  let w := occupationAssignmentComponent R c σ ψ.val
  let hw := occupationAssignmentComponent_smooth_compact R c σ ψ
  let N := (occupationAssignmentCellCount q : ℝ)
  let A := Real.sqrt N
  let v : Spinor n := fun s x => (A : ℂ) * w s x
  have hv (s : Spins n) : ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s) :=
    ⟨contDiff_const.mul (hw s).1, (hw s).2.mul_left⟩
  have hA : A ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  refine ⟨v, hv, ?_, ?_, ?_, ?_, ?_⟩
  · change mass (fun s x => (A : ℂ) * w s x) = 1
    rw [mass_real_mul, hA]
    exact (occupationAssignmentComponent_mass_eq hR hsep q ψ hSupp σ hσ).symm.trans hMass
  · intro s x hx
    by_contra! hxCell
    have hZero : w s x = 0 := by
      have h := congrFun (congrFun (occupationAssignmentComponent_eq_restriction hR hsep q ψ.val hSupp σ) s) x
      simpa only [w, restrictSpinorToSector, Set.indicator_of_notMem hxCell] using h
    exact hx (by dsimp only [v]; rw [hZero, mul_zero])
  · intro p hp s x
    have heq := signedPermutedSpinor_occupationAssignmentComponent R c σ ψ p
    rw [hp] at heq
    have h := congrFun (congrFun heq s) x
    change ((p.sign : ℤ) : ℂ) * w (s ∘ p) (x ∘ p) = w s x at h
    have he : ((p.sign : ℤ) : ℂ) * ((p.sign : ℤ) : ℂ) = 1 := by
      have hSign : (p.sign : ℤ) * p.sign = 1 := by rcases Int.units_eq_one_or (p.sign) with h | h <;> simp [h]
      exact_mod_cast hSign
    calc
      v (s ∘ p) (x ∘ p) = (A : ℂ) * (((p.sign : ℤ) : ℂ) * ( ((p.sign : ℤ) : ℂ) * w (s ∘ p) (x ∘ p))) := by
        rw [← mul_assoc (((p.sign : ℤ) : ℂ)), he, one_mul]
      _ = ((p.sign : ℤ) : ℂ) * v s x := by rw [h]; dsimp only [v]; ring
  · have hE := occupationAssignmentComponent_energy_eq m Y hR hsep q ψ hSupp σ hσ
    have hElectronic := fragmentEnergyForm_real_mul_electronic m Y hw A
    have hScale : unnormalizedFragmentEnergyForm m Y n v = A ^ 2 * unnormalizedFragmentEnergyForm m Y n w := by
      simp only [v, unnormalizedFragmentEnergyForm, mass_real_mul]
      simp only [fragmentEnergyForm] at hElectronic
      linarith only [hElectronic, show nuclearRepulsion m Y * (A ^ 2 * mass w) =
        A ^ 2 * (nuclearRepulsion m Y * mass w) by ring]
    rw [closedFragmentEnergyForm_core, hScale, hA]
    exact hE.symm
  · rw [occupationAssignmentPhysicalComponent_core hR hsep q ψ hSupp σ]
    let W := smoothSpinorAmbientL2 w hw
    change smoothSpinorAmbientL2 v hv = (A : ℂ) • W
    apply PiLp.ext
    intro s
    apply Lp.ext
    filter_upwards [smoothSpinorAmbientL2_ae v hv s, Lp.coeFn_smul (A : ℂ) (W s), smoothSpinorAmbientL2_ae w hw s]
      with x hx hy hz
    change smoothSpinorAmbientL2 v hv s x = (((A : ℂ) • W s : SpinorL2 n) : Positions n → ℂ) x
    rw [hx, hy]
    change v s x = (A : ℂ) * W s x
    rw [hz]

end Isomerization
