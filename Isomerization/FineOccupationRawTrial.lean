import Isomerization.OccupationRepresentativeL2

open Filter MeasureTheory
open scoped BigOperators ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6500000 in
/-- A smooth normalized raw cell state, antisymmetric within each occupied
fragment, gives a normalized true occupation trial with exactly the raw
energy and exactly the raw normalized physical representative. -/
theorem exists_fineOccupation_normalized_rawTrial
    {ι : Type*} [Fintype ι] {n : ℕ}
    (m : Molecule) (Y : Configuration m)
    {R : ℝ} (hR : 0 < R) (c : ι → Spatial)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (v : Spinor n) (hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s)) (hMass : mass v = 1)
    (hSupp : ∀ s x, v s x ≠ 0 → x ∈ clusterAssignmentCell R c σ)
    (hAnti : ∀ p : Equiv.Perm (Fin n), σ ∘ p = σ → ∀ s x,
      v (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * v s x) :
    ∃ u ∈ closedDirichletFormDomain (clusterOccupationSector R c q), closedMass u = 1 ∧
      closedFragmentEnergyForm m Y n u = unnormalizedFragmentEnergyForm m Y n v ∧
      (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
        occupationAssignmentPhysicalComponent R c σ (formEmbedding n u) = smoothSpinorAmbientL2 v hv := by
  obtain ⟨ψ, hψ, hψSupp, hRep⟩ := exists_normalized_occupationAssignmentComponent_eq
    hR hsep q σ hσ v hv hMass hSupp hAnti
  let u := formCoreToClosure n ψ
  let N : ℝ := occupationAssignmentCellCount q
  let α := (Real.sqrt N)⁻¹
  have hN : 0 < N := Nat.cast_pos.mpr (occupationAssignmentCellCount_pos q σ hσ)
  have hRoot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hα : N * α ^ 2 = 1 := by
    dsimp only [α]
    rw [inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']
  have hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q) :=
    Submodule.le_topologicalClosure _ ⟨ψ, hψSupp, rfl⟩
  refine ⟨u, hu, (closedMass_core ψ).trans hψ.2.2, ?_, ?_⟩
  · have hEnergy := occupationAssignmentComponent_energy_eq m Y hR hsep q ψ hψSupp σ hσ
    change occupationAssignmentComponent R c σ ψ.val = fun s x => (α : ℂ) * v s x at hRep
    rw [hRep] at hEnergy
    have hScale := fragmentEnergyForm_real_mul_electronic m Y hv α
    have hRaw : unnormalizedFragmentEnergyForm m Y n (fun s x => (α : ℂ) * v s x) =
        α ^ 2 * unnormalizedFragmentEnergyForm m Y n v := by
      simp only [unnormalizedFragmentEnergyForm, mass_real_mul]
      simp only [fragmentEnergyForm] at hScale
      linarith only [hScale, show nuclearRepulsion m Y * (α ^ 2 * mass v) =
        α ^ 2 * (nuclearRepulsion m Y * mass v) by ring]
    rw [closedFragmentEnergyForm_core, hEnergy, hRaw, ← mul_assoc, hα, one_mul]
  · rw [occupationAssignmentPhysicalComponent_core hR hsep q ψ hψSupp σ]
    let w := occupationAssignmentComponent R c σ ψ.val
    let hw := occupationAssignmentComponent_smooth_compact R c σ ψ
    let P := smoothSpinorAmbientL2 w hw
    change (Real.sqrt N : ℂ) • P = smoothSpinorAmbientL2 v hv
    apply PiLp.ext
    intro s
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (Real.sqrt N : ℂ) (P s), smoothSpinorAmbientL2_ae w hw s,
      smoothSpinorAmbientL2_ae v hv s]
      with x hx hP hvx
    change (((Real.sqrt N : ℂ) • P s : SpinorL2 n) : Positions n → ℂ) x = smoothSpinorAmbientL2 v hv s x
    rw [hx, hvx]
    change (Real.sqrt N : ℂ) * P s x = v s x
    rw [hP, show w s x = (α : ℂ) * v s x from congrFun (congrFun hRep s) x,
      ← mul_assoc, ← Complex.ofReal_mul]
    simp only [α, mul_inv_cancel₀ hRoot.ne', Complex.ofReal_one, one_mul]

end Isomerization
