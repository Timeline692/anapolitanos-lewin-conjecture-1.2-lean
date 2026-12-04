import Isomerization.FineOccupationRawTrial
import Isomerization.MultiClusterRigidSectorTransport

open Filter MeasureTheory Set
open scoped ContDiff

set_option warningAsError true
noncomputable section
namespace Isomerization

open private measurePreserving_translateElectronPositions from Isomerization.DecoupledDipoleTranslation in
private theorem translateAmbientSpinor_smoothSpinorAmbientL2 {n : ℕ} (d : Positions n) (v : Spinor n)
    (hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s))
    (hShift : ∀ s, ContDiff ℝ ∞ (fun x => v s (x - d)) ∧ HasCompactSupport (fun x => v s (x - d))) :
    translateAmbientSpinor d (smoothSpinorAmbientL2 v hv) = smoothSpinorAmbientL2 (fun s x => v s (x - d)) hShift := by
  apply fermionAmbientL2_eq_of_same_spinor_ae (ψ := fun s x => v s (x - d))
  · intro s
    exact (translateAmbientSpinor_ae _ _ s).trans
      ((measurePreserving_translateElectronPositions d).quasiMeasurePreserving.ae (smoothSpinorAmbientL2_ae v hv s))
  · exact smoothSpinorAmbientL2_ae _ _

private theorem fineOccupation_normalizedRepresentative_injOn {ι : Type*} [Fintype ι] {n : ℕ}
    {R : ℝ} (hR : 0 < R) (c : ι → Spatial)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) :
    Set.InjOn (fun w : sobolevGraphClosure n => (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
      occupationAssignmentPhysicalComponent R c σ (formEmbedding n w))
      (closedDirichletFormDomain (clusterOccupationSector R c q)) := by
  intro u hu v hv heq
  let J := occupationRepresentativeProductMap R c q σ (∅ : Finset (Fin n))
  have he : J u = J v := by
    simpa only [J, occupationRepresentativeProductMap, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul] using
      congrArg (spinorL2ClusterSplit (∅ : Finset (Fin n))) heq
  have hSub := (closedDirichletFormDomain (clusterOccupationSector R c q)).sub_mem hu hv
  have hmass := occupationRepresentativeProductMap_norm_sq hR hsep q σ hσ ∅ hSub
  change ‖J (u - v)‖ ^ 2 = closedMass (u - v) at hmass
  rw [map_sub, he, sub_self, norm_zero, zero_pow (by decide), closedMass_eq_norm_sq_formEmbedding] at hmass
  have hzero : formEmbedding n (u - v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hmass.symm)
  exact sub_eq_zero.mp (formEmbedding_injective n (hzero.trans (map_zero _).symm))

open private mass_shift_coordinates from Isomerization.MultiClusterRigidSectorTransport in
set_option maxHeartbeats 7500000 in
/-- The exact energy after closed rigid occupation transport equals the raw
smooth energy obtained by translating each electron by its assigned nuclear
fragment displacement. -/
theorem rigidOccupationClosedTransport_energy_eq_shiftedRaw {ι : Type*} [Fintype ι] {n : ℕ}
    (m : Molecule) (W : Configuration m) {R : ℝ} (hR : 0 < R) (c c' : ι → Spatial)
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hsep' : Pairwise fun a b => 4 * R ≤ dist (c' a) (c' b))
    (q : ElectronAllocation ι n) (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q)
    (v : Spinor n) (hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s)) (hMass : mass v = 1)
    (hSupp : ∀ s x, v s x ≠ 0 → x ∈ clusterAssignmentCell R c σ)
    (hAnti : ∀ p : Equiv.Perm (Fin n), σ ∘ p = σ → ∀ s x,
      v (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * v s x)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q))
    (hRep : (Real.sqrt (occupationAssignmentCellCount q : ℝ) : ℂ) •
      occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val) = smoothSpinorAmbientL2 v hv) :
    closedFragmentEnergyForm m W n (rigidOccupationClosedTransport hR hsep hsep' q σ hσ u).val =
      unnormalizedFragmentEnergyForm m W n (fun s x => v s (x - assignmentCentreDisplacement σ c c')) := by
  let d := assignmentCentreDisplacement σ c c'
  let w : Spinor n := fun s x => v s (x - d)
  have hw (s : Spins n) : ContDiff ℝ ∞ (w s) ∧ HasCompactSupport (w s) := by
    rw [show w s = fun x => v s (x + -d) by simp only [w, sub_eq_add_neg]]
    exact ⟨(hv s).1.comp (contDiff_id.add contDiff_const), (hv s).2.comp_homeomorph (Homeomorph.addRight (-d))⟩
  have hwS (s : Spins n) (x : Positions n) (hx : w s x ≠ 0) : x ∈ clusterAssignmentCell R c' σ :=
    (mem_clusterAssignmentCell_sub_displacement R c c' σ x).mp (hSupp s (x - d) hx)
  have hwA (p : Equiv.Perm (Fin n)) (hp : σ ∘ p = σ) (s : Spins n) (x : Positions n) :
      w (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * w s x := by
    have h := hAnti p hp s (x - d)
    have he : (x ∘ p) - d = (x - d) ∘ p := by
      funext i
      change x (p i) - (c' (σ i) - c (σ i)) = x (p i) - (c' (σ (p i)) - c (σ (p i)))
      rw [show σ (p i) = σ i from congrFun hp i]
    simpa only [w, he] using h
  obtain ⟨z, hz, _, hE, hZ⟩ := exists_fineOccupation_normalized_rawTrial m W hR c' hsep' q σ hσ w hw
    ((mass_shift_coordinates d v).trans hMass) hwS hwA
  let T := rigidOccupationClosedTransport hR hsep hsep' q σ hσ
  have hTrans := rigidOccupationClosedTransport_representative hR hsep hsep' q σ hσ u
  change occupationAssignmentPhysicalComponent R c' σ (formEmbedding n (T u).val) =
    translateAmbientSpinor d (occupationAssignmentPhysicalComponent R c σ (formEmbedding n u.val)) at hTrans
  have hLift : (T u).val = z := fineOccupation_normalizedRepresentative_injOn hR c' hsep' q σ hσ
    (T u).property hz (by
      dsimp only
      rw [hTrans, ← map_smul, hRep, translateAmbientSpinor_smoothSpinorAmbientL2 d v hv hw, hZ])
  rw [show (rigidOccupationClosedTransport hR hsep hsep' q σ hσ u).val = z from hLift, hE]

end Isomerization
