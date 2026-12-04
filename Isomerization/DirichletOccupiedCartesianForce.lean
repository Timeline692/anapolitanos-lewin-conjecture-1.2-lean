import Isomerization.FragmentTranslationUniformAxisForceFamily
import Isomerization.PhysicalLabelledOccupationCutoffSector
import Isomerization.DirichletSectorVariational

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section
namespace Isomerization

private structure DirichletOverlapData (m : Molecule) (ι : Type*) [Fintype ι] (L G : ℝ) where
  centres : ι → Spatial
  radius : ℝ
  room : 2 * L < radius
  occupation : ElectronAllocation ι m.electrons
  labels : Fin m.electrons → ι
  realizes : clusterAssignmentAllocation labels = occupation
  shifts : Finset (Positions m.electrons)
  nonempty : shifts.Nonempty
  card_le : shifts.card ≤ 4
  signs : Positions m.electrons → ℝ
  signs_bound : ∀ x, |signs x| ≤ 1
  state : sobolevGraphClosure m.electrons
  state_bound : ‖state‖ ≤ G
  state_mem : state ∈ closedDirichletFormDomain (clusterOccupationSector radius centres occupation)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Signed physical overlaps in a fixed occupation box yield a
mass-orthogonal Cartesian trial belonging to the same Dirichlet domain
as the reference state, with uniform graph and energy-defect bounds. -/
theorem exists_uniform_dirichlet_occupied_cartesian_force_of_radial_overlaps (m : Molecule)
    {L G : ℝ} (hL : 0 < L) (hG : 0 ≤ G) :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ (Y : Configuration m) {r R : ℝ}, 16 * L < r → 2 * L < R →
      ∀ (c : ι → Spatial) (a : ι) (e : Spatial), ‖e‖ = 1 →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ (q : ElectronAllocation ι m.electrons) (η : Fin m.electrons → ι), clusterAssignmentAllocation η = q →
      ∀ (u : sobolevGraphClosure m.electrons),
        u ∈ closedDirichletFormDomain (clusterOccupationSector R c q) →
        ‖u‖ ≤ G → closedMass u = 1 →
        closedFragmentEnergyForm m Y m.electrons u = closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) →
      ∀ (T : Finset (Positions m.electrons)) (hT : T.Nonempty), T.card ≤ 4 →
      ∀ σ : Positions m.electrons → ℝ, (∀ x, |σ x| ≤ 1) → (∑ s ∈ T, σ s = 0) →
      ∀ β > 0,
      let b := spinMassAmplitude (fun s x => u.val (s, none) x)
      let d := finiteTranslateOverlap T hT (fun x => labelledPhysicalOverlapCutoff L (c ∘ η) x * b x)
      β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) T σ d →
      ∃ k : Fin 3, ∃ w ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
        ‖w‖ ≤ B ∧ (closedMassPair m.electrons u w).re = 0 ∧
        closedFragmentTranslationEnergyExpectation m Y r c 0 w -
          closedMass w * closedFragmentTranslationEnergyExpectation m Y r c 0 u ≤ D ∧
        β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
          (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) u w) 0| := by
  let I := DirichletOverlapData m ι L G
  let Ω (j : I) := clusterOccupationClosedSector (2 * L) j.centres j.occupation
  let V (j : I) := closedDirichletFormDomain (clusterOccupationSector j.radius j.centres j.occupation)
  let ce (j : I) := j.centres ∘ j.labels
  have hSupp (j : I) (p : Equiv.Perm (Fin m.electrons)) (x : Positions m.electrons)
      (hx : labelledPhysicalOverlapCutoff L (ce j) (x ∘ p) ≠ 0) : x ∈ Ω j :=
    (labelledPhysicalOverlapCutoff_permuted_mem_closed_rigid_occ_support
      hL j.centres j.labels j.realizes p x hx).2
  have hDomain (j : I) : closedDirichletFormDomain (Ω j) ≤ V j :=
    closedDirichletFormDomain_mono (clusterOccupationClosedSector_subset_open_of_lt j.room j.centres j.occupation)
  obtain ⟨B, D, hB, hD, hWitness⟩ :=
    exists_uniform_cartesian_centered_polarized_force_of_labelled_radial_overlaps_in_submodule
      (ι := ι) m hL hG Ω (fun j => j.shifts) (fun j => j.nonempty) 4 (fun j => j.card_le)
      (fun j => j.signs) (fun j => j.signs_bound) ce hSupp (fun j => j.state) (fun j => j.state_bound)
      V hDomain (fun j => j.state_mem)
  refine ⟨B, D, hB, hD, ?_⟩
  intro Y r R hr hRoom c a e he hSep q η hη u hu hUG hm hMin T hT hCard σ hSigns hCancel β hβ b d hRadial
  have hr₀ : 0 < r := (by positivity : 0 < 16 * L).trans hr
  let j : I := ⟨c, R, hRoom, q, η, hη, T, hT, hCard, σ, hSigns, u, hUG, hu⟩
  have hRigid (x : Positions m.electrons) (hx : x ∈ Ω j) (i : Fin m.electrons) :
      ∃ k, dist (x i) (c k) < r / 8 := by
    obtain ⟨η', _, hNear⟩ := (mem_clusterOccupationClosedSector (2 * L) c q x).mp hx
    exact ⟨η' i, (hNear i).trans_lt (by linarith only [hr])⟩
  obtain ⟨k, w, hw, hWB, hOrth, hDefect, hSlope⟩ := hWitness j Y r hr₀ c a e he
    (clusterOccupationClosedSector_isClosed (2 * L) c q) hm hSep hRigid hCancel β hβ hRadial
  have hContact : closedFragmentTranslationEnergyExpectation m Y r c 0 u =
      closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) := by
    rw [closedFragmentTranslationEnergyExpectation_zero, hMin]
  have hGround : groundEnergy m Y ≤ closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) := by
    rw [← fragmentGroundEnergy_neutral]
    exact (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Y hu (by rw [hm]; norm_num)).1
  have hwMass : 0 ≤ closedMass w := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  rw [← hContact] at hGround
  refine ⟨k, w, hw, hWB, hOrth, ?_, hSlope⟩
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hGround hwMass) _).trans hDefect

end Isomerization
