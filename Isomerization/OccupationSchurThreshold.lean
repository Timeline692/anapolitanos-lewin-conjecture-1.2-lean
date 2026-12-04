import Isomerization.OccupationProductComplement
import Isomerization.DirichletGroundState
import Isomerization.PhysicalLowSchur

open Set
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The actual occupation form at its closed Dirichlet bottom is
nonnegative on the sector and has a normalized zero vector. -/
theorem occupationAtGround_formHasNormalizedZero (m : Molecule) (Y : Configuration m)
    (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hne : (dirichletTrialEnergies m Y (clusterOccupationSector R c q)).Nonempty) :
    let A := clusterOccupationSector R c q
    let E := closedDirichletGroundEnergy m Y A
    let F := occupationInteractingAtEnergyPair m Y n E
    (∀ u ∈ closedDirichletFormDomain A, 0 ≤ (F u u).re) ∧
      ∃ u ∈ closedDirichletFormDomain A, ‖formEmbedding n u‖ = 1 ∧ (F u u).re = 0 := by
  let A := clusterOccupationSector R c q
  let E := closedDirichletGroundEnergy m Y A
  refine ⟨fun u hu => ?_, ?_⟩
  · change 0 ≤ (occupationInteractingAtEnergyPair m Y n E u u).re
    rw [occupationInteractingAtEnergyPair_diag_re, ← dirichletExcess_eq]
    exact dirichletExcess_nonneg m Y hu
  · have hA : Bornology.IsBounded A := by
      apply (multiClusterInteriorRegion_isBounded (n := n) R c).subset
      intro x hx
      rw [← iUnion_clusterOccupationSector R c]
      exact mem_iUnion.2 ⟨q, hx⟩
    obtain ⟨u, hu, hm, he⟩ := exists_closedDirichlet_groundMinimizer m Y hA hne
    refine ⟨u, hu, ?_, ?_⟩
    · rw [closedMass_eq_norm_sq_formEmbedding] at hm
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hm)
    · change (occupationInteractingAtEnergyPair m Y n E u u).re = 0
      rw [occupationInteractingAtEnergyPair_diag_re, hm, mul_one, he, sub_self]

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

set_option maxHeartbeats 1500000 in
/-- At the true interacting bottom of a nonempty closed occupation sector,
the exact Schur form on the lifted finite physical low space is Hermitian,
nonnegative, and has a nonzero kernel. The graph coordinates are an
isometric parametrization of the closed sector form domain. -/
theorem occupationSchur_at_ground_has_kernel (m : Molecule) (Y : Configuration m)
    (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hne : (dirichletTrialEnergies m Y (clusterOccupationSector R c q)).Nonempty)
    (j : D →ₗᵢ[ℂ] sobolevGraphClosure n)
    (hj : range j = (closedDirichletFormDomain (clusterOccupationSector R c q) : Set (sobolevGraphClosure n)))
    (J : D →L[ℂ] FermionHilbertL2 n) (hJ : ∀ u, J u = formEmbedding n (j u))
    (K : Submodule ℂ (FermionHilbertL2 n)) [FiniteDimensional ℂ K]
    (L : K →L[ℂ] D) (hL : ∀ p : K, J (L p) = p.val)
    (F : D →L⋆[ℂ] D →L[ℂ] ℂ)
    (hForm : ∀ u v, F u v = occupationInteractingAtEnergyPair m Y n
      (closedDirichletGroundEnergy m Y (clusterOccupationSector R c q)) (j u) (j v))
    {γ : ℝ} (hγ : 0 < γ)
    (hGap : ∀ u : physicalLowComplementFormDomain J K, γ * closedMass (j u.val) ≤ (F u.val u.val).re) :
    let E := closedDirichletGroundEnergy m Y (clusterOccupationSector R c q)
    let a := occupationEnergyCoercivityConstant m Y n E γ
    let ha := occupationEnergyCoercivityConstant_pos m Y n E hγ
    ∃ hG : ∀ u : physicalLowComplementFormDomain J K,
        a * ‖u‖ ^ 2 ≤ (physicalSchurComplementPair J K F u u).re,
      let S := physicalSchurPair J K L F ha hG
      (∀ r p, conj (S r p) = S p r) ∧ (∀ p, 0 ≤ (S p p).re) ∧
        ∃ p : K, p ≠ 0 ∧ ∀ r : K, S r p = 0 := by
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  let E := closedDirichletGroundEnergy m Y (clusterOccupationSector R c q)
  let a := occupationEnergyCoercivityConstant m Y n E γ
  let ha := occupationEnergyCoercivityConstant_pos m Y n E hγ
  have hG (u : physicalLowComplementFormDomain J K) :
      a * ‖u‖ ^ 2 ≤ (physicalSchurComplementPair J K F u u).re := by
    have hmass := hGap u
    rw [hForm] at hmass
    have h := occupationInteractingAtEnergyPair_graph_coercive_of_massGap m Y E hγ (j u.val) hmass
    rw [j.norm_map, ← hForm] at h
    exact h
  have hF (u v : D) : conj (F u v) = F v u := by
    rw [hForm, hForm]
    exact closedShiftedElectronicPair_hermitian m Y (nuclearRepulsion m Y - 1 - E) (j u) (j v)
  obtain ⟨hpos, u, hu, hn, hz⟩ := occupationAtGround_formHasNormalizedZero m Y R c q hne
  have hNonneg (v : D) : 0 ≤ (F v v).re := by
    rw [hForm]
    apply hpos (j v)
    change j v ∈ (closedDirichletFormDomain (clusterOccupationSector R c q) : Set (sobolevGraphClosure n))
    rw [← hj]
    exact mem_range_self v
  have hu' : u ∈ range j := by rw [hj]; exact hu
  obtain ⟨w, hw⟩ := hu'
  have hNorm : ‖J w‖ = 1 := by
    rw [hJ, hw]
    exact hn
  have hZero : (F w w).re = 0 := by
    rw [hForm, hw]
    exact hz
  exact ⟨hG, physicalSchurPair_hermitian J K L F ha hG hF,
    (physicalSchurPair_ground_threshold_iff J K L F ha hG hL hF).mp ⟨hNonneg, w, hNorm, hZero⟩⟩

end Isomerization
