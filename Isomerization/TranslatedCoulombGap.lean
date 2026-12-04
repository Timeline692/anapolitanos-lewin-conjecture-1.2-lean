import Isomerization.ClosedFragmentTranslation
import Isomerization.CoulombGroundProjection

open Set
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem ground_mul_closedMass_le_form (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) :
    fragmentGroundEnergy m Y n * closedMass u ≤ closedFragmentEnergyForm m Y n u := by
  apply closedFragmentEnergyForm_ge_on_coreClosure m Y (Set.univ : Set (FermionFormCore n))
    (fragmentGroundEnergy m Y n) (fun ψ _ => rawFragmentEnergy_ge_ground_mul_mass m Y ψ)
  rw [Set.image_univ]
  exact formCoreToClosure_denseRange n u

/-- Equality in the homogeneous ground energy bound characterizes the weak ground space. -/
theorem mem_closedFragmentGroundSpace_iff_form_eq (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) : u ∈ closedFragmentGroundSpace m Y n ↔
      closedFragmentEnergyForm m Y n u = fragmentGroundEnergy m Y n * closedMass u := by
  constructor
  · intro hu
    have h := congrArg Complex.re (closedFragmentGroundExcessPair_apply_ground m Y n u u hu)
    rw [closedFragmentGroundExcessPair_diag_re, Complex.zero_re] at h
    exact sub_eq_zero.mp h
  · intro hEq
    have hpos (v : sobolevGraphClosure n) : 0 ≤ (closedFragmentGroundExcessPair m Y n v v).re := by
      rw [closedFragmentGroundExcessPair_diag_re, sub_nonneg]
      exact ground_mul_closedMass_le_form m Y v
    have hzero : (closedFragmentGroundExcessPair m Y n u u).re = 0 := by
      rw [closedFragmentGroundExcessPair_diag_re, hEq, sub_self]
    apply (mem_closedFragmentGroundSpace m Y n u).mpr
    apply (coulombHamiltonian_graph_iff_form m Y n u _).mpr
    intro v
    have h := hermitianForm_pair_eq_zero_of_diag_zero (closedFragmentGroundExcessPair m Y n)
      (closedFragmentGroundExcessPair_hermitian m Y n) hpos u v hzero
    simp only [closedFragmentGroundExcessPair, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, closedMassPair_eq_physical] at h
    rw [sub_eq_zero] at h
    rw [h, inner_smul_right, Complex.ofReal_sub]
    ring

theorem mem_closedFragmentGroundSpace_translate_iff (m : Molecule) (Y : Configuration m)
    (d : Spatial) (u : sobolevGraphClosure n) :
    translateClosedForm n d u ∈ closedFragmentGroundSpace m (translate m d Y) n ↔
      u ∈ closedFragmentGroundSpace m Y n := by
  rw [mem_closedFragmentGroundSpace_iff_form_eq, mem_closedFragmentGroundSpace_iff_form_eq,
    closedFragmentEnergyForm_translate, closedMass_translateClosedForm, fragmentGroundEnergy_translate]

private theorem translateFermionL2_mem_groundEigenspace (m : Molecule) (Y : Configuration m)
    (d : Spatial) {f : FermionHilbertL2 n} (hf : f ∈ coulombHamiltonianGroundEigenspace m Y n) :
    translateFermionL2 n d f ∈ coulombHamiltonianGroundEigenspace m (translate m d Y) n := by
  change (f, (fragmentGroundEnergy m Y n : ℂ) • f) ∈ (coulombHamiltonian m Y n).graph at hf
  let u := coulombWeakSolution m Y n
    ((fragmentGroundEnergy m Y n : ℂ) • f - (nuclearEnergyShift m Y n : ℂ) • f)
  have hU : formEmbedding n u = f := (mem_coulombHamiltonian_graph.mp hf).symm
  have hUground : u ∈ closedFragmentGroundSpace m Y n :=
    (mem_closedFragmentGroundSpace m Y n u).mpr (by rw [hU]; exact hf)
  have ht := (mem_closedFragmentGroundSpace_translate_iff m Y d u).mpr hUground
  have h := (mem_closedFragmentGroundSpace m (translate m d Y) n _).mp ht
  rwa [formEmbedding_translateClosedForm, hU] at h

theorem mem_coulombHamiltonianGroundEigenspace_translate_iff (m : Molecule) (Y : Configuration m)
    (d : Spatial) (f : FermionHilbertL2 n) :
    translateFermionL2 n d f ∈ coulombHamiltonianGroundEigenspace m (translate m d Y) n ↔
      f ∈ coulombHamiltonianGroundEigenspace m Y n := by
  refine ⟨fun h => ?_, translateFermionL2_mem_groundEigenspace m Y d⟩
  have h' := translateFermionL2_mem_groundEigenspace m (translate m d Y) (-d) h
  rwa [translateFermionL2_neg_translate, translate_neg_translate] at h'

theorem translateFermionL2_mem_groundEigenspace_orthogonal (m : Molecule) (Y : Configuration m)
    (d : Spatial) {f : FermionHilbertL2 n} (hf : f ∈ (coulombHamiltonianGroundEigenspace m Y n)ᗮ) :
    translateFermionL2 n d f ∈ (coulombHamiltonianGroundEigenspace m (translate m d Y) n)ᗮ := by
  intro w hw
  let v := translateFermionL2 n (-d) w
  have hv : translateFermionL2 n d v = w := by
    simpa only [v, neg_neg] using translateFermionL2_neg_translate n (-d) w
  have hvg : v ∈ coulombHamiltonianGroundEigenspace m Y n :=
    (mem_coulombHamiltonianGroundEigenspace_translate_iff m Y d v).mp (hv.symm ▸ hw)
  rw [← hv, (translateFermionL2 n d).inner_map_map]
  exact hf v hvg

/-- The physical ground projection is covariant under simultaneous translation. -/
theorem coulombGroundProjection_translate (m : Molecule) (Y : Configuration m) (hnZ : n ≤ m.electrons)
    (d : Spatial) (f : FermionHilbertL2 n) :
    coulombGroundProjection m (translate m d Y) hnZ (translateFermionL2 n d f) =
      translateFermionL2 n d (coulombGroundProjection m Y hnZ f) := by
  let K := coulombHamiltonianGroundEigenspace m (translate m d Y) n
  letI : CompleteSpace K := by
    letI := finiteDimensional_coulombHamiltonianGroundEigenspace_of_le_charge m (translate m d Y) hnZ
    exact FiniteDimensional.complete ℂ K
  change K.starProjection (translateFermionL2 n d f) = translateFermionL2 n d (coulombGroundProjection m Y hnZ f)
  apply K.eq_starProjection_of_mem_orthogonal
  · exact translateFermionL2_mem_groundEigenspace m Y d (coulombGroundProjection_mem m Y hnZ f)
  · rw [← map_sub]
    exact translateFermionL2_mem_groundEigenspace_orthogonal m Y d (sub_coulombGroundProjection_mem_orthogonal m Y hnZ f)

set_option maxHeartbeats 600000 in
/-- A single gap constant works for every translation of the fixed nuclear shape. -/
theorem exists_coulombGroundProjectionGap_translation_uniform (m : Molecule) (Y : Configuration m)
    (hnZ : n ≤ m.electrons) :
    ∃ g > 0, ∀ (d : Spatial) (u : sobolevGraphClosure n),
      g * (‖formEmbedding n u‖ ^ 2 -
        ‖coulombGroundProjection m (translate m d Y) hnZ (formEmbedding n u)‖ ^ 2) ≤
        closedFragmentEnergyForm m (translate m d Y) n u -
          fragmentGroundEnergy m (translate m d Y) n * closedMass u := by
  obtain ⟨g, hg, hgap⟩ := coulombHamiltonian_groundProjectionGap_of_le_charge m Y hnZ
  refine ⟨g, hg, fun d u => ?_⟩
  let v := translateClosedForm n (-d) u
  have hU : translateClosedForm n d v = u := by
    simpa only [v, neg_neg] using translateClosedForm_neg_translate n (-d) u
  rw [← hU, formEmbedding_translateClosedForm, coulombGroundProjection_translate,
    (translateFermionL2 n d).norm_map, (translateFermionL2 n d).norm_map,
    closedFragmentEnergyForm_translate, fragmentGroundEnergy_translate, closedMass_translateClosedForm]
  exact hgap v

end Isomerization
