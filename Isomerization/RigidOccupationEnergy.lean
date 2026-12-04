import Isomerization.ClusterOccupationSelection
import Isomerization.ClusterOccupationForm
import Isomerization.RigidShapeCompactness

open Set

noncomputable section

namespace Isomerization

/-- The occupation Dirichlet bottom approaches the isolated threshold
uniformly over independent rigid motions of fixed fragment shapes. -/
theorem clusterOccupation_dirichlet_energy_near_isolated_rigid_uniform
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ > 0, ∀ (Y : Configuration m) (U : ι → Spatial ≃ₗᵢ[ℝ] Spatial) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (rotateConfiguration (nuclearFragment m ν a) (U a) (Q a))) →
      ∀ R ≥ R₀, (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      ∀ q : ElectronAllocation ι n,
        (dirichletTrialEnergies m Y (clusterOccupationSector R c q)).Nonempty ∧
        |closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) - clusterOccupationThreshold m Y ν q| ≤ ε := by
  obtain ⟨K, hK, _, hRot⟩ := exists_compact_rigidFragmentShapeFamily (nuclearFragment m ν) Q
  obtain ⟨R₀, hR₀, hNear⟩ := clusterOccupation_dirichlet_energy_near_isolated_on_compact m ν n hK hε
  refine ⟨R₀, hR₀, fun Y U c hRigid R hR hSep q => ?_⟩
  let Q' := fun a => rotateConfiguration (nuclearFragment m ν a) (U a) (Q a)
  rw [clusterOccupationThreshold_translate m Y ν Q' c hRigid q]
  exact hNear Q' (hRot U) Y c hRigid R hR hSep q

/-- Separation makes the actual spectral shift and the cross-potential loss
smaller than the isolated product gap, including the loss from clipping. -/
theorem clusterOccupation_dirichlet_gapBudget_rigid_uniform
    {ι : Type*} [Fintype ι] [Nonempty ι] (m : Molecule) (ν : Fin m.nuclei → ι) (n : ℕ)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {g : ℝ} (hg : 0 < g) :
    ∃ R₀ > 0, ∀ (Y : Configuration m) (U : ι → Spatial ≃ₗᵢ[ℝ] Spatial) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c a) (rotateConfiguration (nuclearFragment m ν a) (U a) (Q a))) →
      ∀ R ≥ R₀, (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      ∀ q : ElectronAllocation ι n,
        (dirichletTrialEnergies m Y (clusterOccupationSector R c q)).Nonempty ∧
        ∀ {ε : ℝ}, ε ≤ 1 / 4 →
          g / 4 ≤ g * (1 - ε) - clusterCrossNormBound m n (2 * R) -
            (closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) - clusterOccupationThreshold m Y ν q) := by
  obtain ⟨R₁, hR₁, hNear⟩ := clusterOccupation_dirichlet_energy_near_isolated_rigid_uniform m ν n Q
    (div_pos hg (by norm_num : (0 : ℝ) < 4))
  let C := ((n : ℝ) + (m.electrons : ℝ)) ^ 2
  let R₀ := max R₁ (C / g)
  refine ⟨R₀, hR₁.trans_le (le_max_left _ _), fun Y U c hRigid R hR hSep q => ?_⟩
  obtain ⟨hActive, hShift⟩ := hNear Y U c hRigid R ((le_max_left _ _).trans hR) hSep q
  refine ⟨hActive, fun {ε} hε => ?_⟩
  have hRpos : 0 < R := hR₁.trans_le ((le_max_left _ _).trans hR)
  have hC : C ≤ R * g := (div_le_iff₀ hg).mp ((le_max_right _ _).trans hR)
  have hδ : clusterCrossNormBound m n (2 * R) ≤ g / 4 := by
    change C / (2 * (2 * R)) ≤ g / 4
    apply (div_le_iff₀ (by positivity : 0 < 2 * (2 * R))).mpr
    convert hC using 1
    ring
  have hCutoff := mul_le_mul_of_nonneg_left (sub_le_sub_left hε 1) hg.le
  linarith only [(abs_le.mp hShift).2, hδ, hCutoff]

end Isomerization
