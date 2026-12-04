import Isomerization.FragmentRotation
import Mathlib.Topology.MetricSpace.ProperSpace

open Set

noncomputable section

namespace Isomerization

/-- The bounded configurations with the same pairwise distances contain all
orthogonal images of the reference shape. -/
theorem exists_compact_rigidShapeFamily (m : Molecule) (Y : Configuration m) :
    ∃ K : Set (Configuration m), IsCompact K ∧ Y ∈ K ∧
      ∀ U : Spatial ≃ₗᵢ[ℝ] Spatial, rotateConfiguration m U Y ∈ K := by
  let S : Set (Positions m.nuclei) :=
    {x | ‖x‖ ≤ ‖Y.val‖ ∧ ∀ i j, dist (x i) (x j) = dist (Y.val i) (Y.val j)}
  let K : Set (Configuration m) := Subtype.val ⁻¹' S
  have hI : ∀ x ∈ S, Function.Injective x := by
    intro x hx i j hij
    apply Y.property
    apply dist_eq_zero.mp
    rw [← hx.2 i j, hij, dist_self]
  have hImage : Subtype.val '' K = S := by
    ext x
    constructor
    · rintro ⟨X, hX, rfl⟩
      exact hX
    · intro hx
      exact ⟨⟨x, hI x hx⟩, hx, rfl⟩
  have hClosed : IsClosed S := by
    have hD : IsClosed {x : Positions m.nuclei | ∀ i j, dist (x i) (x j) = dist (Y.val i) (Y.val j)} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq ((continuous_apply i).dist (continuous_apply j)) continuous_const
    exact (isClosed_le continuous_norm continuous_const).inter hD
  have hSub : S ⊆ Metric.closedBall (0 : Positions m.nuclei) ‖Y.val‖ := by
    intro x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.1
  refine ⟨K, ?_, ⟨le_rfl, fun _ _ => rfl⟩, ?_⟩
  · apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [hImage]
    exact (isCompact_closedBall _ _).of_isClosed_subset hClosed hSub
  · intro U
    refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => ?_), fun i j => ?_⟩
    · rw [rotateConfiguration_apply, U.norm_map]
      exact norm_le_pi_norm Y.val i
    · simp only [rotateConfiguration_apply, U.isometry.dist_eq]

/-- Independent orthogonal motions of finitely many fixed fragment shapes
are contained in a single compact family of collision-free internal shapes. -/
theorem exists_compact_rigidFragmentShapeFamily {ι : Type*} (m : ι → Molecule)
    (Q : ∀ a, Configuration (m a)) :
    ∃ K : Set (∀ a, Configuration (m a)), IsCompact K ∧ Q ∈ K ∧
      ∀ U : ι → Spatial ≃ₗᵢ[ℝ] Spatial, (fun a => rotateConfiguration (m a) (U a) (Q a)) ∈ K := by
  choose K hK hQ hRot using fun a => exists_compact_rigidShapeFamily (m a) (Q a)
  exact ⟨{x | ∀ a, x a ∈ K a}, isCompact_pi_infinite hK, hQ, fun U a => hRot a (U a)⟩

end Isomerization
