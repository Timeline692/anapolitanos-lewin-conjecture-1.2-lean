import Isomerization.ClusterCutoffGram
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set ContinuousLinearMap
open scoped BigOperators InnerProductSpace InnerProduct

noncomputable section

namespace Isomerization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem norm_sub_starProjection_le_of_mem (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    (x y : H) (hy : y ∈ P) : ‖x - P.starProjection x‖ ≤ ‖x - y‖ := by
  rw [P.starProjection_minimal]
  have hLow : BddBelow (Set.range fun p : P => ‖x - p.val‖) :=
    ⟨0, fun _ ⟨p, hp⟩ => hp ▸ norm_nonneg _⟩
  exact ciInf_le hLow ⟨y, hy⟩

/-- The two one-sided distances between physical subspaces bound the norm of
the difference of their orthogonal projections. -/
theorem norm_starProjection_sub_le_of_distance (P Q : Submodule ℂ H)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hP : ∀ x ∈ P, ‖x - Q.starProjection x‖ ≤ a * ‖x‖)
    (hQ : ∀ x ∈ Q, ‖x - P.starProjection x‖ ≤ b * ‖x‖) :
    ‖P.starProjection - Q.starProjection‖ ≤ a + b := by
  let p := P.starProjection
  let q := Q.starProjection
  let idH := ContinuousLinearMap.id ℂ H
  have hpq : ‖(idH - q).comp p‖ ≤ a := by
    apply ContinuousLinearMap.opNorm_le_bound _ ha
    intro x
    exact (hP (p x) (P.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (P.norm_starProjection_apply_le x) ha)
  have hqp : ‖(idH - p).comp q‖ ≤ b := by
    apply ContinuousLinearMap.opNorm_le_bound _ hb
    intro x
    exact (hQ (q x) (Q.starProjection_apply_mem x)).trans
      (mul_le_mul_of_nonneg_left (Q.norm_starProjection_apply_le x) hb)
  have hAdj : adjoint ((idH - p).comp q) = q.comp (idH - p) := by
    rw [adjoint_comp, map_sub]
    change (adjoint Q.starProjection).comp (adjoint (ContinuousLinearMap.id ℂ H) -
      adjoint P.starProjection) = _
    rw [Q.starProjection_isSymmetric.clm_adjoint_eq, adjoint_id, P.starProjection_isSymmetric.clm_adjoint_eq]
  have hRight : ‖q.comp (idH - p)‖ ≤ b := by
    rw [← hAdj, LinearIsometryEquiv.norm_map]
    exact hqp
  have hDecomp : p - q = (idH - q).comp p - q.comp (idH - p) := by
    ext x : 1
    change p x - q x = p x - q (p x) - q (x - p x)
    rw [map_sub]
    abel
  change ‖p - q‖ ≤ _
  rw [hDecomp]
  exact (norm_sub_le _ _).trans (add_le_add hpq hRight)

set_option maxHeartbeats 1100000 in
/-- A perturbed finite orthonormal family has a nearby physical projection.
The stated constant uses a sum of errors and applies to degenerate spaces. -/
theorem norm_starProjection_sub_le_of_near_orthonormal_family {ι : Type*} [Fintype ι]
    (a b : ι → H) (ha : Orthonormal ℂ a) (P Q : Submodule ℂ H)
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (hP : P = Submodule.span ℂ (Set.range a)) (hQ : Q = Submodule.span ℂ (Set.range b))
    {η : ℝ} (hη : 0 ≤ η) (hNear : ∀ i, ‖a i - b i‖ ≤ η)
    (hSmall : (Fintype.card ι : ℝ) * η < 1) :
    let δ := (Fintype.card ι : ℝ) * η
    ‖P.starProjection - Q.starProjection‖ ≤ δ + δ / (1 - δ) := by
  let A := Fintype.linearCombination ℂ a
  let B := Fintype.linearCombination ℂ b
  let δ := (Fintype.card ι : ℝ) * η
  have hδ : 0 ≤ δ := mul_nonneg (Nat.cast_nonneg _) hη
  have hpos : 0 < 1 - δ := sub_pos.mpr hSmall
  have hRa : LinearMap.range A = P := by rw [hP]; exact Fintype.range_linearCombination _ _
  have hRb : LinearMap.range B = Q := by rw [hQ]; exact Fintype.range_linearCombination _ _
  have hSynthesis (u : ι → ℂ) : ‖A u - B u‖ ≤ δ * ‖A u‖ := by
    have hCoeff (i : ι) : ‖u i‖ ≤ ‖A u‖ := by
      have hi : inner ℂ (a i) (A u) = u i := ha.inner_right_fintype u i
      rw [← hi]
      simpa only [ha.norm_eq_one i, one_mul] using norm_inner_le_norm (a i) (A u)
    change ‖(∑ i, u i • a i) - ∑ i, u i • b i‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    calc
      _ ≤ ∑ i, ‖u i • (a i - b i)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, ‖A u‖ * η :=
        Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul (hCoeff i) (hNear i) (norm_nonneg _) (norm_nonneg _)
      _ = δ * ‖A u‖ := by simp [δ, mul_assoc, mul_comm, mul_left_comm]
  refine norm_starProjection_sub_le_of_distance P Q hδ (div_nonneg hδ hpos.le) ?_ ?_
  · intro x hx
    rw [← hRa] at hx
    obtain ⟨u, rfl⟩ := hx
    have hu : B u ∈ Q := hRb ▸ ⟨u, rfl⟩
    exact (norm_sub_starProjection_le_of_mem Q (A u) (B u) hu).trans (hSynthesis u)
  · intro y hy
    rw [← hRb] at hy
    obtain ⟨u, rfl⟩ := hy
    have hu : A u ∈ P := hRa ▸ ⟨u, rfl⟩
    have h := hSynthesis u
    have hLower : (1 - δ) * ‖A u‖ ≤ ‖B u‖ := by
      have h' : ‖A u‖ ≤ ‖A u - B u‖ + ‖B u‖ := by
        simpa only [sub_add_cancel] using norm_add_le (A u - B u) (B u)
      rw [sub_mul, one_mul]
      linarith only [h', h]
    have hN : ‖A u‖ ≤ ‖B u‖ / (1 - δ) := (le_div_iff₀ hpos).mpr (by rwa [mul_comm])
    calc
      _ ≤ ‖B u - A u‖ := norm_sub_starProjection_le_of_mem P (B u) (A u) hu
      _ ≤ δ * ‖A u‖ := by rwa [norm_sub_rev]
      _ ≤ δ * (‖B u‖ / (1 - δ)) := mul_le_mul_of_nonneg_left hN hδ
      _ = δ / (1 - δ) * ‖B u‖ := by ring

end Isomerization
