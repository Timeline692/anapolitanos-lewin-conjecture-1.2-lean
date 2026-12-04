import Isomerization.ClusterOccupationForm
import Isomerization.LowRayleighSubspace

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- On a concrete Coulomb occupation sector, a gap for the decoupled
reference form controls the distance of interacting low-energy vectors to
the reference subspace. -/
theorem clusterOccupation_lowRayleigh_distance_sq_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {R d : ℝ} (hd : 0 < d) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (C : ℝ) (K : Submodule ℂ (FermionHilbertL2 n)) [K.HasOrthogonalProjection]
    {E₀ g ε : ℝ} (hg : 0 < g)
    (hgap : ∀ v : OccupationFormSpace R c q,
      g * ‖occupationFormEmbedding R c q v - K.starProjection (occupationFormEmbedding R c q v)‖ ^ 2 ≤
        (closedOccupationDecoupledPair m Y ν hd c q hsep hY C v.val v.val).re - E₀ * closedMass v.val)
    (u : OccupationFormSpace R c q)
    (hlow : (closedShiftedElectronicPair m Y n C u.val u.val).re ≤
      (E₀ + clusterCrossNormBound m n d + ε) * closedMass u.val) :
    ‖occupationFormEmbedding R c q u - K.starProjection (occupationFormEmbedding R c q u)‖ ^ 2 ≤
      ((2 * clusterCrossNormBound m n d + ε) / g) * closedMass u.val := by
  let J := occupationFormEmbedding R c q
  let q₀ (v : OccupationFormSpace R c q) := (closedOccupationDecoupledPair m Y ν hd c q hsep hY C v.val v.val).re
  let q₁ (v : OccupationFormSpace R c q) := (closedShiftedElectronicPair m Y n C v.val v.val).re
  have hMass (v : OccupationFormSpace R c q) : closedMass v.val = ‖J v‖ ^ 2 :=
    closedMass_eq_norm_sq_formEmbedding v.val
  simp_rw [hMass] at hgap hlow ⊢
  exact lowRayleigh_distance_sq_le J K q₀ q₁ hg hgap
    (fun v => by
      rw [← hMass v]
      exact abs_closedOccupationInteracting_sub_decoupled_le_mass m Y ν hd c q hsep hY C v.val) u hlow

end Isomerization
