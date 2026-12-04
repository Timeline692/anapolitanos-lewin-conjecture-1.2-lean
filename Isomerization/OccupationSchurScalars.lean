import Isomerization.OccupationSchurScales

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

/-! ### Scalar inputs for the sixth order Schur estimate

The Schur complement argument needs the cross-interaction norm at the half
separation `d = r / 2` in the closed form `K / r`, and it needs the
perturbation triple from `clusterPerturbation_trueEnergy_tenth_le` repackaged
as a conjunction ordered the way Schur consumes it: first the smallness bound
against the spectral gap `g / 2`, then the rate bound `I * r⁻¹`. -/

/-- At the Schur scale `d = r / 2` the physical cross norm is exactly `K / r`
with `K = ((n : ℝ) + (m.electrons : ℝ)) ^ 2`; the factor `2` in the definition
of `clusterCrossNormBound` cancels the halved distance. -/
theorem clusterCrossNormBound_half_eq {m : Molecule} {n : ℕ} {r : ℝ} (hr : 0 < r) :
    clusterCrossNormBound m n (r / 2) = ((n : ℝ) + (m.electrons : ℝ)) ^ 2 / r := by
  unfold clusterCrossNormBound
  have hd : 2 * (r / 2) ≠ 0 := by
    have : (0 : ℝ) < r / 2 := by linarith only [hr]
    positivity
  rw [div_eq_div_iff hd hr.ne']
  ring

/-- The same identity in the inverse-distance convention used by the Schur
scalars, so the cross term can be added to an `r⁻¹`-rate bound directly. -/
theorem clusterCrossNormBound_half_le_inv {m : Molecule} {n : ℕ} {r : ℝ} (hr : 0 < r) :
    clusterCrossNormBound m n (r / 2) ≤ ((n : ℝ) + (m.electrons : ℝ)) ^ 2 * r⁻¹ := by
  rw [clusterCrossNormBound_half_eq hr, div_eq_mul_inv]

/-- The perturbation triple at the true interacting energy, ordered and shaped
for the Schur estimate: the cross norm plus the ground-energy shift is at most
`g / 2` once the separation dominates the gap, and it is always at most
`I * r⁻¹` with `I = 2 * ((n : ℝ) + (m.electrons : ℝ)) ^ 2 + A`. -/
theorem occupationAssignmentSchurScalars_trueEnergy_tenth
    {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {r : ℝ} (hr : 0 < r) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * (r / 10) + r / 2 ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * (r / 10) ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10)
    (u₀ : sobolevGraphClosure n)
    (hu₀ : u₀ ∈ closedDirichletFormDomain (clusterOccupationSector (r / 10) c q))
    (hm₀ : closedMass u₀ = 1) {A g : ℝ} (hA : 0 ≤ A) (hg : 0 < g)
    (hTrial : (occupationDecoupledAtEnergyPair m Y ν (by positivity : 0 < r / 2) c q hsep hY
      (clusterOccupationThreshold m Y ν q) u₀ u₀).re ≤ A / r)
    (hlarge : 2 * (2 * ((n : ℝ) + (m.electrons : ℝ)) ^ 2 + A) / g ≤ r) :
    clusterCrossNormBound m n (r / 2) + |closedDirichletGroundEnergy m Y
        (clusterOccupationSector (r / 10) c q) - clusterOccupationThreshold m Y ν q| ≤ g / 2 ∧
    clusterCrossNormBound m n (r / 2) + |closedDirichletGroundEnergy m Y
        (clusterOccupationSector (r / 10) c q) - clusterOccupationThreshold m Y ν q| ≤
      (2 * ((n : ℝ) + (m.electrons : ℝ)) ^ 2 + A) * r⁻¹ := by
  have h :=
    clusterPerturbation_trueEnergy_tenth_le m Y ν hr c q hsep hFour hY u₀ hu₀ hm₀ hA hg hTrial
  exact ⟨h.2.2 hlarge, h.2.1⟩

end Isomerization
