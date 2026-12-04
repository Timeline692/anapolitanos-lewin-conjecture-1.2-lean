import Isomerization.ClusterOccupationForm
import Isomerization.ClusterDecoupledLower

open Set

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Subtracting the exact intercluster interaction leaves a closed form
bounded below by the isolated energy at the prescribed occupation. -/
theorem closedOccupationDecoupledPair_diag_ge_threshold (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : ι → Spatial)
    (q : ElectronAllocation ι n) (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q)) :
    clusterOccupationThreshold m Y ν q * closedMass u ≤
      (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u).re := by
  let B := closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1)
  let t := clusterOccupationThreshold m Y ν q
  let A := clusterOccupationSector R c q
  change t * closedMass u ≤ (B u u).re
  have hu' : u ∈ closure (formCoreToClosure n '' {ψ : FermionFormCore n | ∀ s x, ψ.val s x ≠ 0 → x ∈ A}) :=
    (closedDirichletFormDomain_carrier A).le hu
  have hClosed : IsClosed {v | t * closedMass v ≤ (B v v).re} :=
    isClosed_le (continuous_const.mul (continuous_closedMass n))
      (Complex.continuous_re.comp (B.continuous.clm_apply continuous_id))
  refine closure_minimal ?_ hClosed hu'
  rintro _ ⟨ψ, hψ, rfl⟩
  let v := formCoreToClosure n ψ
  change t * closedMass v ≤ (B v v).re
  simp only [B, closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, Complex.sub_re]
  change t * closedMass v ≤ closedFragmentEnergyForm m Y n v - _
  rw [show v = formCoreToClosure n ψ from rfl, closedMass_core, closedFragmentEnergyForm_core,
    closedOccupationCrossPair_core_diag]
  exact unnormalizedFragmentEnergyForm_sub_clusterSectorCross_ge_threshold m Y ν c hR hFour hY q ψ hψ

end Isomerization
