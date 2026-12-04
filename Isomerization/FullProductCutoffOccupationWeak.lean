import Isomerization.FullProductCutoffWeak
import Isomerization.FullProductOccupationEnergy

open scoped ContDiff InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 1800000 in
/-- The inverse image of a localized full-product solution solves the
occupation Dirichlet weak equation against every occupation graph test. -/
theorem occupationDecoupledAtEnergyPair_cutoff_inverseImage_weak
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
    {A D K : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
    (hK : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ K)
    (hsupp : ∀ x, f x ≠ 0 → x ∈ clusterAssignmentCell R c σ)
    (E : ℝ) (u : fullProductFormDomain S) (t : FermionAmbientL2 n)
    (hweak : ∀ w : fullProductFormDomain S,
      fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
        (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S E w u =
        inner ℂ (fullProductAmbientEmbedding S w) t) :
    let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
    let Z := ambientCutoffPhysical f hf hA t + ambientCutoffResidual f hf hD hK u.val
    ∃ v : closedDirichletFormDomain (clusterOccupationSector R c q),
      (L v).val = fullProductScalarMultiplier S f hf hperm hA hD u ∧
      ∀ z : closedDirichletFormDomain (clusterOccupationSector R c q),
        occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E z.val v.val =
          inner ℂ (occupationRepresentativeProductMap R c q σ S z.val) (spinorL2ClusterSplit S Z) := by
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let Z := ambientCutoffPhysical f hf hA t + ambientCutoffResidual f hf hD hK u.val
  let Q := fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
    (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S E
  obtain ⟨w, hw, hwWeak⟩ := fullDecoupledAtEnergyPair_cutoff_dirichlet_weak S f hf hperm hA hD hK
    (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
    (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) E
    (clusterAssignmentCell R c σ) hsupp u t hweak
  let v := L.symm w
  have hV : L v = w := L.apply_symm_apply w
  refine ⟨v, (congrArg Subtype.val hV).trans hw, fun z => ?_⟩
  calc
    _ = Q (L z).val (L v).val :=
      (occupationAssignmentGraphEquiv_decoupledAtEnergyPair m Y ν hR hd c q hsep hFour hY
        σ hσ S hS E z v).symm
    _ = inner ℂ (fullProductAmbientEmbedding S (L z).val) Z := by
      rw [hV]
      exact hwWeak (L z)
    _ = inner ℂ (spinorL2ClusterSplit S (fullProductAmbientEmbedding S (L z).val))
        (spinorL2ClusterSplit S Z) :=
      (spinorL2ClusterSplit_inner S (fullProductAmbientEmbedding S (L z).val) Z).symm
    _ = _ := by rw [occupationAssignmentGraphEquiv_representative hR hFour q σ hσ S hS z]

end Isomerization
