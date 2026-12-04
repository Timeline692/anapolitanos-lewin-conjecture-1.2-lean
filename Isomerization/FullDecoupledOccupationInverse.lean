import Isomerization.FullDecoupledDirichletInverse
import Isomerization.FullProductOccupationEnergy

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 2200000 in
/-- The supported reduced weak inverse transfers to the actual occupation graph
with the same physical forcing in the representative coordinates. -/
theorem occupationDecoupledWeakInverse_transport
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (P : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n) (E : ℝ) :
    let Ω := clusterAssignmentCell R c σ
    let JD := fullProductDirichletEmbedding S Ω
    let Q := localizedHighDomain JD P
    let BD := fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
      (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
      (nuclearFragmentConfiguration m Y ν true) S Ω E
    let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
    ∀ (U : FermionAmbientL2 n →L[ℂ] Q),
      (∀ t (w : Q), BD w.val (U t).val = inner ℂ (JD w.val) t) →
      ∀ (t : FermionAmbientL2 n) (z : closedDirichletFormDomain (clusterOccupationSector R c q)),
        L z ∈ Q →
        let v := L.symm (U t).val
        occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E z.val v.val =
          inner ℂ (occupationRepresentativeProductMap R c q σ S z.val) (spinorL2ClusterSplit S t) := by
  dsimp only
  intro U hSolve t z hz
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let JD := fullProductDirichletEmbedding S (clusterAssignmentCell R c σ)
  let v := L.symm (U t).val
  let F := fullDecoupledAtEnergyPair (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
    (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S E
  have hv : L v = (U t).val := L.apply_symm_apply _
  change occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E z.val v.val =
    inner ℂ (occupationRepresentativeProductMap R c q σ S z.val) (spinorL2ClusterSplit S t)
  calc
    _ = F (L z).val (L v).val :=
      (occupationAssignmentGraphEquiv_decoupledAtEnergyPair m Y ν hR hd c q hsep hFour hY
        σ hσ S hS E z v).symm
    _ = inner ℂ (JD (L z)) t := by
      rw [hv]
      exact hSolve t ⟨L z, hz⟩
    _ = inner ℂ (spinorL2ClusterSplit S (JD (L z))) (spinorL2ClusterSplit S t) :=
      (spinorL2ClusterSplit_inner S (JD (L z)) t).symm
    _ = _ := by
      change inner ℂ (spinorL2ClusterSplit S (fullProductAmbientEmbedding S (L z).val))
        (spinorL2ClusterSplit S t) = _
      rw [occupationAssignmentGraphEquiv_representative hR hFour q σ hσ S hS z]

/-- Transferring a product Dirichlet state to the occupation sector preserves
its physical L² norm. -/
theorem occupationAssignmentGraphEquiv_symm_physicalNorm
    {R : ℝ} (hR : 0 < R) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (w : fullProductDirichletFormDomain S (clusterAssignmentCell R c σ)) :
    ‖formEmbedding n ((occupationAssignmentGraphEquiv hR hFour q σ hσ S hS).symm w).val‖ =
      ‖fullProductDirichletEmbedding S (clusterAssignmentCell R c σ) w‖ := by
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let D := fullProductDirichletFormDomain S (clusterAssignmentCell R c σ)
  let v := L.symm w
  have hv : L v = w := L.apply_symm_apply w
  have hmass : fullProductFormMass S (L v).val = fullProductFormMass S w.val :=
    congrArg (fun z : D => fullProductFormMass S z.val) hv
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖formEmbedding n v.val‖ ^ 2 = closedMass v.val :=
      (closedMass_eq_norm_sq_formEmbedding v.val).symm
    _ = fullProductFormMass S (L v).val :=
      (occupationAssignmentGraphEquiv_mass hR hFour q σ hσ S hS v).symm
    _ = fullProductFormMass S w.val := hmass
    _ = ‖fullProductDirichletEmbedding S (clusterAssignmentCell R c σ) w‖ ^ 2 := rfl

end Isomerization
