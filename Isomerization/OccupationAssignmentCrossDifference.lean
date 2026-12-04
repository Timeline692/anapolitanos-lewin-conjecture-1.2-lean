import Isomerization.OccupationAssignmentCrossPair
import Isomerization.OccupationAssignmentInteraction
import Isomerization.OccupationProductLowSpace

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 2500000 in
/-- In assignment coordinates the difference between the actual shifted forms
is exactly the bounded physical cross potential minus the scalar energy shift. -/
theorem occupationAssignmentInteracting_sub_decoupled_apply
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (E shift : ℝ) (u v : fullProductDirichletFormDomain S (clusterAssignmentCell R c σ)) :
    let Ω := clusterAssignmentCell R c σ
    let JD := fullProductDirichletEmbedding S Ω
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
    let B₀ := fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
      (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
      (nuclearFragmentConfiguration m Y ν true) S Ω E
    occupationAssignmentInteractingAtEnergyPair m Y hR c q hFour σ hσ S hS (E + shift) u v - B₀ u v =
      inner ℂ (JD u) (V (JD v) - (shift : ℂ) • JD v) := by
  let Ω := clusterAssignmentCell R c σ
  let JD := fullProductDirichletEmbedding S Ω
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  let B₀ := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let u' := L.symm u
  let v' := L.symm v
  let J := formEmbedding n
  have hu : L u' = u := L.apply_symm_apply u
  have hv : L v' = v := L.apply_symm_apply v
  have hDec : B₀ u v = occupationDecoupledAtEnergyPair m Y ν hd c q hsep hY E u'.val v'.val := calc
    _ = B₀ (L u') (L v') := (congrArg₂ (fun x y : fullProductDirichletFormDomain S Ω => B₀ x y) hu hv).symm
    _ = _ := occupationAssignmentGraphEquiv_decoupledAtEnergyPair m Y ν hR hd c q hsep hFour hY
      σ hσ S hS E u' v'
  have hCross : inner ℂ (JD u) (V (JD v)) = closedOccupationCrossPair m Y ν hd c q hsep hY u'.val v'.val := calc
    _ = inner ℂ (JD (L u')) (V (JD (L v'))) :=
      (congrArg₂ (fun x y : fullProductDirichletFormDomain S Ω => inner ℂ (JD x) (V (JD y))) hu hv).symm
    _ = _ := occupationAssignmentGraphEquiv_crossPair m Y ν hR hd c q hsep hFour hY σ hσ S hS u' v'
  let T := spinorL2ClusterSplit S
  have hRep (w : fullProductDirichletFormDomain S Ω) :
      occupationRepresentativeProductMap R c q σ S (L.symm w).val = T (JD w) :=
    occupationAssignmentGraphEquiv_symm_representative hR hFour q σ hσ S hS w
  have hInner : inner ℂ (JD u) (JD v) = inner ℂ (J u'.val) (J v'.val) := calc
    _ = inner ℂ (T (JD u)) (T (JD v)) := (T.inner_map_map (JD u) (JD v)).symm
    _ = inner ℂ (occupationRepresentativeProductMap R c q σ S u'.val)
        (occupationRepresentativeProductMap R c q σ S v'.val) :=
      (congrArg₂ (inner ℂ) (hRep u) (hRep v)).symm
    _ = _ := occupationRepresentativeProductMap_inner hR hFour q σ hσ S u'.property v'.property
  change occupationInteractingAtEnergyPair m Y n (E + shift) u'.val v'.val - B₀ u v = _
  rw [hDec, occupationInteracting_sub_decoupledAtEnergy_apply m Y ν hd c q hsep hY E shift]
  simp only [occupationCrossShiftOperator, sub_apply, smul_apply, id_apply, inner_sub_right, inner_smul_right]
  rw [hInner, hCross, closedOccupationCrossPair_apply]

end Isomerization
