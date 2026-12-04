import Isomerization.BoundFragmentTransport
import Isomerization.ClosedFragmentRotation

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem fragmentBinding_rotate (m : Molecule) (Y : Configuration m) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    0 < n → fragmentGroundEnergy m (rotateConfiguration m U Y) n <
      fragmentGroundEnergy m (rotateConfiguration m U Y) (n - 1) :=
  fragmentBinding_of_groundEnergy_eq m Y _ (fragmentGroundEnergy_rotate m Y U) hBinding

theorem mem_coulombHamiltonianGroundEigenspace_rotate_iff (m : Molecule)
    (Y : Configuration m) (U : Spatial ≃ₗᵢ[ℝ] Spatial) (f : FermionHilbertL2 n) :
    rotateFermionL2 n U f ∈ coulombHamiltonianGroundEigenspace m (rotateConfiguration m U Y) n ↔
      f ∈ coulombHamiltonianGroundEigenspace m Y n :=
  mem_coulombHamiltonianGroundEigenspace_transport_iff m Y _ (rotateClosedForm n U)
    (rotateFermionL2 n U) (formEmbedding_rotateClosedForm n U)
    (closedFragmentEnergyForm_rotate m Y U) (fragmentGroundEnergy_rotate m Y U n) f

theorem coulombGroundProjectionOfBinding_rotate (m : Molecule) (Y : Configuration m)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1))
    (f : FermionHilbertL2 n) :
    coulombGroundProjectionOfBinding m (rotateConfiguration m U Y) (fragmentBinding_rotate m Y U hBinding)
      (rotateFermionL2 n U f) =
        rotateFermionL2 n U (coulombGroundProjectionOfBinding m Y hBinding f) :=
  coulombGroundProjectionOfBinding_transport m Y _ (rotateClosedForm n U)
    (rotateFermionL2 n U) (formEmbedding_rotateClosedForm n U)
    (closedFragmentEnergyForm_rotate m Y U) (fragmentGroundEnergy_rotate m Y U n)
    hBinding (fragmentBinding_rotate m Y U hBinding) f

theorem coulombGroundProjectionLiftOfBinding_rotate (m : Molecule) (Y : Configuration m)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1))
    (f : FermionHilbertL2 n) :
    coulombGroundProjectionLiftOfBinding m (rotateConfiguration m U Y) (fragmentBinding_rotate m Y U hBinding)
      (rotateFermionL2 n U f) =
        rotateClosedForm n U (coulombGroundProjectionLiftOfBinding m Y hBinding f) :=
  coulombGroundProjectionLiftOfBinding_transport m Y _ (rotateClosedForm n U)
    (rotateFermionL2 n U) (formEmbedding_rotateClosedForm n U)
    (closedFragmentEnergyForm_rotate m Y U) (fragmentGroundEnergy_rotate m Y U n)
    hBinding (fragmentBinding_rotate m Y U hBinding) f

/-- A rotation followed by a translation intertwines the bound-fragment
ground projections. -/
theorem coulombGroundProjectionOfBinding_rotate_translate (m : Molecule) (Y : Configuration m)
    (U : Spatial ≃ₗᵢ[ℝ] Spatial) (d : Spatial)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1))
    (f : FermionHilbertL2 n) :
    let Z := rotateConfiguration m U Y
    let hZ := fragmentBinding_rotate m Y U hBinding
    coulombGroundProjectionOfBinding m (translate m d Z) (fragmentBinding_translate m Z d hZ)
      (translateFermionL2 n d (rotateFermionL2 n U f)) =
        translateFermionL2 n d (rotateFermionL2 n U (coulombGroundProjectionOfBinding m Y hBinding f)) := by
  dsimp only
  rw [coulombGroundProjectionOfBinding_translate m (rotateConfiguration m U Y) d
      (fragmentBinding_rotate m Y U hBinding) (rotateFermionL2 n U f),
    coulombGroundProjectionOfBinding_rotate m Y U hBinding f]

set_option maxHeartbeats 1000000 in
/-- The same positive projection gap works for all rigid motions of a bound
fragment. -/
theorem exists_coulombGroundProjectionGapOfBinding_rigid_uniform (m : Molecule) (Y : Configuration m)
    (hBinding : 0 < n → fragmentGroundEnergy m Y n < fragmentGroundEnergy m Y (n - 1)) :
    ∃ g > 0, ∀ (U : Spatial ≃ₗᵢ[ℝ] Spatial) (d : Spatial) (u : sobolevGraphClosure n),
      let Z := rotateConfiguration m U Y
      let hZ := fragmentBinding_rotate m Y U hBinding
      g * (‖formEmbedding n u‖ ^ 2 -
        ‖coulombGroundProjectionOfBinding m (translate m d Z) (fragmentBinding_translate m Z d hZ)
          (formEmbedding n u)‖ ^ 2) ≤
        closedFragmentEnergyForm m (translate m d Z) n u -
          fragmentGroundEnergy m (translate m d Z) n * closedMass u := by
  obtain ⟨g, hg, hGap⟩ := coulombHamiltonian_groundProjectionGap_of_binding m Y hBinding
  refine ⟨g, hg, fun U d u => ?_⟩
  let Z := rotateConfiguration m U Y
  let Z' := translate m d Z
  let hZ := fragmentBinding_rotate m Y U hBinding
  let hZ' := fragmentBinding_translate m Z d hZ
  let G := (rotateClosedForm n U).trans (translateClosedFormEquiv n d)
  let P := (rotateFermionL2 n U).trans (translateFermionL2Equiv n d)
  have hEmbed (v : sobolevGraphClosure n) : formEmbedding n (G v) = P (formEmbedding n v) := by
    change formEmbedding n (translateClosedForm n d (rotateClosedForm n U v)) =
      translateFermionL2 n d (rotateFermionL2 n U (formEmbedding n v))
    rw [formEmbedding_translateClosedForm, formEmbedding_rotateClosedForm]
  have hForm (v : sobolevGraphClosure n) :
      closedFragmentEnergyForm m Z' n (G v) = closedFragmentEnergyForm m Y n v :=
    (closedFragmentEnergyForm_translate m Z d (rotateClosedForm n U v)).trans
      (closedFragmentEnergyForm_rotate m Y U v)
  have hEnergy : fragmentGroundEnergy m Z' n = fragmentGroundEnergy m Y n :=
    (fragmentGroundEnergy_translate m Z d n).trans (fragmentGroundEnergy_rotate m Y U n)
  exact coulombGroundProjectionGapOfBinding_transport m Y Z' G P hEmbed hForm hEnergy
    hBinding hZ' hGap u

end Isomerization
