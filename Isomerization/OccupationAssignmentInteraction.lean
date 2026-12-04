import Isomerization.FullDecoupledOccupationInverse

noncomputable section

namespace Isomerization

variable {n : ℕ}

section

variable (m : Molecule) (Y : Configuration m)
  {R : ℝ} (hR : 0 < R) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
  (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
  (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
  (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)

local notation "Ω" => clusterAssignmentCell R c σ
local notation "PD" => fullProductDirichletFormDomain S Ω
local notation "OD" => closedDirichletFormDomain (clusterOccupationSector R c q)
local notation "L" => occupationAssignmentGraphEquiv hR hFour q σ hσ S hS

/-- The actual interacting occupation form expressed on one assignment cell. -/
def occupationAssignmentInteractingAtEnergyPair (E : ℝ) : PD →L⋆[ℂ] PD →L[ℂ] ℂ :=
  let D := OD
  let G := L
  let j : PD →L[ℂ] sobolevGraphClosure n := D.subtypeL.comp G.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let F := occupationInteractingAtEnergyPair m Y n E
  ((F.flip.comp j).flip).comp j

theorem occupationAssignmentInteractingAtEnergyPair_apply (E : ℝ) (u v : PD) :
    occupationAssignmentInteractingAtEnergyPair m Y hR c q hFour σ hσ S hS E u v =
      occupationInteractingAtEnergyPair m Y n E ((L).symm u).val ((L).symm v).val := rfl

end

end Isomerization
