import Isomerization.OccupationAssignmentCrossDifference
import Isomerization.OccupationSchurThreshold

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

set_option maxHeartbeats 3000000

section Assignment

variable {n : ℕ} (m : Molecule) (Y : Configuration m)
  {R : ℝ} (hR : 0 < R) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
  (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
  (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
  (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)

local notation "Ω" => clusterAssignmentCell R c σ
local notation "PD" => fullProductDirichletFormDomain S Ω
local notation "JD" => fullProductDirichletEmbedding S Ω
local notation "A" => clusterOccupationSector R c q
local notation "G" => occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
local notation "B" => occupationAssignmentInteractingAtEnergyPair m Y hR c q hFour σ hσ S hS

theorem occupationAssignmentInteractingAtEnergyPair_hermitian (E : ℝ) (u v : PD) :
    conj (B E u v) = B E v u := by
  let x : sobolevGraphClosure n := ((G).symm u).val
  let y : sobolevGraphClosure n := ((G).symm v).val
  have h₁ : B E u v = occupationInteractingAtEnergyPair m Y n E x y :=
    occupationAssignmentInteractingAtEnergyPair_apply m Y hR c q hFour σ hσ S hS E u v
  have h₂ : B E v u = occupationInteractingAtEnergyPair m Y n E y x :=
    occupationAssignmentInteractingAtEnergyPair_apply m Y hR c q hFour σ hσ S hS E v u
  have h : conj (occupationInteractingAtEnergyPair m Y n E x y) =
      occupationInteractingAtEnergyPair m Y n E y x :=
    closedShiftedElectronicPair_hermitian m Y (nuclearRepulsion m Y - 1 - E) x y
  exact (congrArg (starRingEnd ℂ) h₁).trans (h.trans h₂.symm)

/-- Localization to one assignment cell preserves the normalized zero of the
true occupation form. The physical norm here is the assignment L² norm. -/
theorem occupationAssignmentAtGround_formHasNormalizedZero
    (hne : (dirichletTrialEnergies m Y A).Nonempty) :
    let E := closedDirichletGroundEnergy m Y A
    (∀ u : PD, 0 ≤ (B E u u).re) ∧ ∃ u : PD, ‖JD u‖ = 1 ∧ (B E u u).re = 0 := by
  let E := closedDirichletGroundEnergy m Y A
  let F := occupationInteractingAtEnergyPair m Y n E
  let g := G
  have h : (∀ u ∈ closedDirichletFormDomain A, 0 ≤ (F u u).re) ∧
      ∃ u ∈ closedDirichletFormDomain A, ‖formEmbedding n u‖ = 1 ∧ (F u u).re = 0 :=
    occupationAtGround_formHasNormalizedZero m Y R c q hne
  have hApply (z : PD) : B E z z = F (g.symm z).val (g.symm z).val :=
    occupationAssignmentInteractingAtEnergyPair_apply m Y hR c q hFour σ hσ S hS E z z
  have hPos (z : PD) : 0 ≤ (B E z z).re :=
    (congrArg (fun a : ℂ => 0 ≤ a.re) (hApply z)).mpr (h.1 (g.symm z).val (g.symm z).property)
  refine ⟨hPos, ?_⟩
  refine Exists.elim h.2 (fun u hu => ?_)
  let w : closedDirichletFormDomain A := ⟨u, hu.1⟩
  have hw : g.symm (g w) = w := g.symm_apply_apply w
  refine ⟨g w, ?_, ?_⟩
  · exact (occupationAssignmentGraphEquiv_symm_physicalNorm hR c q hFour σ hσ S hS (g w)).symm.trans
      ((congrArg (fun z : closedDirichletFormDomain A => ‖formEmbedding n z.val‖) hw).trans hu.2.1)
  · exact (congrArg Complex.re (hApply (g w))).trans
      ((congrArg (fun z : closedDirichletFormDomain A => (F z.val z.val).re) hw).trans hu.2.2)

end Assignment

/-- Shifting the actual assignment form from the isolated threshold to the
interacting bottom subtracts the energy difference times the physical mass. -/
theorem occupationAssignmentInteracting_diagonal_shift {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (E₀ E : ℝ) (u : fullProductDirichletFormDomain S (clusterAssignmentCell R c σ)) :
    let Ω := clusterAssignmentCell R c σ
    let JD := fullProductDirichletEmbedding S Ω
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
    let B₀ := fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
      (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
      (nuclearFragmentConfiguration m Y ν true) S Ω E₀
    occupationAssignmentInteractingAtEnergyPair m Y hR c q hFour σ hσ S hS E u u =
      ((E₀ - E : ℝ) : ℂ) * ((‖JD u‖ ^ 2 : ℝ) : ℂ) +
        (B₀ u u + inner ℂ (JD u) (V (JD u))) := by
  have h := occupationAssignmentInteracting_sub_decoupled_apply
    m Y ν hR hd c q hsep hFour hY σ hσ S hS E₀ (E - E₀) u u
  let Ω := clusterAssignmentCell R c σ
  let JD := fullProductDirichletEmbedding S Ω
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  let B₀ := fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
    (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
    (nuclearFragmentConfiguration m Y ν true) S Ω E₀
  have hShift : E₀ + (E - E₀) = E := by ring
  have hInner : inner ℂ (JD u) (V (JD u) - ((E - E₀ : ℝ) : ℂ) • JD u) =
      inner ℂ (JD u) (V (JD u)) - ((E - E₀ : ℝ) : ℂ) * ((‖JD u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_right, inner_smul_right]
    exact congrArg (fun z : ℂ => inner ℂ (JD u) (V (JD u)) - ((E - E₀ : ℝ) : ℂ) * z)
      ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (JD u)).trans (Complex.ofReal_pow _ _).symm)
  have hForm := congrArg (fun x : ℝ =>
    occupationAssignmentInteractingAtEnergyPair m Y hR c q hFour σ hσ S hS x u u - B₀ u u) hShift
  have hEq := hForm.symm.trans (h.trans hInner)
  exact (sub_eq_iff_eq_add.mp hEq).trans (by simp only [Complex.ofReal_sub]; ring)

end Isomerization
