import Isomerization.ClusterCrossPotential
import Isomerization.FermionBoundedMultiplier
import Isomerization.FixedComplementSchur

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate InnerProductSpace BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

abbrev OccupationFormSpace (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) :=
  ↥(closedDirichletFormDomain (clusterOccupationSector R c q))

/-- The physical embedding of the closed Dirichlet domain of an occupation. -/
def occupationFormEmbedding (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) :
    OccupationFormSpace R c q →L[ℂ] FermionHilbertL2 n :=
  (formEmbedding n).comp (closedDirichletFormDomain (clusterOccupationSector R c q)).subtypeL

theorem norm_occupationFormEmbedding_le (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n) :
    ‖occupationFormEmbedding R c q‖ ≤ 1 := by
  apply (occupationFormEmbedding R c q).opNorm_le_bound zero_le_one
  intro u
  change ‖formEmbedding n u.val‖ ≤ 1 * ‖u.val‖
  exact (norm_formEmbedding_le u.val).trans_eq (one_mul _).symm

/-- Physical operator-norm bound for the cross interaction at gap `d`. -/
def clusterCrossNormBound (m : Molecule) (n : ℕ) (d : ℝ) : ℝ :=
  ((n : ℝ) + (m.electrons : ℝ)) ^ 2 / (2 * d)

section Sector

variable (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
  {R d : ℝ} (hd : 0 < d) (c : ι → Spatial) (q : ElectronAllocation ι n)
  (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
  (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)

omit [Fintype ι] in
include hd hsep in
private theorem sectorClosedBalls_disjoint :
    Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R) :=
  pairwise_disjoint_clusterClosedBalls R c (fun _ _ hab => by linarith only [hsep hab, hd])

/-- Actual multiplication by the cross interaction of an occupation sector,
extended by zero off the sector. -/
def fermionOccupationCrossOperator : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n :=
  fermionBoundedMultiplier (clusterSectorCrossPotential m Y ν R c q)
    (clusterSectorCrossPotential_measurable m Y ν R c q).aestronglyMeasurable
    (B := clusterCrossNormBound m n d)
    (fun x => by simpa only [Real.norm_eq_abs] using clusterSectorCrossPotential_abs_le m Y ν hd c q hsep hY x)
    (clusterSectorCrossPotential_perm m Y ν R c q (sectorClosedBalls_disjoint hd c hsep))

theorem fermionOccupationCrossOperator_norm_le :
    ‖fermionOccupationCrossOperator m Y ν hd c q hsep hY‖ ≤ clusterCrossNormBound m n d := by
  unfold fermionOccupationCrossOperator
  exact fermionBoundedMultiplier_norm_le _ _ _ _

theorem fermionOccupationCrossOperator_symmetric (u v : FermionHilbertL2 n) :
    inner ℂ (fermionOccupationCrossOperator m Y ν hd c q hsep hY u) v =
      inner ℂ u (fermionOccupationCrossOperator m Y ν hd c q hsep hY v) := by
  unfold fermionOccupationCrossOperator
  exact fermionBoundedMultiplier_symmetric _ _ _ _ u v

/-- The cross potential as a sesquilinear form on the physical graph domain. -/
def closedOccupationCrossPair : sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  complementPhysicalPair (formEmbedding n) (fermionOccupationCrossOperator m Y ν hd c q hsep hY)

theorem closedOccupationCrossPair_apply (u v : sobolevGraphClosure n) :
    closedOccupationCrossPair m Y ν hd c q hsep hY u v =
      inner ℂ (formEmbedding n u) (fermionOccupationCrossOperator m Y ν hd c q hsep hY (formEmbedding n v)) := rfl

theorem norm_closedOccupationCrossPair_apply_le (u v : sobolevGraphClosure n) :
    ‖closedOccupationCrossPair m Y ν hd c q hsep hY u v‖ ≤
      clusterCrossNormBound m n d * ‖formEmbedding n u‖ * ‖formEmbedding n v‖ := by
  let V := fermionOccupationCrossOperator m Y ν hd c q hsep hY
  rw [closedOccupationCrossPair_apply]
  calc
    _ ≤ ‖formEmbedding n u‖ * ‖V (formEmbedding n v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖formEmbedding n u‖ * (clusterCrossNormBound m n d * ‖formEmbedding n v‖) :=
      mul_le_mul_of_nonneg_left ((V.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (fermionOccupationCrossOperator_norm_le m Y ν hd c q hsep hY)
          (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem norm_closedOccupationCrossPair_apply_le_graph (u v : sobolevGraphClosure n) :
    ‖closedOccupationCrossPair m Y ν hd c q hsep hY u v‖ ≤ clusterCrossNormBound m n d * ‖u‖ * ‖v‖ :=
  (norm_closedOccupationCrossPair_apply_le m Y ν hd c q hsep hY u v).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_formEmbedding_le u) (by
      unfold clusterCrossNormBound; positivity)) (norm_formEmbedding_le v) (norm_nonneg _) (by
      unfold clusterCrossNormBound; positivity))

theorem closedOccupationCrossPair_hermitian (u v : sobolevGraphClosure n) :
    conj (closedOccupationCrossPair m Y ν hd c q hsep hY u v) =
      closedOccupationCrossPair m Y ν hd c q hsep hY v u :=
  complementPhysicalPair_hermitian (formEmbedding n) _
    (fermionOccupationCrossOperator_symmetric m Y ν hd c q hsep hY) u v

theorem closedOccupationCrossPair_core_diag (ψ : FermionFormCore n) :
    (closedOccupationCrossPair m Y ν hd c q hsep hY
      (formCoreToClosure n ψ) (formCoreToClosure n ψ)).re =
      ∑ s, ∫ x, clusterSectorCrossPotential m Y ν R c q x * ‖ψ.val s x‖ ^ 2 := by
  rw [closedOccupationCrossPair_apply, formEmbedding_core]
  unfold fermionOccupationCrossOperator
  exact fermionBoundedMultiplier_inner_core_diag _ _ _ _ ψ

/-- Subtract the exact cross interaction while keeping the same form domain
and scalar energy shift. On the sector this leaves the isolated local forms. -/
def closedOccupationDecoupledPair (C : ℝ) :
    sobolevGraphClosure n →L⋆[ℂ] sobolevGraphClosure n →L[ℂ] ℂ :=
  closedShiftedElectronicPair m Y n C - closedOccupationCrossPair m Y ν hd c q hsep hY

set_option maxHeartbeats 1000000 in
theorem closedOccupationDecoupledPair_hermitian (C : ℝ) (u v : sobolevGraphClosure n) :
    conj (closedOccupationDecoupledPair m Y ν hd c q hsep hY C u v) =
      closedOccupationDecoupledPair m Y ν hd c q hsep hY C v u := by
  simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, map_sub]
  change star (closedShiftedElectronicPair m Y n C u v) -
    conj (closedOccupationCrossPair m Y ν hd c q hsep hY u v) = _
  exact congrArg₂ (fun (p q : ℂ) => p - q)
    (closedShiftedElectronicPair_hermitian m Y C u v)
    (closedOccupationCrossPair_hermitian m Y ν hd c q hsep hY u v)

/-- The energy perturbation is bounded by its physical operator norm times mass. -/
theorem abs_closedOccupationInteracting_sub_decoupled_le_mass (C : ℝ) (u : sobolevGraphClosure n) :
    |(closedShiftedElectronicPair m Y n C u u).re -
      (closedOccupationDecoupledPair m Y ν hd c q hsep hY C u u).re| ≤
      clusterCrossNormBound m n d * closedMass u := by
  simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, Complex.sub_re, sub_sub_cancel]
  rw [closedMass_eq_norm_sq_formEmbedding, pow_two, ← mul_assoc]
  exact (Complex.abs_re_le_norm _).trans (norm_closedOccupationCrossPair_apply_le m Y ν hd c q hsep hY u u)

theorem closedOccupationDecoupledPair_core_diag (ψ : FermionFormCore n) :
    (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1)
      (formCoreToClosure n ψ) (formCoreToClosure n ψ)).re =
      ∑ s, ∫ x, fragmentFormDensity m Y ψ.val s x -
        clusterSectorCrossPotential m Y ν R c q x * ‖ψ.val s x‖ ^ 2 := by
  have hCross (s : Spins n) : Integrable (fun x =>
      clusterSectorCrossPotential m Y ν R c q x * ‖ψ.val s x‖ ^ 2) := by
    let δ := clusterCrossNormBound m n d
    let f := clusterSectorCrossPotential m Y ν R c q
    obtain ⟨hs, hc⟩ := ψ.property.2 s
    refine ((continuous_compact_mass_integrable hs.continuous hc).const_mul δ).mono'
      ((clusterSectorCrossPotential_measurable m Y ν R c q).aestronglyMeasurable.mul
        (hs.continuous.norm.pow 2).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    change ‖f x * ‖ψ.val s x‖ ^ 2‖ ≤ δ * ‖ψ.val s x‖ ^ 2
    rw [norm_mul, Real.norm_eq_abs (f x), Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (clusterSectorCrossPotential_abs_le m Y ν hd c q hsep hY x) (sq_nonneg _)
  simp only [closedOccupationDecoupledPair, ContinuousLinearMap.sub_apply, Complex.sub_re]
  change closedFragmentEnergyForm m Y n (formCoreToClosure n ψ) - _ = _
  rw [closedFragmentEnergyForm_core, unnormalizedFragmentEnergyForm_eq_integral_density m Y _ ψ.property.2,
    closedOccupationCrossPair_core_diag, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ =>
    (integral_sub (fragmentFormDensity_integrable m Y ψ.val ψ.property.2 s) (hCross s)).symm

end Sector

/-- On every allowed assignment cell the subtracted physical density is
exactly the sum of the corresponding within-cluster densities. -/
theorem fragmentFormDensity_sub_sectorCross_eq_sum_local (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → ι) (R : ℝ) (c : ι → Spatial) (q : ElectronAllocation ι n)
    (hsep : Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R))
    (σ : Fin n → ι) (hσ : clusterAssignmentAllocation σ = q) {x : Positions n}
    (hx : x ∈ clusterAssignmentCell R c σ) (ψ : Spinor n) (s : Spins n) :
    fragmentFormDensity m Y ψ s x - clusterSectorCrossPotential m Y ν R c q x * ‖ψ s x‖ ^ 2 =
      ∑ a, restrictedFragmentFormDensity (nuclearFragment m ν a) (nuclearFragmentConfiguration m Y ν a)
        (electronicRegionIndices (some ∘ σ) a) ψ s x := by
  classical
  let T (i : Fin n) := ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2
  have hKin : (∑ a, ∑ i ∈ electronicRegionIndices (some ∘ σ) a, T i) = ∑ i, T i := by
    simp only [electronicRegionIndices, Finset.sum_filter, Function.comp_apply, Option.some.injEq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hPot := fragmentPotential_eq_sum_assigned_add_sector_cross m Y ν R c q hsep σ hσ hx
  unfold fragmentFormDensity restrictedFragmentFormDensity
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
  change (∑ i, T i) + (nuclearRepulsion m Y + fragmentElectronicPotential m Y x) * ‖ψ s x‖ ^ 2 -
    _ = (∑ a, ∑ i ∈ electronicRegionIndices (some ∘ σ) a, T i) + _
  rw [hKin, hPot, Finset.sum_add_distrib]
  ring

end Isomerization
