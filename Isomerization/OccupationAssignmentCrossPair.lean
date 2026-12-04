import Isomerization.FullProductCutoffSpan
import Isomerization.PhysicalAssignmentDipoleResidual
import Isomerization.VariationalEigenstate

open MeasureTheory ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem ambient_weighted_diagonal_of_ae (f : Positions n → ℝ)
    (u v : FermionAmbientL2 n) (ψ : Spinor n)
    (hu : ∀ s, (u s : Positions n → ℂ) =ᵐ[volume] ψ s)
    (hv : ∀ s, (v s : Positions n → ℂ) =ᵐ[volume] fun x => f x • u s x) :
    inner ℂ u v = ((∑ s, ∫ x, f x * ‖ψ s x‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [hu s, hv s] with x hx hy
  change u s x = ψ s x at hx
  change v s x = f x • u s x at hy
  rw [hy, hx, RCLike.inner_apply', Complex.real_smul, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq]
  calc
    _ = (f x : ℂ) * (ψ s x * conj (ψ s x)) := by ring
    _ = _ := by rw [Complex.mul_conj]

private theorem ambientAssignmentCrossOperator_symmetric' (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {R d : ℝ} (hd : 0 < d) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (u v : FermionAmbientL2 n) :
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
    inner ℂ (V u) v = inner ℂ u (V v) := by
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  change inner ℂ (V u) v = inner ℂ u (V v)
  simp only [PiLp.inner_apply, MeasureTheory.L2.inner_def]
  refine Finset.sum_congr rfl fun s _ => integral_congr_ae ?_
  filter_upwards [ambientAssignmentCrossOperator_ae m Y ν hd c q hsep hY u s,
    ambientAssignmentCrossOperator_ae m Y ν hd c q hsep hY v s] with x hx hy
  rw [hx, hy, Complex.real_smul, Complex.real_smul, RCLike.inner_apply', RCLike.inner_apply',
    map_mul, Complex.conj_ofReal]
  ring

private theorem physical_pair_eq_of_dense_diag {C D H K : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : D →L[ℂ] H) (V : H →L[ℂ] H) (J : D →L[ℂ] K) (W : K →L[ℂ] K)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (hW : ∀ x y, inner ℂ (W x) y = inner ℂ x (W y))
    (ι : C → D) (hι : DenseRange ι)
    (hDiag : ∀ p : C, inner ℂ (A (ι p)) (V (A (ι p))) = inner ℂ (J (ι p)) (W (J (ι p))))
    (u v : D) : inner ℂ (A u) (V (A v)) = inner ℂ (J u) (W (J v)) := by
  let B := complementPhysicalPair A V
  let B₀ := complementPhysicalPair J W
  let F := B - B₀
  have hHerm (x y : D) : conj (F x y) = F y x := by
    change conj (B x y - B₀ x y) = B y x - B₀ y x
    rw [map_sub, complementPhysicalPair_hermitian A V hV, complementPhysicalPair_hermitian J W hW]
  have hZero (w : D) : (F w w).re = 0 := by
    have hCont : Continuous (fun z : D => (F z z).re) :=
      Complex.continuous_re.comp (F.continuous.clm_apply continuous_id)
    refine hι.induction_on w (isClosed_eq hCont continuous_const) ?_
    intro p
    change (inner ℂ (A (ι p)) (V (A (ι p))) - inner ℂ (J (ι p)) (W (J (ι p)))).re = 0
    rw [hDiag p, sub_self, Complex.zero_re]
  exact sub_eq_zero.mp (hermitianForm_pair_eq_zero_of_diag_zero F hHerm
    (fun w => (hZero w).ge) v u (hZero v))

set_option maxHeartbeats 4200000 in
/-- Normalized restriction to one assignment preserves the exact mixed
interfragment Coulomb form. -/
theorem occupationAssignmentGraphEquiv_crossPair
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (u v : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
    let JD := fullProductDirichletEmbedding S (clusterAssignmentCell R c σ)
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
    inner ℂ (JD (L u)) (V (JD (L v))) = closedOccupationCrossPair m Y ν hd c q hsep hY u.val v.val := by
  let D := closedDirichletFormDomain (clusterOccupationSector R c q)
  letI : InnerProductSpace ℂ D := Submodule.innerProductSpace D
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let JD := fullProductDirichletEmbedding S (clusterAssignmentCell R c σ)
  let J : D →L[ℂ] FermionHilbertL2 n := (formEmbedding n).comp D.subtypeL
  let N : ℝ := occupationAssignmentCellCount q
  let A : D →L[ℂ] FermionAmbientL2 n :=
    (Real.sqrt N : ℂ) • ((occupationAssignmentPhysicalComponent R c σ).comp J)
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  let W := fermionOccupationCrossOperator m Y ν hd c q hsep hY
  let f := clusterSectorCrossPotential m Y ν R c q
  have hJA (w : D) : JD (L w) = A w := by
    apply (spinorL2ClusterSplit S).injective
    calc
      _ = occupationRepresentativeProductMap R c q σ S w.val :=
        occupationAssignmentGraphEquiv_representative hR hFour q σ hσ S hS w
      _ = _ := by
        let x := occupationAssignmentPhysicalComponent R c σ (formEmbedding n w.val)
        change (Real.sqrt N : ℂ) • spinorL2ClusterSplit S x =
          spinorL2ClusterSplit S ((Real.sqrt N : ℂ) • x)
        exact ((spinorL2ClusterSplit S).map_smul _ _).symm
  have hDiag (ψ : (fermionCoreSupportedIn (clusterOccupationSector R c q) : Submodule ℂ (FermionFormCore n))) :
      let p := occupationSupportedCoreToClosed R c q ψ
      inner ℂ (A p) (V (A p)) = inner ℂ (J p) (W (J p)) := by
    let p := occupationSupportedCoreToClosed R c q ψ
    let a := fermionCoreToL2 n ψ.val
    let ζ := occupationAssignmentComponent R c σ ψ.val.val
    let hζ := occupationAssignmentComponent_smooth_compact R c σ ψ.val
    let z := smoothSpinorAmbientL2 ζ hζ
    have hJa : J p = a := formEmbedding_core ψ.val
    have hAz : A p = (Real.sqrt N : ℂ) • z := by
      change (Real.sqrt N : ℂ) • occupationAssignmentPhysicalComponent R c σ (J p) = _
      exact congrArg (fun x : FermionAmbientL2 n => (Real.sqrt N : ℂ) • x)
        (occupationAssignmentPhysicalComponent_core hR hFour q ψ.val ψ.property σ)
    have hAzPair : inner ℂ (A p) (V (A p)) = (N : ℂ) * inner ℂ z (V z) := by
      have hN : 0 ≤ N := Nat.cast_nonneg _
      rw [hAz, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hN]
    have hi : inner ℂ z (V z) = ((∑ s, ∫ x, f x * ‖ζ s x‖ ^ 2 : ℝ) : ℂ) :=
      ambient_weighted_diagonal_of_ae f z (V z) ζ (smoothSpinorAmbientL2_ae ζ hζ)
        (ambientAssignmentCrossOperator_ae m Y ν hd c q hsep hY z)
    have h₀ : inner ℂ (J p) (W (J p)) = ((∑ s, ∫ x, f x * ‖ψ.val.val s x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hJa]
      change inner ℂ a.val (W a).val = _
      exact ambient_weighted_diagonal_of_ae f a.val (W a).val ψ.val.val (fermionCoreToL2_coe ψ.val)
        (ambientAssignmentCrossOperator_ae m Y ν hd c q hsep hY a.val)
    have hdis := pairwise_disjoint_clusterClosedBalls R c fun a b hab => by linarith only [hR, hFour hab]
    have hScale : (∑ s, ∫ x, f x * ‖ψ.val.val s x‖ ^ 2) = N * ∑ s, ∫ x, f x * ‖ζ s x‖ ^ 2 :=
      occupationAssignmentComponent_weightedPotential_eq f (clusterSectorCrossPotential_measurable m Y ν R c q)
        (clusterSectorCrossPotential_abs_le m Y ν hd c q hsep hY)
        (clusterSectorCrossPotential_perm m Y ν R c q hdis) hR hFour q ψ.val ψ.property σ hσ
    change inner ℂ (A p) (V (A p)) = inner ℂ (J p) (W (J p))
    rw [hAzPair, hi, h₀, hScale, Complex.ofReal_mul]
  change inner ℂ (JD (L u)) (V (JD (L v))) = inner ℂ (J u) (W (J v))
  rw [hJA u, hJA v]
  exact physical_pair_eq_of_dense_diag A V J W
    (ambientAssignmentCrossOperator_symmetric' m Y ν hd c q hsep hY)
    (fermionOccupationCrossOperator_symmetric m Y ν hd c q hsep hY)
    (occupationSupportedCoreToClosed R c q) (occupationSupportedCoreToClosed_denseRange R c q) hDiag u v

end Isomerization
