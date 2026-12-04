import Isomerization.NeutralDispersionCenterIndependence
import Isomerization.ExteriorQuadraticDispersionField
import Isomerization.QuadrupoleExactDegreeTwo
import Mathlib.Analysis.InnerProductSpace.Positive

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Matrix Topology

noncomputable section
namespace Isomerization

/-- The three Cartesian unit directions used to sample the dipole source. -/
def dipoleDirectionAxis (i : Fin 3) : Spatial := EuclideanSpace.basisFun (Fin 3) ℝ i

/-- The unit diagonal in the plane of two distinct Cartesian axes. -/
def dipoleDirectionDiagonal (i j : Fin 3) : Spatial :=
  (Real.sqrt 2)⁻¹ • (dipoleDirectionAxis i + dipoleDirectionAxis j)

theorem norm_dipoleDirectionAxis (i : Fin 3) : ‖dipoleDirectionAxis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one i

private theorem inner_dipoleDirectionAxis (a : Spatial) (i : Fin 3) :
    ⟪dipoleDirectionAxis i, a⟫_ℝ = a i := by
  exact ((EuclideanSpace.basisFun (Fin 3) ℝ).repr_apply_apply a i).symm

theorem norm_dipoleDirectionDiagonal (i j : Fin 3) (hij : i ≠ j) :
    ‖dipoleDirectionDiagonal i j‖ = 1 := by
  have hroot : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs : ‖dipoleDirectionAxis i + dipoleDirectionAxis j‖ = Real.sqrt 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) hpos.le).1
    rw [hroot, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp_rw [inner_dipoleDirectionAxis]
    norm_num [dipoleDirectionAxis, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, hij, Ne.symm hij]
  rw [dipoleDirectionDiagonal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hs, inv_mul_cancel₀ hpos.ne']

private theorem inner_dipoleDirectionDiagonal (a : Spatial) (i j : Fin 3) :
    ⟪dipoleDirectionDiagonal i j, a⟫_ℝ = (Real.sqrt 2)⁻¹ * (a i + a j) := by
  rw [dipoleDirectionDiagonal, real_inner_smul_left, inner_add_left, inner_dipoleDirectionAxis, inner_dipoleDirectionAxis]

private theorem inner_spatial_coordinates (a b : Spatial) : ⟪a, b⟫_ℝ = ∑ i, a i * b i := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  rfl

/-- The actual dipole angular kernel extends to a trace-free degree-two
quadratic on separation vectors before normalization. -/
def dipoleDirectionQuadraticKernel (a b x : Spatial) : ℝ :=
  ‖x‖ ^ 2 * ⟪a, b⟫_ℝ - 3 * ⟪x, a⟫_ℝ * ⟪x, b⟫_ℝ

theorem dipoleDirectionQuadraticKernel_of_unit (a b x : Spatial) (hx : ‖x‖ = 1) :
    dipoleDirectionQuadraticKernel a b x = dipoleDipoleCoefficient x a b := by
  simp [dipoleDirectionQuadraticKernel, dipoleDipoleCoefficient, hx]

theorem sum_dipoleDipoleCoefficient_axis (a b : Spatial) :
    (∑ i, dipoleDipoleCoefficient (dipoleDirectionAxis i) a b) = 0 := by
  simp_rw [dipoleDipoleCoefficient, inner_dipoleDirectionAxis]
  simp only [inner_spatial_coordinates, Fin.sum_univ_three]
  ring

private theorem dipoleDipoleCoefficient_mixed (a b : Spatial) (i j : Fin 3) :
    2 * dipoleDipoleCoefficient (dipoleDirectionDiagonal i j) a b -
      dipoleDipoleCoefficient (dipoleDirectionAxis i) a b -
      dipoleDipoleCoefficient (dipoleDirectionAxis j) a b =
      -3 * (a i * b j + a j * b i) := by
  have hroot : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hInv : 2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) := by
    field_simp
    nlinarith [hroot]
  simp only [dipoleDipoleCoefficient, inner_dipoleDirectionDiagonal, inner_dipoleDirectionAxis]
  linear_combination (-3 * (a i + a j) * (b i + b j)) * hInv

def dipoleDirectionMixedPair (k : Fin 3) : Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)] k

theorem dipoleDirectionMixedPair_distinct (k : Fin 3) :
    (dipoleDirectionMixedPair k).1 ≠ (dipoleDirectionMixedPair k).2 := by
  fin_cases k <;> decide

/-- The samples determine the complete spatial quadratic, including its
three mixed coefficients. -/
theorem dipoleDirectionQuadraticKernel_reconstruct (a b x : Spatial) :
    dipoleDirectionQuadraticKernel a b x =
      (∑ i : Fin 3, x i ^ 2 * dipoleDipoleCoefficient (dipoleDirectionAxis i) a b) +
      ∑ k : Fin 3, let i := (dipoleDirectionMixedPair k).1; let j := (dipoleDirectionMixedPair k).2
        x i * x j * (2 * dipoleDipoleCoefficient (dipoleDirectionDiagonal i j) a b -
          dipoleDipoleCoefficient (dipoleDirectionAxis i) a b -
          dipoleDipoleCoefficient (dipoleDirectionAxis j) a b) := by
  simp_rw [dipoleDipoleCoefficient_mixed]
  simp_rw [dipoleDipoleCoefficient, inner_dipoleDirectionAxis]
  simp [dipoleDirectionQuadraticKernel, inner_spatial_coordinates, EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs, Fin.sum_univ_three, dipoleDirectionMixedPair]
  ring

section Normed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A vector-valued quadratic assembled from the pure and mixed spatial
coefficients. -/
def dipoleDirectionQuadratic (A B : Fin 3 → H) (x : Spatial) : H :=
  (∑ i : Fin 3, x i ^ 2 • A i) +
    ∑ k : Fin 3, (x (dipoleDirectionMixedPair k).1 * x (dipoleDirectionMixedPair k).2) • B k

theorem dipoleDirectionQuadratic_smul (A B : Fin 3 → H) (x : Spatial) (c : ℝ) :
    dipoleDirectionQuadratic A B (c • x) = c ^ 2 • dipoleDirectionQuadratic A B x := by
  simp only [dipoleDirectionQuadratic, PiLp.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum,
    smul_smul, mul_pow]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring_nf

theorem contDiff_dipoleDirectionQuadratic (A B : Fin 3 → H) :
    ContDiff ℝ 2 (dipoleDirectionQuadratic A B) := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun x : Spatial => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (ContDiff.sum fun i _ => ((h i).pow 2).smul contDiff_const).add
    (ContDiff.sum fun i _ => ((h _).mul (h _)).smul contDiff_const)

private theorem fderiv_fderiv_dipole_linear_comp (L : H →L[ℝ] ℝ) {F : Spatial → H} {x : Spatial}
    (hF : ContDiffAt ℝ 2 F x) (u v : Spatial) :
    fderiv ℝ (fderiv ℝ (L ∘ F)) x u v = L (fderiv ℝ (fderiv ℝ F) x u v) := by
  let T := (ContinuousLinearMap.compL ℝ Spatial H ℝ) L
  have hNear : fderiv ℝ (L ∘ F) =ᶠ[𝓝 x] (T ∘ fderiv ℝ F) :=
    (hF.eventually (by simp)).mono fun y hy =>
      (L.hasFDerivAt.comp y (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hD := (hF.fderiv_right (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)).differentiableAt le_rfl
  rw [hNear.fderiv_eq, (T.hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
  rfl

end Normed

/-- A vector-valued quadratic with zero sum of diagonal coefficients has
vanishing spatial Laplacian. -/
theorem laplacian_dipoleDirectionQuadratic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B : Fin 3 → H) (hA : ∑ i, A i = 0) (x : Spatial) :
    ∑ i, fderiv ℝ (fderiv ℝ (dipoleDirectionQuadratic A B)) x (dipoleDirectionAxis i)
      (dipoleDirectionAxis i) = 0 := by
  let T := ∑ i, fderiv ℝ (fderiv ℝ (dipoleDirectionQuadratic A B)) x (dipoleDirectionAxis i)
      (dipoleDirectionAxis i)
  let L := innerSL ℝ T
  have hScalar : L ∘ dipoleDirectionQuadratic A B =
      spatialQuadratic (L (A 0)) (L (A 1)) (L (A 2)) (L (B 0) / 2) (L (B 1) / 2) (L (B 2) / 2) := by
    ext y
    simp [Function.comp_apply, dipoleDirectionQuadratic,
      Fin.sum_univ_three, dipoleDirectionMixedPair, spatialQuadratic]
    ring
  have hTrace : (spatialHessianMatrix (L ∘ dipoleDirectionQuadratic A B) x).trace = 0 := by
    rw [hScalar, trace_spatialHessianMatrix_spatialQuadratic]
    have h := congrArg L hA
    simp only [map_add, map_zero, Fin.sum_univ_three] at h
    rw [h, mul_zero]
  change (∑ i, fderiv ℝ (fderiv ℝ (L ∘ dipoleDirectionQuadratic A B)) x (dipoleDirectionAxis i)
    (dipoleDirectionAxis i)) = 0 at hTrace
  simp only [fderiv_fderiv_dipole_linear_comp L (contDiff_dipoleDirectionQuadratic A B).contDiffAt, ← map_sum] at hTrace
  change ⟪T, T⟫_ℝ = 0 at hTrace
  rw [real_inner_self_eq_norm_sq] at hTrace
  exact norm_eq_zero.mp (pow_eq_zero hTrace)

private abbrev DipoleUnitDirection := {e : Spatial // ‖e‖ = 1}

private def axisDirection (i : Fin 3) : DipoleUnitDirection :=
  ⟨dipoleDirectionAxis i, norm_dipoleDirectionAxis i⟩

private def diagonalDirection (k : Fin 3) : DipoleUnitDirection :=
  ⟨dipoleDirectionDiagonal (dipoleDirectionMixedPair k).1 (dipoleDirectionMixedPair k).2,
    norm_dipoleDirectionDiagonal _ _ (dipoleDirectionMixedPair_distinct k)⟩

section Physical

variable {n : ℕ} {ι : Type*} [Fintype ι]

local notation "V" => PiLp 2 (fun _ : ι => ℂ)
local notation "H₀" => FermionAmbientL2 n

private def dipolePure (W : DipoleUnitDirection → V →L[ℂ] H₀) (z : V) (i : Fin 3) : H₀ :=
  W (axisDirection i) z

private def dipoleMixed (W : DipoleUnitDirection → V →L[ℂ] H₀) (z : V) (k : Fin 3) : H₀ :=
  (2 : ℝ) • W (diagonalDirection k) z -
    dipolePure W z (dipoleDirectionMixedPair k).1 - dipolePure W z (dipoleDirectionMixedPair k).2

/-- The quadratic source in ambient L² reconstructed from the six unit
directions. The source representatives can be chosen independently. -/
def assignmentDipoleQuadraticField (W : DipoleUnitDirection → V →L[ℂ] H₀) (z : V) : Spatial → H₀ :=
  dipoleDirectionQuadratic (dipolePure W z) (dipoleMixed W z)

theorem assignmentDipoleQuadraticField_smul (W : DipoleUnitDirection → V →L[ℂ] H₀)
    (z : V) (x : Spatial) (t : ℝ) :
    assignmentDipoleQuadraticField W z (t • x) = t ^ 2 • assignmentDipoleQuadraticField W z x :=
  dipoleDirectionQuadratic_smul _ _ x t

theorem contDiff_assignmentDipoleQuadraticField (W : DipoleUnitDirection → V →L[ℂ] H₀) (z : V) :
    ContDiff ℝ 2 (assignmentDipoleQuadraticField W z) :=
  contDiff_dipoleDirectionQuadratic _ _

/-- Joint continuity in the direction and the superposition coefficients,
even though the original unit-direction representatives were arbitrary. -/
theorem continuous_assignmentDipoleQuadraticField_prod (W : DipoleUnitDirection → V →L[ℂ] H₀) :
    Continuous (fun p : Spatial × V => assignmentDipoleQuadraticField W p.2 p.1) := by
  have hx (i : Fin 3) : Continuous (fun p : Spatial × V => p.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst
  have hA (i : Fin 3) : Continuous (fun p : Spatial × V => dipolePure W p.2 i) :=
    (W (axisDirection i)).continuous.comp continuous_snd
  have hB (i : Fin 3) : Continuous (fun p : Spatial × V => dipoleMixed W p.2 i) :=
    ((continuous_const.smul ((W (diagonalDirection i)).continuous.comp continuous_snd)).sub (hA _)).sub (hA _)
  exact (continuous_finset_sum _ (fun i _ => ((hx i).pow 2).smul (hA i))).add
    (continuous_finset_sum _ fun i _ => ((hx _).mul (hx _)).smul (hB i))

private theorem ambient_real_weighted_sum_ae {α : Type*}
    (s : Finset α) (F : α → H₀) (ψ : α → Positions n → ℂ) (w : α → ℝ) (t : Spins n)
    (h : ∀ i, (F i t : Positions n → ℂ) =ᵐ[volume] ψ i) :
    (((∑ i ∈ s, w i • F i) : H₀) t : Positions n → ℂ) =ᵐ[volume]
      fun p => ∑ i ∈ s, w i • ψ i p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, PiLp.zero_apply] using
      (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Positions n))))
  | insert i l hi ih =>
    simp only [Finset.sum_insert hi, PiLp.add_apply, PiLp.smul_apply]
    filter_upwards [Lp.coeFn_add (w i • F i t) ((∑ j ∈ l, w j • F j) t),
      Lp.coeFn_smul (w i) (F i t), h i, ih] with p hAdd hSmul hElem hRest
    simpa only [Pi.add_apply, Pi.smul_apply, hSmul, hElem, hRest] using hAdd

private theorem dipoleMixed_ae (S : Finset (Fin n)) (c : Positions n) (d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (W : DipoleUnitDirection → V →L[ℂ] H₀)
    (hW : ∀ e, AssignmentReferenceDipoleSource S c e.val d₁ d₂ u v (W e))
    (z : V) (k : Fin 3) (s : Spins n) :
    (dipoleMixed W z k s : Positions n → ℂ) =ᵐ[volume] fun p =>
      (2 : ℝ) • groundDipoleSourceSpinor S c (diagonalDirection k).val d₁ d₂ Finset.univ (fun i => z i) u v s p -
        groundDipoleSourceSpinor S c (axisDirection (dipoleDirectionMixedPair k).1).val d₁ d₂ Finset.univ
          (fun i => z i) u v s p -
        groundDipoleSourceSpinor S c (axisDirection (dipoleDirectionMixedPair k).2).val d₁ d₂ Finset.univ
          (fun i => z i) u v s p := by
  let F := W (diagonalDirection k) z s
  let G := W (axisDirection (dipoleDirectionMixedPair k).1) z s
  let H := W (axisDirection (dipoleDirectionMixedPair k).2) z s
  change ((2 : ℝ) • F - G - H : SpinorL2 n) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub ((2 : ℝ) • F - G) H, Lp.coeFn_sub ((2 : ℝ) • F) G,
    Lp.coeFn_smul (2 : ℝ) F, hW (diagonalDirection k) z s,
    hW (axisDirection (dipoleDirectionMixedPair k).1) z s,
    hW (axisDirection (dipoleDirectionMixedPair k).2) z s] with p hOut hIn hSmul hF hG hH
  change F p = _ at hF
  change G p = _ at hG
  change H p = _ at hH
  simpa only [Pi.sub_apply, Pi.smul_apply, hIn, hSmul, hF, hG, hH] using hOut

set_option maxHeartbeats 2200000 in
/-- On the unit sphere the reconstructed vector is the actual physical
dipole source in the continuous electronic variables. -/
theorem assignmentDipoleQuadraticField_of_unit (S : Finset (Fin n)) (c : Positions n) (d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (W : DipoleUnitDirection → V →L[ℂ] H₀)
    (hW : ∀ e, AssignmentReferenceDipoleSource S c e.val d₁ d₂ u v (W e))
    (e : DipoleUnitDirection) (z : V) :
    assignmentDipoleQuadraticField W z e.val = W e z := by
  apply fermionAmbientL2_eq_of_same_spinor_ae _ (hW e z)
  intro s
  let x := e.val
  let A := dipolePure W z
  let B := dipoleMixed W z
  let P (i : Fin 3) := groundDipoleSourceSpinor S c (axisDirection i).val d₁ d₂ Finset.univ (fun j => z j) u v s
  let M (k : Fin 3) (p : Positions n) :=
    (2 : ℝ) • groundDipoleSourceSpinor S c (diagonalDirection k).val d₁ d₂ Finset.univ (fun j => z j) u v s p -
      P (dipoleDirectionMixedPair k).1 p - P (dipoleDirectionMixedPair k).2 p
  let a (i : Fin 3) := x i ^ 2
  let b (k : Fin 3) := x (dipoleDirectionMixedPair k).1 * x (dipoleDirectionMixedPair k).2
  have hA := ambient_real_weighted_sum_ae Finset.univ A P a s (fun i => hW (axisDirection i) z s)
  have hB := ambient_real_weighted_sum_ae Finset.univ B M b s (dipoleMixed_ae S c d₁ d₂ u v W hW z · s)
  change (((∑ i, a i • A i) s + (∑ k, b k • B k) s : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add ((∑ i, a i • A i) s) ((∑ k, b k • B k) s), hA, hB] with p hAdd hPure hMix
  rw [hAdd, Pi.add_apply, hPure, hMix]
  let q := electronicClusterFinSplit S (p - c)
  let D₁ := d₁ - ∑ i, q.1 i
  let D₂ := d₂ - ∑ i, q.2 i
  let t := electronicClusterSpinSplit S s
  let ψ := ∑ i : ι, z i * ((u i).val (t.1, none) q.1 * (v i).val (t.2, none) q.2)
  change (∑ i, a i • (dipoleDipoleCoefficient (dipoleDirectionAxis i) D₁ D₂ • ψ)) +
    (∑ k, b k • ((2 : ℝ) • (dipoleDipoleCoefficient (diagonalDirection k).val D₁ D₂ • ψ) -
      dipoleDipoleCoefficient (dipoleDirectionAxis (dipoleDirectionMixedPair k).1) D₁ D₂ • ψ -
      dipoleDipoleCoefficient (dipoleDirectionAxis (dipoleDirectionMixedPair k).2) D₁ D₂ • ψ)) =
      dipoleDipoleCoefficient x D₁ D₂ • ψ
  simp only [smul_smul, ← sub_smul, ← Finset.sum_smul, ← add_smul]
  rw [← dipoleDirectionQuadraticKernel_of_unit D₁ D₂ x e.property, dipoleDirectionQuadraticKernel_reconstruct]
  rfl

set_option maxHeartbeats 1600000 in
private theorem sum_dipolePure_eq_zero (S : Finset (Fin n)) (c : Positions n) (d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (W : DipoleUnitDirection → V →L[ℂ] H₀)
    (hW : ∀ e, AssignmentReferenceDipoleSource S c e.val d₁ d₂ u v (W e)) (z : V) :
    (∑ i, dipolePure W z i) = 0 := by
  apply PiLp.ext
  intro s
  apply Lp.ext
  let P (i : Fin 3) := groundDipoleSourceSpinor S c (axisDirection i).val d₁ d₂ Finset.univ (fun j => z j) u v s
  have h := ambient_real_weighted_sum_ae Finset.univ (dipolePure W z) P (fun _ => 1) s
    (fun i => hW (axisDirection i) z s)
  simp only [one_smul] at h
  have hZero : (fun p => ∑ i, P i p) =ᵐ[volume] (0 : Positions n → ℂ) := Eventually.of_forall fun p => by
    let q := electronicClusterFinSplit S (p - c)
    let D₁ := d₁ - ∑ i, q.1 i
    let D₂ := d₂ - ∑ i, q.2 i
    let t := electronicClusterSpinSplit S s
    let ψ := ∑ i : ι, z i * ((u i).val (t.1, none) q.1 * (v i).val (t.2, none) q.2)
    change (∑ i, dipoleDipoleCoefficient (dipoleDirectionAxis i) D₁ D₂ • ψ) = 0
    rw [← Finset.sum_smul, sum_dipoleDipoleCoefficient_axis, zero_smul]
  exact (h.trans hZero).trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)).symm

/-- Take the coefficients of the exact source after applying any fixed
real-linear map. The sum of the three diagonal coefficients still vanishes. -/
theorem assignmentDipoleQuadraticField_linear_image_coefficients
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : Finset (Fin n)) (c : Positions n) (d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (W : DipoleUnitDirection → V →L[ℂ] H₀)
    (hW : ∀ e, AssignmentReferenceDipoleSource S c e.val d₁ d₂ u v (W e))
    (L : H₀ →L[ℝ] H) :
    ∃ A B : V → Fin 3 → H, (∀ z, ∑ i, A z i = 0) ∧
      ∀ z x, L (assignmentDipoleQuadraticField W z x) = dipoleDirectionQuadratic (A z) (B z) x := by
  refine ⟨fun z i => L (dipolePure W z i), fun z i => L (dipoleMixed W z i), ?_, ?_⟩
  · intro z
    rw [← map_sum, sum_dipolePure_eq_zero S c d₁ d₂ u v W hW z, map_zero]
  · intro z x
    simp only [assignmentDipoleQuadraticField, dipoleDirectionQuadratic, map_add, map_sum, map_smul]

open scoped InnerProductSpace in
theorem laplacian_assignmentDipoleQuadraticField (S : Finset (Fin n)) (c : Positions n) (d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (W : DipoleUnitDirection → V →L[ℂ] H₀)
    (hW : ∀ e, AssignmentReferenceDipoleSource S c e.val d₁ d₂ u v (W e)) (z : V) (x : Spatial) :
    ∑ i, fderiv ℝ (fderiv ℝ (assignmentDipoleQuadraticField W z)) x (dipoleDirectionAxis i)
      (dipoleDirectionAxis i) = 0 := by
  letI : InnerProductSpace ℝ H₀ := InnerProductSpace.complexToReal
  exact laplacian_dipoleDirectionQuadratic _ _ (sum_dipolePure_eq_zero S c d₁ d₂ u v W hW z) x

end Physical

set_option maxHeartbeats 4200000 in
/-- One fixed bounded positive operator represents the inverse on the
ambient Hilbert space, independently of direction and displacement of the
centres. The translated model pairing agrees with this operator. -/
theorem AssignmentNeutralDispersionModel.exists_fixedDipoleQuadraticPairing
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → DipoleUnitDirection → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D) :
    let S := electronicRegionIndices (some ∘ σ) false
    let V := PiLp 2 (fun _ : ι => ℂ)
    let H := FermionAmbientL2 n
    ∃ (W : DipoleUnitDirection → V →L[ℂ] H) (T : H →L[ℂ] H),
      (∀ e, AssignmentReferenceDipoleSource S 0 e.val (fragmentShapeDipole m ν false Z₁)
        (fragmentShapeDipole m ν true Z₂) u v (W e)) ∧
      T.IsPositive ∧
      ∀ c e z, D c e z =
        inner ℂ (assignmentDipoleQuadraticField W z e.val) (T (assignmentDipoleQuadraticField W z e.val)) := by
  classical
  dsimp only
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := translate m₁ (0 : Spatial) Z₁
  let Y₂ := translate m₂ (0 : Spatial) Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ h₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ h₂
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hEnergy : E = fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S := by
    simp only [E, fullProductGroundEnergy, Y₁, Y₂, fragmentGroundEnergy_translate]
  have hModel (e : DipoleUnitDirection) :
      ∃ (W : PiLp 2 (fun _ : ι => ℂ) →L[ℂ] FermionAmbientL2 n) (U : FermionAmbientL2 n →L[ℂ] Q),
        AssignmentReferenceDipoleSource S 0 e.val (fragmentShapeDipole m ν false Z₁)
          (fragmentShapeDipole m ν true Z₂) u v W ∧
        AssignmentReferenceWeakInverse m₁ Y₁ m₂ Y₂ S hb₁ hb₂ E U ∧
        ∀ z, D (fun _ => 0) e z = inner ℂ (W z) (fullProductAmbientEmbedding S (U (W z)).val) := by
    obtain ⟨W, U, hW, hU, hCoeff⟩ := hD (fun _ => 0) e
    refine ⟨W, U, ?_, hEnergy.symm ▸ hU, hCoeff⟩
    intro z s
    simpa only [ite_self, Pi.zero_apply] using hW z s
  choose W Ue hW hUe hCoeff using hModel
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  obtain ⟨U, hU, _, _⟩ :=
    exists_fullDecoupledAmbientReducedInverse_of_gap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hg hGap
  have hSame (e : DipoleUnitDirection) : Ue e = U :=
    fullDecoupledGroundComplement_weakInverse_unique m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hg hGap _ _
      (fun f w => hUe e f w.val) (fun f w => hU f w.val)
  let T := ((fullProductAmbientEmbedding S).comp Q.subtypeL).comp U
  refine ⟨W, T, hW, ?_, ?_⟩
  · apply (ContinuousLinearMap.isPositive_iff_complex T).2
    intro x
    let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (U x).val (U x).val
    have hPair : inner ℂ x (T x) = F :=
      fullDecoupledAmbientReducedInverse_pairing_eq_form m₁ Y₁ m₂ Y₂ S hb₁ hb₂ U
        (fun f w => hU f w.val) x x
    have hConj : star F = F :=
      fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E (U x).val (U x).val
    have hDiag : inner ℂ (T x) x = F := by
      rw [← inner_conj_symm (T x) x, hPair]
      exact hConj
    have hMass := fullDecoupledGroundComplement_massGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hGap
      (U x).val (U x).property
    rw [fullProductFormMass_eq_norm_sq_ambientEmbedding] at hMass
    have hNonneg : 0 ≤ F.re := (mul_nonneg hg.le (sq_nonneg _)).trans hMass
    change ((inner ℂ (T x) x).re : ℂ) = inner ℂ (T x) x ∧ 0 ≤ (inner ℂ (T x) x).re
    rw [hDiag]
    exact ⟨Complex.conj_eq_iff_re.1 hConj, hNonneg⟩
  · intro c e z
    rw [hD.eq_at_zero_centers c e z, hCoeff, hSame,
      assignmentDipoleQuadraticField_of_unit S 0 _ _ u v W hW]
    rfl

theorem laplacian_dipoleDirectionQuadratic_ambient {n : ℕ}
    (A B : Fin 3 → FermionAmbientL2 n) (hA : ∑ i, A i = 0) (x : Spatial) :
    ∑ i, fderiv ℝ (fderiv ℝ (dipoleDirectionQuadratic A B)) x (dipoleDirectionAxis i)
      (dipoleDirectionAxis i) = 0 := by
  letI : InnerProductSpace ℝ (FermionAmbientL2 n) := InnerProductSpace.complexToReal
  exact laplacian_dipoleDirectionQuadratic A B hA x

end Isomerization
