import Isomerization.ComplexNullCone
import Isomerization.CoulombFarFieldPolynomial
import Isomerization.NeutralChargeMultipoles
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial
open scoped BigOperators InnerProductSpace Kronecker

noncomputable section
namespace Isomerization

/-- The axial component with the real displacement and complex direction paired bilinearly. -/
def complexCoulombAxial (z : Fin 3 → ℂ) (w : Spatial) : ℂ :=
  ∑ i, z i * (w i : ℂ)

private def coulombAxialPolynomial (w : Spatial) : MvPolynomial (Fin 3) ℂ :=
  ∑ i, X i * C (w i : ℂ)

private def coulombDirectionNormSq : MvPolynomial (Fin 3) ℂ := ∑ i : Fin 3, X i ^ 2

/-- Homogenization in the direction of all six physical Coulomb coefficients. -/
def coulombDirectionPolynomial (w : Spatial) : Fin 6 → MvPolynomial (Fin 3) ℂ :=
  let A := coulombAxialPolynomial w
  let Q := C ((‖w‖ ^ 2 : ℝ) : ℂ) * coulombDirectionNormSq
  ![1, -A, C (3 / 2) * A ^ 2 + C (-1 / 2) * Q,
    C (-5 / 2) * A ^ 3 + C (3 / 2) * (A * Q),
    C (35 / 8) * A ^ 4 + C (-30 / 8) * (A ^ 2 * Q) + C (3 / 8) * Q ^ 2,
    C (-63 / 8) * A ^ 5 + C (70 / 8) * (A ^ 3 * Q) + C (-15 / 8) * (A * Q ^ 2)]

/-- The coefficients of the powers of the axial component on the null cone. -/
def coulombNullConeFactor : Fin 6 → ℂ := ![1, -1, 3 / 2, -5 / 2, 35 / 8, -63 / 8]

theorem coulombNullConeFactor_ne_zero (k : Fin 6) : coulombNullConeFactor k ≠ 0 := by
  fin_cases k <;> norm_num [coulombNullConeFactor]

private theorem eval_coulombAxialPolynomial (w : Spatial) (z : Fin 3 → ℂ) :
    (coulombAxialPolynomial w).eval z = complexCoulombAxial z w := by
  simp only [coulombAxialPolynomial, complexCoulombAxial, map_sum, map_mul, eval_X, eval_C]

private theorem eval_coulombDirectionNormSq (z : Fin 3 → ℂ) :
    coulombDirectionNormSq.eval z = ∑ i, z i ^ 2 := by
  simp only [coulombDirectionNormSq, map_sum, map_pow, eval_X]

/-- On real unit directions the homogenization recovers the actual inverse-distance coefficient. -/
theorem eval_coulombDirectionPolynomial_of_unit (e w : Spatial) (he : ‖e‖ = 1) (k : Fin 6) :
    (coulombDirectionPolynomial w k).eval (fun i => (e i : ℂ)) = (coulombMultipoleCoeff e w k : ℂ) := by
  have hAx : (coulombAxialPolynomial w).eval (fun i => (e i : ℂ)) = (⟪e, w⟫_ℝ : ℂ) := by
    rw [eval_coulombAxialPolynomial, complexCoulombAxial]
    have hInner : (∑ i, e i * w i) = ⟪e, w⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact_mod_cast hInner
  have hNorm : coulombDirectionNormSq.eval (fun i => (e i : ℂ)) = 1 := by
    rw [eval_coulombDirectionNormSq]
    have hReal : (∑ i, e i ^ 2) = 1 := by
      simpa only [← EuclideanSpace.norm_sq_eq, he, one_pow, Real.norm_eq_abs, sq_abs] using
        (show (∑ i, ‖e i‖ ^ 2) = 1 by rw [← EuclideanSpace.norm_sq_eq, he, one_pow])
    exact_mod_cast hReal
  fin_cases k <;>
    simp [coulombDirectionPolynomial, coulombMultipoleCoeff, coulombHomogeneousCoeff, hAx, hNorm] <;>
    ring

/-- On the complex null cone the lower direction-norm terms vanish exactly. -/
theorem eval_coulombDirectionPolynomial_of_complexNullCone (w : Spatial) (k : Fin 6)
    (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
    (coulombDirectionPolynomial w k).eval z = coulombNullConeFactor k * complexCoulombAxial z w ^ k.val := by
  have hNorm : coulombDirectionNormSq.eval z = 0 := (eval_coulombDirectionNormSq z).trans hz
  fin_cases k <;> simp [coulombDirectionPolynomial, coulombNullConeFactor, hNorm, eval_coulombAxialPolynomial]

/-- The coefficient of inverse separation order `k + 1` has homogeneous direction degree `k`. -/
theorem coulombDirectionPolynomial_isHomogeneous (w : Spatial) (k : Fin 6) :
    (coulombDirectionPolynomial w k).IsHomogeneous k.val := by
  let A := coulombAxialPolynomial w
  let Q := C ((‖w‖ ^ 2 : ℝ) : ℂ) * coulombDirectionNormSq
  have hA : A.IsHomogeneous 1 := by
    exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℂ i).mul (isHomogeneous_C _ _)
  have hS : coulombDirectionNormSq.IsHomogeneous 2 := by
    exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2
  have hQ : Q.IsHomogeneous 2 := hS.C_mul _
  fin_cases k
  · exact isHomogeneous_one (Fin 3) ℂ
  · exact hA.neg
  · exact ((hA.pow 2).C_mul _).add (hQ.C_mul _)
  · exact ((hA.pow 3).C_mul _).add ((hA.mul hQ).C_mul _)
  · exact (((hA.pow 4).C_mul _).add (((hA.pow 2).mul hQ).C_mul _)).add ((hQ.pow 2).C_mul _)
  · exact (((hA.pow 5).C_mul _).add (((hA.pow 3).mul hQ).C_mul _)).add ((hA.mul (hQ.pow 2)).C_mul _)

/-- The physical direction polynomial of a pair of finite signed charge lists. -/
def chargeCoulombDirectionPolynomial {a b : Type*} [Fintype a] [Fintype b]
    (q : a → ℝ) (r : b → ℝ) (x : a → Spatial) (y : b → Spatial) (k : Fin 6) :
    MvPolynomial (Fin 3) ℂ :=
  ∑ i, ∑ j, C ((q i * r j : ℝ) : ℂ) * coulombDirectionPolynomial (y j - x i) k

theorem chargeCoulombDirectionPolynomial_isHomogeneous {a b : Type*} [Fintype a] [Fintype b]
    (q : a → ℝ) (r : b → ℝ) (x : a → Spatial) (y : b → Spatial) (k : Fin 6) :
    (chargeCoulombDirectionPolynomial q r x y k).IsHomogeneous k.val :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ =>
    (coulombDirectionPolynomial_isHomogeneous (y j - x i) k).C_mul _

/-- The polynomial agrees with the physical cross kernel on real unit directions. -/
theorem eval_chargeCoulombDirectionPolynomial_of_unit {a b : Type*} [Fintype a] [Fintype b]
    (q : a → ℝ) (r : b → ℝ) (x : a → Spatial) (y : b → Spatial)
    (e : Spatial) (he : ‖e‖ = 1) (k : Fin 6) :
    (chargeCoulombDirectionPolynomial q r x y k).eval (fun i => (e i : ℂ)) =
      (chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) k) : ℂ) := by
  simp only [chargeCoulombDirectionPolynomial, chargeCrossSum, map_sum, map_mul, eval_C,
    eval_coulombDirectionPolynomial_of_unit e _ he, Complex.ofReal_sum, Complex.ofReal_mul]

/-- The axial complex charge moment, with degree zero equal to total charge. -/
def complexCoulombChargeMoment {a : Type*} [Fintype a]
    (z : Fin 3 → ℂ) (q : a → ℝ) (x : a → Spatial) (n : ℕ) : ℂ :=
  ∑ i, (q i : ℂ) * complexCoulombAxial z (x i) ^ n

private theorem complexCoulombAxial_sub (z : Fin 3 → ℂ) (y x : Spatial) :
    complexCoulombAxial z (y - x) = complexCoulombAxial z y - complexCoulombAxial z x := by
  simp only [complexCoulombAxial, PiLp.sub_apply, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]

private theorem sum_weighted_axial_sub_pow {a b : Type*} [Fintype a] [Fintype b]
    (q : a → ℂ) (r : b → ℂ) (x : a → ℂ) (y : b → ℂ) (n : ℕ) :
    (∑ i, ∑ j, q i * r j * (y j - x i) ^ n) =
      ∑ p ∈ Finset.range (n + 1), ((-1 : ℂ) ^ p * (n.choose p : ℂ)) *
        (∑ i, q i * x i ^ p) * (∑ j, r j * y j ^ (n - p)) := calc
  _ = ∑ i, ∑ j, ∑ p ∈ Finset.range (n + 1), ((-1 : ℂ) ^ p * (n.choose p : ℂ)) *
        (q i * x i ^ p) * (r j * y j ^ (n - p)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [neg_pow]
    ring
  _ = ∑ p ∈ Finset.range (n + 1), ∑ i, ∑ j, ((-1 : ℂ) ^ p * (n.choose p : ℂ)) *
        (q i * x i ^ p) * (r j * y j ^ (n - p)) := Finset.sum_comm_cycle
  _ = _ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Every Coulomb direction coefficient on the null cone factors into the
binomially weighted products of the two axial charge moments. -/
theorem eval_chargeCoulombDirectionPolynomial_of_complexNullCone {a b : Type*} [Fintype a] [Fintype b]
    (q : a → ℝ) (r : b → ℝ) (x : a → Spatial) (y : b → Spatial) (k : Fin 6)
    (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
    (chargeCoulombDirectionPolynomial q r x y k).eval z =
      coulombNullConeFactor k * ∑ p ∈ Finset.range (k.val + 1),
        ((-1 : ℂ) ^ p * (k.val.choose p : ℂ)) * complexCoulombChargeMoment z q x p *
          complexCoulombChargeMoment z r y (k.val - p) := calc
  _ = coulombNullConeFactor k * ∑ i, ∑ j, (q i : ℂ) * (r j : ℂ) *
      (complexCoulombAxial z (y j) - complexCoulombAxial z (x i)) ^ k.val := by
    simp only [chargeCoulombDirectionPolynomial, map_sum, map_mul, eval_C, Complex.ofReal_mul,
      eval_coulombDirectionPolynomial_of_complexNullCone _ _ _ hz, complexCoulombAxial_sub, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  _ = _ := congrArg _ (sum_weighted_axial_sub_pow _ _ _ _ _)

/-- Neutrality leaves the stated mixed bidegrees at orders three, four and
five in the inverse separation. The signs use displacement `y - x`. -/
theorem eval_neutralChargeCoulombDirection_low_degrees_of_complexNullCone
    {a b : Type*} [Fintype a] [Fintype b]
    (q : a → ℝ) (r : b → ℝ) (x : a → Spatial) (y : b → Spatial)
    (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0) (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
    let A := complexCoulombChargeMoment z q x
    let B := complexCoulombChargeMoment z r y
    (chargeCoulombDirectionPolynomial q r x y 2).eval z = -3 * A 1 * B 1 ∧
      (chargeCoulombDirectionPolynomial q r x y 3).eval z = (15 / 2) * (A 1 * B 2 - A 2 * B 1) ∧
      (chargeCoulombDirectionPolynomial q r x y 4).eval z =
        (105 / 4) * A 2 * B 2 - (35 / 2) * (A 1 * B 3 + A 3 * B 1) := by
  dsimp only
  have hA₀ : complexCoulombChargeMoment z q x 0 = 0 := by
    simp only [complexCoulombChargeMoment, pow_zero, mul_one]
    exact_mod_cast hq
  have hB₀ : complexCoulombChargeMoment z r y 0 = 0 := by
    simp only [complexCoulombChargeMoment, pow_zero, mul_one]
    exact_mod_cast hr
  simp only [eval_chargeCoulombDirectionPolynomial_of_complexNullCone _ _ _ _ _ _ hz,
    show coulombNullConeFactor 2 = 3 / 2 from rfl, show coulombNullConeFactor 3 = -5 / 2 from rfl,
    show coulombNullConeFactor 4 = 35 / 8 from rfl]
  norm_num [Finset.sum_range_succ, Nat.choose, hA₀, hB₀]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Finite axial moments with complex matrix weights. -/
def complexCoulombMatrixMoment {a p : Type*} [Fintype a]
    (z : Fin 3 → ℂ) (W : a → Matrix p p ℂ) (x : a → Spatial) (n : ℕ) : Matrix p p ℂ :=
  ∑ i, complexCoulombAxial z (x i) ^ n • W i

/-- The direction polynomial of a finite kernel with Kronecker matrix weights. -/
def tensorWeightedCoulombDirectionPolynomial {a b p q : Type*} [Fintype a] [Fintype b]
    (W : a → Matrix p p ℂ) (T : b → Matrix q q ℂ) (x : a → Spatial) (y : b → Spatial) (k : Fin 6) :
    Matrix (p × q) (p × q) (MvPolynomial (Fin 3) ℂ) :=
  fun u v => ∑ i, ∑ j, C (W i u.1 v.1 * T j u.2 v.2) * coulombDirectionPolynomial (y j - x i) k

theorem tensorWeightedCoulombDirectionPolynomial_isHomogeneous {a b p q : Type*} [Fintype a] [Fintype b]
    (W : a → Matrix p p ℂ) (T : b → Matrix q q ℂ) (x : a → Spatial) (y : b → Spatial) (k : Fin 6)
    (u v : p × q) : (tensorWeightedCoulombDirectionPolynomial W T x y k u v).IsHomogeneous k.val :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ =>
    (coulombDirectionPolynomial_isHomogeneous (y j - x i) k).C_mul _

/-- Evaluating the polynomial family on a real unit direction gives the
finite matrix-weighted physical Coulomb coefficient. -/
theorem eval_tensorWeightedCoulombDirectionPolynomial_of_unit {a b p q : Type*} [Fintype a] [Fintype b]
    (W : a → Matrix p p ℂ) (T : b → Matrix q q ℂ) (x : a → Spatial) (y : b → Spatial)
    (e : Spatial) (he : ‖e‖ = 1) (k : Fin 6) :
    (tensorWeightedCoulombDirectionPolynomial W T x y k).map (eval (fun i => (e i : ℂ))) =
      ∑ i, ∑ j, (coulombMultipoleCoeff e (y j - x i) k : ℂ) • (W i ⊗ₖ T j) := by
  ext u v
  simp only [tensorWeightedCoulombDirectionPolynomial, Matrix.map_apply, map_sum, map_mul, eval_C,
    eval_coulombDirectionPolynomial_of_unit e _ he, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- On the complex null cone, the finite matrix-weighted coefficient
is a sum of Kronecker products of the two fragment moment matrices. -/
theorem eval_tensorWeightedCoulombDirectionPolynomial_of_complexNullCone
    {a b p q : Type*} [Fintype a] [Fintype b]
    (W : a → Matrix p p ℂ) (T : b → Matrix q q ℂ) (x : a → Spatial) (y : b → Spatial)
    (k : Fin 6) (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
    (tensorWeightedCoulombDirectionPolynomial W T x y k).map (eval z) =
      coulombNullConeFactor k • ∑ d ∈ Finset.range (k.val + 1), ((-1 : ℂ) ^ d * (k.val.choose d : ℂ)) •
        (complexCoulombMatrixMoment z W x d ⊗ₖ complexCoulombMatrixMoment z T y (k.val - d)) := by
  ext u v
  simp only [tensorWeightedCoulombDirectionPolynomial, Matrix.map_apply, map_sum, map_mul, eval_C,
    eval_coulombDirectionPolynomial_of_complexNullCone _ _ _ hz, complexCoulombAxial_sub,
    complexCoulombMatrixMoment, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  have hLeft (d : ℕ) : (∑ i, complexCoulombAxial z (x i) ^ d * W i u.1 v.1) =
      ∑ i, W i u.1 v.1 * complexCoulombAxial z (x i) ^ d :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hRight (d : ℕ) : (∑ j, complexCoulombAxial z (y j) ^ d * T j u.2 v.2) =
      ∑ j, T j u.2 v.2 * complexCoulombAxial z (y j) ^ d :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hLeft, hRight, ← mul_assoc]
  rw [← sum_weighted_axial_sub_pow (fun i => W i u.1 v.1) (fun j => T j u.2 v.2)
    (fun i => complexCoulombAxial z (x i)) (fun j => complexCoulombAxial z (y j)) k.val]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Neutral matrix weights with vanishing compressed dipoles leave the exact
quadrupole tensor product in the fourth coefficient on the null cone. -/
theorem eval_tensorWeightedCoulombDirection_four_of_zero_lower_moments
    {a b p q : Type*} [Fintype a] [Fintype b]
    (W : a → Matrix p p ℂ) (T : b → Matrix q q ℂ) (x : a → Spatial) (y : b → Spatial)
    (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone)
    (hW₀ : complexCoulombMatrixMoment z W x 0 = 0) (hT₀ : complexCoulombMatrixMoment z T y 0 = 0)
    (hW₁ : complexCoulombMatrixMoment z W x 1 = 0) (hT₁ : complexCoulombMatrixMoment z T y 1 = 0) :
    (tensorWeightedCoulombDirectionPolynomial W T x y 4).map (eval z) =
      (105 / 4 : ℂ) • (complexCoulombMatrixMoment z W x 2 ⊗ₖ complexCoulombMatrixMoment z T y 2) := by
  rw [eval_tensorWeightedCoulombDirectionPolynomial_of_complexNullCone _ _ _ _ _ _ hz,
    show coulombNullConeFactor 4 = 35 / 8 from rfl]
  norm_num [Finset.sum_range_succ, Nat.choose, hW₀, hT₀, hW₁, hT₁,
    Matrix.zero_kronecker, Matrix.kronecker_zero, smul_smul]

/-- Subtracting the isotropic trace part of a quadratic moment preserves
its null-cone contraction, also for matrix-valued entries. -/
theorem quadraticMoment_trace_removal_eq_of_complexNullCone {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Fin 3 → Fin 3 → V) (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
    let tracePart := (1 / 3 : ℂ) • ∑ k, A k k
    (∑ i, ∑ j, (z i * z j) • (A i j - if i = j then tracePart else 0)) =
      ∑ i, ∑ j, (z i * z j) • A i j := by
  intro tracePart
  have hTrace : (∑ i, ∑ j, (z i * z j) • (if i = j then tracePart else 0)) = 0 := calc
    _ = ∑ i, z i ^ 2 • tracePart := by
      apply Finset.sum_congr rfl
      intro i _
      simp [smul_ite, pow_two]
    _ = (∑ i, z i ^ 2) • tracePart := by rw [Finset.sum_smul]
    _ = 0 := by rw [show ∑ i, z i ^ 2 = 0 from hz, zero_smul]
  simp only [smul_sub, Finset.sum_sub_distrib, hTrace, sub_zero]

end Isomerization
