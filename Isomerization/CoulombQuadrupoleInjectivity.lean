import Isomerization.CoulombQuadrupoleAngular

open scoped Matrix BigOperators InnerProductSpace

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

private def axialMoment : M :=
  spatialOuter thirdAxis.val thirdAxis.val - (1 / 3 : ℝ) • 1

private theorem thirdAxis_coordinate (i : Fin 3) :
    WithLp.ofLp thirdAxis.val i = if i = 2 then 1 else 0 := by
  change WithLp.ofLp (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) i = _
  rw [EuclideanSpace.ofLp_single, Pi.single_apply]

private theorem thirdAxis_norm : ‖thirdAxis.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property

private def axialTurn (i : Fin 4) : SpatialSO3 :=
  ![1, planeRotation 0 1 (by decide) (Real.pi / 2),
    planeRotation 0 1 (by decide) Real.pi, planeRotation 0 1 (by decide) (-(Real.pi / 2))] i

private def conjugate (U : SpatialSO3) (Q : M) : M := U.val * Q * U.valᵀ

private theorem conjugate_mul (U V : SpatialSO3) (Q : M) :
    conjugate (U * V) Q = conjugate U (conjugate V Q) := by
  change (U.val * V.val) * Q * (U.val * V.val)ᵀ = U.val * (V.val * Q * V.valᵀ) * U.valᵀ
  simp only [Matrix.transpose_mul, mul_assoc]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
/-- Four quarter turns project a symmetric trace-free matrix onto the laboratory axis. -/
private theorem axialTurn_sum (Q : M) (hQ : Qᵀ = Q) (hTrace : Q.trace = 0) :
    (∑ i : Fin 4, conjugate (axialTurn i) Q) = (6 * Q 2 2) • axialMoment := by
  have h01 : Q 1 0 = Q 0 1 := congrFun (congrFun hQ 0) 1
  have hT : Q 0 0 + Q 1 1 + Q 2 2 = 0 := by
    simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hTrace
  have h0 : conjugate (axialTurn 0) Q = Q := by
    change (1 : M) * Q * (1 : M)ᵀ = _
    simp
  have h1 : (axialTurn 1).val = planeMatrix 0 1 (Real.pi / 2) := rfl
  have h2 : (axialTurn 2).val = planeMatrix 0 1 Real.pi := rfl
  have h3 : (axialTurn 3).val = planeMatrix 0 1 (-(Real.pi / 2)) := rfl
  rw [Fin.sum_univ_four, h0]
  simp only [conjugate, h1, h2, h3]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, axialMoment,
    spatialOuter, Matrix.vecMulVec_apply, thirdAxis_coordinate]
  have hFin (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hFin i with rfl | rfl | rfl <;>
    rcases hFin j with rfl | rfl | rfl <;>
    norm_num [planeMatrix, Matrix.one_apply, Fin.ext_iff] <;>
    linarith only [h01, hT]

set_option maxHeartbeats 3000000 in
/-- The axial scalar is evaluated with a unit neutral charge triple. -/
private theorem coulombQuadrupoleBilinear_axial :
    coulombQuadrupoleBilinear thirdAxis.val axialMoment axialMoment = 6 := by
  let e := thirdAxis.val
  let q : Fin 3 → ℝ := ![1 / 2, 1 / 2, -1]
  let x : Fin 3 → Spatial := ![e, -e, 0]
  have hq0 : q 0 = 1 / 2 := rfl
  have hq1 : q 1 = 1 / 2 := rfl
  have hq2 : q 2 = -1 := rfl
  have hx0 : x 0 = e := rfl
  have hx1 : x 1 = -e := rfl
  have hx2 : x 2 = 0 := rfl
  have hq : ∑ i, q i = 0 := by
    norm_num [Fin.sum_univ_three, hq0, hq1, hq2]
  have hd : chargeDipole q x = 0 := by
    simp [chargeDipole, Fin.sum_univ_three, hq0, hq1, hq2, hx0, hx1, hx2]
  have hP : chargeQuadrupoleTensor q x = axialMoment := by
    have hOuter : spatialOuter (-e) (-e) = spatialOuter e e := by
      ext i j
      simp [spatialOuter, Matrix.vecMulVec_apply]
    have hZero : spatialOuter (0 : Spatial) 0 = 0 := by
      ext i j
      simp [spatialOuter, Matrix.vecMulVec_apply]
    unfold chargeQuadrupoleTensor
    rw [show (∑ j, q j • spatialOuter (x j) (x j)) = spatialOuter e e from by
      simp only [Fin.sum_univ_three, hq0, hq1, hq2, hx0, hx1, hx2, hOuter, hZero,
        smul_zero, add_zero, ← add_smul]
      norm_num]
    simp [axialMoment, e, real_inner_self_eq_norm_sq]
  rw [← hP, ← chargeCrossSum_quartic_eq_quadrupoleBilinear q q x x e thirdAxis_norm hq hq hd hd,
    chargeCrossSum_quartic_of_neutral_of_zero_dipoles q q x x e hq hq hd hd]
  norm_num [chargeCrossSum, coulombQuadrupolePairKernel, Fin.sum_univ_three,
    hq0, hq1, hq2, hx0, hx1, hx2, e, real_inner_self_eq_norm_sq, thirdAxis_norm]

set_option maxHeartbeats 1200000 in
private theorem axial_component_joint_zero {κ : Type*} [Fintype κ] (A B : κ → M)
    (hA : ∀ l, (A l)ᵀ = A l) (hTraceA : ∀ l, (A l).trace = 0)
    (hB : ∀ l, (B l)ᵀ = B l) (hTraceB : ∀ l, (B l).trace = 0)
    (h : ∀ p, jointQuadrupoleAngular (coulombQuadrupoleBilinear thirdAxis.val) A B p = 0)
    (U V : SpatialSO3) :
    ∑ l, conjugate U (A l) 2 2 * conjugate V (B l) 2 2 = 0 := by
  let F := coulombQuadrupoleBilinear thirdAxis.val
  have hAvg (Q : M) (hQ : Qᵀ = Q) (hTrace : Q.trace = 0) (W : SpatialSO3) :
      (∑ i : Fin 4, conjugate (axialTurn i * W) Q) = (6 * conjugate W Q 2 2) • axialMoment := by
    simp only [conjugate_mul]
    apply axialTurn_sum
    · exact transpose_orbit Q hQ W
    · exact (trace_orbit_tensor Q W).trans hTrace
  have hPoint (i j : Fin 4) :
      (∑ l, F (conjugate (axialTurn i * U) (A l)) (conjugate (axialTurn j * V) (B l))) = 0 :=
    h (axialTurn i * U, axialTurn j * V)
  have hh : (∑ l, F (∑ i : Fin 4, conjugate (axialTurn i * U) (A l))
        (∑ j : Fin 4, conjugate (axialTurn j * V) (B l))) = 0 := by
    calc
      _ = ∑ l, ∑ i : Fin 4, ∑ j : Fin 4,
          F (conjugate (axialTurn i * U) (A l)) (conjugate (axialTurn j * V) (B l)) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [map_sum F, ContinuousLinearMap.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_sum]
      _ = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => hPoint i j
  have hFactor : (∑ l, F (∑ i : Fin 4, conjugate (axialTurn i * U) (A l))
        (∑ j : Fin 4, conjugate (axialTurn j * V) (B l))) =
      216 * ∑ l, conjugate U (A l) 2 2 * conjugate V (B l) 2 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [hAvg (A l) (hA l) (hTraceA l), hAvg (B l) (hB l) (hTraceB l)]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, F,
      coulombQuadrupoleBilinear_axial]
    ring
  rw [hFactor] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

private def quadraticValue (Q : M) (x : Spatial) : ℝ :=
  WithLp.ofLp x ⬝ᵥ (Q *ᵥ WithLp.ofLp x)

private theorem quadraticValue_axis_inv (Q : M) (U : SpatialSO3) :
    quadraticValue Q (axis thirdAxis U⁻¹).val = conjugate U Q 2 2 := by
  have hRow (i : Fin 3) : WithLp.ofLp (axis thirdAxis U⁻¹).val i = U.val 2 i := by
    change WithLp.ofLp ((U.valᵀ).toEuclideanLin (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) i = _
    rw [Matrix.ofLp_toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single_one]
    rfl
  have hRow' : WithLp.ofLp (axis thirdAxis U⁻¹).val = U.val 2 := funext hRow
  simp only [quadraticValue, conjugate, hRow', Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private theorem quadraticValue_sum_smul {κ : Type*} [Fintype κ] (A : κ → M) (c : κ → ℝ)
    (x : Spatial) :
    quadraticValue (∑ l, c l • A l) x = ∑ l, c l * quadraticValue (A l) x := by
  simp only [quadraticValue, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

private theorem eq_zero_of_unit_quadraticValue_zero (Q : M) (hSymm : Qᵀ = Q)
    (h : ∀ x : UnitSpatialSphere, quadraticValue Q x.val = 0) : Q = 0 := by
  have hAll (x : Spatial) : quadraticValue Q x = 0 := by
    by_cases hx : x = 0
    · simp [hx, quadraticValue]
    have hNormNe : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hUnit : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hNormNe]
    let y : UnitSpatialSphere := ⟨‖x‖⁻¹ • x, by
      simpa only [Metric.mem_sphere, dist_zero_right] using hUnit⟩
    have hZero := h y
    change WithLp.ofLp (‖x‖⁻¹ • x) ⬝ᵥ (Q *ᵥ WithLp.ofLp (‖x‖⁻¹ • x)) = 0 at hZero
    rw [show WithLp.ofLp (‖x‖⁻¹ • x) = ‖x‖⁻¹ • WithLp.ofLp x from rfl,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct] at hZero
    simp only [smul_eq_mul] at hZero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hZero).resolve_left (inv_ne_zero hNormNe))).resolve_left
      (inv_ne_zero hNormNe)
  have hDiag (i : Fin 3) : Q i i = 0 := by
    simpa only [quadraticValue, EuclideanSpace.ofLp_single, Matrix.mulVec_single_one,
      single_dotProduct, one_mul] using hAll (EuclideanSpace.single i (1 : ℝ))
  ext i j
  have hPolar := hAll (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ))
  have hVec : WithLp.ofLp (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)) =
      Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) := by
    change WithLp.ofLp (EuclideanSpace.single i (1 : ℝ)) +
      WithLp.ofLp (EuclideanSpace.single j (1 : ℝ)) = _
    simp only [EuclideanSpace.ofLp_single]
  have hEntry : Q j i = Q i j := congrFun (congrFun hSymm i) j
  simp only [quadraticValue, hVec, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    Matrix.mulVec_single_one, single_dotProduct, one_mul] at hPolar
  change Q i i + Q j i + (Q i j + Q j j) = 0 at hPolar
  rw [Matrix.zero_apply]
  linarith only [hDiag i, hDiag j, hEntry, hPolar]

/-- The actual laboratory Coulomb coefficient detects the joint tensor:
if it vanishes on all independent rotations, every separated linear test
of the underlying quadrupole moments vanishes. -/
theorem jointQuadrupoleLinearTests_zero_of_angular_zero {κ : Type*} [Fintype κ]
    (A B : κ → M) (hA : ∀ l, (A l)ᵀ = A l) (hTraceA : ∀ l, (A l).trace = 0)
    (hB : ∀ l, (B l)ᵀ = B l) (hTraceB : ∀ l, (B l).trace = 0)
    (h : ∀ p, jointQuadrupoleAngular (coulombQuadrupoleBilinear thirdAxis.val) A B p = 0)
    (f g : M →ₗ[ℝ] ℝ) :
    ∑ l, f (A l) * g (B l) = 0 := by
  have hDirections (x y : UnitSpatialSphere) :
      (∑ l, quadraticValue (A l) x.val * quadraticValue (B l) y.val) = 0 := by
    obtain ⟨U, hU⟩ := axis_surjective thirdAxis x
    obtain ⟨V, hV⟩ := axis_surjective thirdAxis y
    have hAxis (Q : M) (W : SpatialSO3) :
        quadraticValue Q (axis thirdAxis W).val = conjugate W⁻¹ Q 2 2 := by
      simpa only [inv_inv] using quadraticValue_axis_inv Q W⁻¹
    rw [← hU, ← hV]
    simpa only [hAxis] using axial_component_joint_zero A B hA hTraceA hB hTraceB h U⁻¹ V⁻¹
  have hLeft (y : UnitSpatialSphere) : (∑ l, quadraticValue (B l) y.val • A l) = 0 := by
    apply eq_zero_of_unit_quadraticValue_zero
    · simp only [Matrix.transpose_sum, Matrix.transpose_smul, hA]
    · intro x
      simpa only [quadraticValue_sum_smul, mul_comm] using hDirections x y
  have hRight : (∑ l, f (A l) • B l) = 0 := by
    apply eq_zero_of_unit_quadraticValue_zero
    · simp only [Matrix.transpose_sum, Matrix.transpose_smul, hB]
    · intro y
      rw [quadraticValue_sum_smul]
      have hy := congrArg f (hLeft y)
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, mul_comm] using hy
  have hg := congrArg g hRight
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using hg

/-- A nonzero separated linear test gives a nonzero actual angular coefficient. -/
theorem jointQuadrupoleAngular_nonzero_of_linearTest {κ : Type*} [Fintype κ]
    (A B : κ → M) (hA : ∀ l, (A l)ᵀ = A l) (hTraceA : ∀ l, (A l).trace = 0)
    (hB : ∀ l, (B l)ᵀ = B l) (hTraceB : ∀ l, (B l).trace = 0)
    (f g : M →ₗ[ℝ] ℝ) (hTest : (∑ l, f (A l) * g (B l)) ≠ 0) :
    ∃ p, jointQuadrupoleAngular (coulombQuadrupoleBilinear thirdAxis.val) A B p ≠ 0 := by
  by_contra! h
  exact hTest (jointQuadrupoleLinearTests_zero_of_angular_zero A B hA hTraceA hB hTraceB h f g)

/-- Positive values of a common separated test exclude negative proportionality
of the two full angular functions. -/
theorem jointQuadrupoleAngular_not_negative_proportional
    {κ η : Type*} [Fintype κ] [Fintype η]
    (A B : κ → M) (C D : η → M)
    (hA : ∀ l, (A l)ᵀ = A l) (hTraceA : ∀ l, (A l).trace = 0)
    (hB : ∀ l, (B l)ᵀ = B l) (hTraceB : ∀ l, (B l).trace = 0)
    (hC : ∀ l, (C l)ᵀ = C l) (hTraceC : ∀ l, (C l).trace = 0)
    (hD : ∀ l, (D l)ᵀ = D l) (hTraceD : ∀ l, (D l).trace = 0)
    (f g : M →ₗ[ℝ] ℝ)
    (hTest : 0 < ∑ l, f (A l) * g (B l))
    (hReference : 0 < ∑ l, f (C l) * g (D l))
    (c : ℝ) (hc : 0 < c) :
    ¬ ∀ p, jointQuadrupoleAngular (coulombQuadrupoleBilinear thirdAxis.val) A B p =
      -c * jointQuadrupoleAngular (coulombQuadrupoleBilinear thirdAxis.val) C D p := by
  intro h
  let W : κ ⊕ η → M := Sum.elim A (fun l => c • C l)
  let Z : κ ⊕ η → M := Sum.elim B D
  let F := coulombQuadrupoleBilinear thirdAxis.val
  have hSymW (l : κ ⊕ η) : (W l)ᵀ = W l := by cases l <;> simp [W, hA, hC]
  have hTrW (l : κ ⊕ η) : (W l).trace = 0 := by cases l <;> simp [W, hTraceA, hTraceC]
  have hSymZ (l : κ ⊕ η) : (Z l)ᵀ = Z l := by cases l <;> simp [Z, hB, hD]
  have hTrZ (l : κ ⊕ η) : (Z l).trace = 0 := by cases l <;> simp [Z, hTraceB, hTraceD]
  have hZero (p : SpatialSO3 × SpatialSO3) : jointQuadrupoleAngular F W Z p = 0 := by
    have hp := h p
    change (∑ l, F (p.1.val * A l * p.1.valᵀ) (p.2.val * B l * p.2.valᵀ)) =
      -c * ∑ l, F (p.1.val * C l * p.1.valᵀ) (p.2.val * D l * p.2.valᵀ) at hp
    unfold jointQuadrupoleAngular
    rw [Fintype.sum_sum_type]
    change (∑ l, F (conjugate p.1 (A l)) (conjugate p.2 (B l))) +
        (∑ l, F (conjugate p.1 (c • C l)) (conjugate p.2 (D l))) = 0
    simp only [conjugate, Matrix.mul_smul, Matrix.smul_mul, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hp]
    ring
  have hSum := jointQuadrupoleLinearTests_zero_of_angular_zero W Z hSymW hTrW hSymZ hTrZ hZero f g
  rw [Fintype.sum_sum_type] at hSum
  change (∑ l, f (A l) * g (B l)) + (∑ l, f (c • C l) * g (D l)) = 0 at hSum
  simp only [map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hSum
  exact (add_pos hTest (mul_pos hc hReference)).ne' hSum

end Isomerization.SpatialSO3
