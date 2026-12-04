import Isomerization.AngularNodalHaar
import Isomerization.AngularRatioConstancy
import Isomerization.SpatialSO3Topology
import Isomerization.CoulombQuadrupoleInjectivity
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.Elementwise BigOperators

noncomputable section
namespace Isomerization.SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

local instance : IsTopologicalGroup SpatialSO3 where
  continuous_mul := continuous_multiplication
  continuous_inv := continuous_inverse

local instance : MeasurableSpace SpatialSO3 := borel SpatialSO3
local instance : BorelSpace SpatialSO3 := ⟨rfl⟩

/-- Same-degree angular comparison on a negative component of the actual
two-frame quadrupole coefficient. If the reference never becomes negative
in this component, it is globally a negative multiple of the coefficient. -/
theorem negativeProportional_of_no_common_negative_jointQuadrupole
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M) (D E : κ → M)
    (hA : ∀ i, (A i)ᵀ = A i) (hTA : ∀ i, (A i).trace = 0)
    (hB : ∀ i, (B i)ᵀ = B i) (hTB : ∀ i, (B i).trace = 0)
    (hD : ∀ i, (D i)ᵀ = D i) (hTD : ∀ i, (D i).trace = 0)
    (hE : ∀ i, (E i)ᵀ = E i) (hTE : ∀ i, (E i).trace = 0)
    (a : Frames) (ha : jointQuadrupoleAngular F A B a < 0)
    (hRef : ∃ W, jointQuadrupoleAngular F D E W ≠ 0)
    (hNo : ∀ W ∈ pathComponentIn {x | jointQuadrupoleAngular F A B x < 0} a,
      0 ≤ jointQuadrupoleAngular F D E W) :
    ∃ c : ℝ, c < 0 ∧ ∀ W, jointQuadrupoleAngular F A B W = c * jointQuadrupoleAngular F D E W := by
  let H := jointQuadrupoleAngular F A B
  let u := jointQuadrupoleAngular (-F) A B
  let p := jointQuadrupoleAngular F D E
  have hNeg (x : Frames) : u x = -H x := by
    simp [u, H, jointQuadrupoleAngular, ContinuousLinearMap.neg_apply, Finset.sum_neg_distrib]
  let s := pathComponentIn {x | 0 < u x} a
  have hSet : {x | 0 < u x} = {x | H x < 0} := by
    ext x
    simp only [mem_setOf_eq, hNeg, neg_pos]
  let hu := jointQuadrupoleAngular_flowEigenfunction (-F) A B hA hTA hB hTB
  let hp := jointQuadrupoleAngular_flowEigenfunction F D E hD hTD hE hTE
  have hs : IsOpen s := (isOpen_lt continuous_const hu.continuous_f).pathComponentIn a
  have hau : 0 < u a := by rw [hNeg]; exact neg_pos.mpr ha
  have has : a ∈ s := mem_pathComponentIn_self hau
  have hPos : ∀ x ∈ s, 0 < p x :=
    jointQuadrupoleAngular_pos_of_nonneg_on_open F D E hD hTD hE hTE hRef hs
      (fun x hx => hNo x (by change x ∈ pathComponentIn {x | H x < 0} a; rwa [← hSet]))
  let ν : Measure Frames := Measure.haar
  have hComp := haar_nodal_eigenvalueComparison ν quadrupoleAngularFlow quadrupoleAngularWeight
    quadrupoleAngularWeight_pos continuous_quadrupoleAngularFlow quadrupoleAngularFlow_zero
    quadrupoleAngularFlow_add hu hp a hau hPos
  obtain ⟨Hₘ, hHₘ, hH⟩ := jointQuadrupoleAngular_has_analytic_extension F A B
  obtain ⟨Pₘ, hPₘ, hP⟩ := jointQuadrupoleAngular_has_analytic_extension F D E
  have hArc : ∀ᵐ (W : Frames) ∂ν.restrict s, ∀ i : Fin 3,
      HasDerivAt (fun t =>
        Hₘ ((coordinatePlaneRotation i t * W.1).val, W.2.val) /
          Pₘ ((coordinatePlaneRotation i t * W.1).val, W.2.val)) 0 0 ∧
      HasDerivAt (fun t =>
        Hₘ (W.1.val, (coordinatePlaneRotation i t * W.2).val) /
          Pₘ (W.1.val, (coordinatePlaneRotation i t * W.2).val)) 0 0 := by
    filter_upwards [ae_restrict_mem hs.measurableSet, hComp.2 rfl] with W hW hDir i
    have hRatio (k : QuadrupoleAngularDirection) :
        HasDerivAt (fun t => H (quadrupoleAngularFlow k t * W) /
          p (quadrupoleAngularFlow k t * W)) 0 0 := by
      have hpw := (hPos W hW).ne'
      have hU := hu.first k W
      have hP' := hp.first k W
      have hQuot := hU.div hP' (by simpa only [quadrupoleAngularFlow_zero, one_mul] using hpw)
      have hShift : (hu.d₁ k W * p W - u W * hp.d₁ k W) / p W ^ 2 = 0 := by
        calc
          _ = (1 / p W) * hu.d₁ k W - (u W / p W ^ 2) * hp.d₁ k W := by
            field_simp [hpw]
          _ = 0 := hDir k
      have hZero : HasDerivAt (fun t => u (quadrupoleAngularFlow k t * W) /
          p (quadrupoleAngularFlow k t * W)) 0 0 := by
        simp only [quadrupoleAngularFlow_zero, one_mul] at hQuot
        change HasDerivAt (fun t => u (quadrupoleAngularFlow k t * W) /
          p (quadrupoleAngularFlow k t * W))
          ((hu.d₁ k W * p W - u W * hp.d₁ k W) / p W ^ 2) 0 at hQuot
        rwa [hShift] at hQuot
      have hH_neg (x : Frames) : H x = -u x := by simp only [hNeg, neg_neg]
      simpa only [hH_neg, neg_div, neg_zero] using hZero.neg
    rcases W with ⟨U, V⟩
    constructor
    · simpa only [quadrupoleAngularFlow, Bool.false_eq_true, if_false,
        quadrupoleAverageRotation_coordinate, Prod.mk_mul_mk, one_mul, H, p, hH, hP]
        using hRatio (false, Sum.inl i, true)
    · simpa only [quadrupoleAngularFlow, if_true,
        quadrupoleAverageRotation_coordinate, Prod.mk_mul_mk, one_mul, H, p, hH, hP]
        using hRatio (true, Sum.inl i, true)
  obtain ⟨c, hc, hEq⟩ := negativeProportional_on_frames_of_angular_quotient_deriv_ae
    ν hs Hₘ Pₘ hHₘ hPₘ a has (by rw [← hH a]; exact ha)
    (fun x hx => by rw [← hP x]; exact hPos x hx) hArc
  exact ⟨c, hc, fun W => by rw [hH, hP]; exact hEq W⟩

/-- The common negative point lies in the same negative path component of
the initial coefficient. -/
theorem exists_bothNegative_on_component_jointQuadrupole
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : M →L[ℝ] M →L[ℝ] ℝ) (A B : ι → M) (D E : κ → M)
    (hA : ∀ i, (A i)ᵀ = A i) (hTA : ∀ i, (A i).trace = 0)
    (hB : ∀ i, (B i)ᵀ = B i) (hTB : ∀ i, (B i).trace = 0)
    (hD : ∀ i, (D i)ᵀ = D i) (hTD : ∀ i, (D i).trace = 0)
    (hE : ∀ i, (E i)ᵀ = E i) (hTE : ∀ i, (E i).trace = 0)
    (a : Frames) (ha : jointQuadrupoleAngular F A B a < 0)
    (hRef : ∃ W, jointQuadrupoleAngular F D E W ≠ 0)
    (hNot : ¬ ∃ c : ℝ, c < 0 ∧ ∀ W, jointQuadrupoleAngular F A B W = c * jointQuadrupoleAngular F D E W) :
    ∃ W, JoinedIn {x | jointQuadrupoleAngular F A B x < 0} a W ∧
      jointQuadrupoleAngular F D E W < 0 := by
  by_contra! h
  exact hNot (negativeProportional_of_no_common_negative_jointQuadrupole F A B D E
    hA hTA hB hTB hD hTD hE hTE a ha hRef h)

/-- At the fixed laboratory axis, positive values of a common separated
linear test guarantee a common negative point on the initial path
component. The positivity tests use the body tensors before rotation. -/
theorem exists_bothNegative_on_component_of_common_positiveTests
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : ι → M) (D E : κ → M)
    (hA : ∀ i, (A i)ᵀ = A i) (hTA : ∀ i, (A i).trace = 0)
    (hB : ∀ i, (B i)ᵀ = B i) (hTB : ∀ i, (B i).trace = 0)
    (hD : ∀ i, (D i)ᵀ = D i) (hTD : ∀ i, (D i).trace = 0)
    (hE : ∀ i, (E i)ᵀ = E i) (hTE : ∀ i, (E i).trace = 0)
    (f g : M →ₗ[ℝ] ℝ)
    (hTest : 0 < ∑ i, f (A i) * g (B i))
    (hRefTest : 0 < ∑ i, f (D i) * g (E i)) (a : Frames) :
    let F := coulombQuadrupoleBilinear thirdAxis.val
    jointQuadrupoleAngular F A B a < 0 →
      ∃ W, JoinedIn {x | jointQuadrupoleAngular F A B x < 0} a W ∧
        jointQuadrupoleAngular F D E W < 0 := by
  intro F ha
  have hRef := jointQuadrupoleAngular_nonzero_of_linearTest D E hD hTD hE hTE f g hRefTest.ne'
  refine exists_bothNegative_on_component_jointQuadrupole F A B D E hA hTA hB hTB hD hTD hE hTE
    a ha hRef ?_
  rintro ⟨c, hc, hEq⟩
  apply jointQuadrupoleAngular_not_negative_proportional A B D E hA hTA hB hTB hD hTD hE hTE
    f g hTest hRefTest (-c) (neg_pos.mpr hc)
  simpa only [neg_neg] using hEq

/-- A smaller angular eigenvalue forces overlap with the negative region
of a quadrupole reference on the same path component. -/
theorem exists_referenceNegative_of_lt_angularEigenvalue
    {κ : Type*} [Fintype κ]
    (F : M →L[ℝ] M →L[ℝ] ℝ) (D E : κ → M)
    (hD : ∀ i, (D i)ᵀ = D i) (hTD : ∀ i, (D i).trace = 0)
    (hE : ∀ i, (E i)ᵀ = E i) (hTE : ∀ i, (E i).trace = 0)
    {u : Frames → ℝ} {eigenvalue : ℝ}
    (hu : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue u)
    (hOrder : eigenvalue < 4) (a : Frames) (ha : 0 < u a)
    (hRef : ∃ W, jointQuadrupoleAngular F D E W ≠ 0) :
    ∃ W, JoinedIn {x | 0 < u x} a W ∧ jointQuadrupoleAngular F D E W < 0 := by
  by_contra! hNo
  let hp := jointQuadrupoleAngular_flowEigenfunction F D E hD hTD hE hTE
  have hPos := jointQuadrupoleAngular_pos_of_nonneg_on_open F D E hD hTD hE hTE hRef
    ((isOpen_lt continuous_const hu.continuous_f).pathComponentIn a) hNo
  let ν : Measure Frames := Measure.haar
  exact (not_le_of_gt hOrder) (haar_nodal_eigenvalueComparison ν quadrupoleAngularFlow
    quadrupoleAngularWeight quadrupoleAngularWeight_pos continuous_quadrupoleAngularFlow
    quadrupoleAngularFlow_zero quadrupoleAngularFlow_add hu hp a ha hPos).1

end Isomerization.SpatialSO3
