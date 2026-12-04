import Isomerization.GroundQuadrupoleSeparatedTest
import Isomerization.CompressedMomentSeparation

open scoped BigOperators Matrix Matrix.Norms.Elementwise ComplexOrder

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Coordinates" => Fin 3 × Fin 3

private def quadrupoleCoordinateTest (l : Coordinates) : M →ₗ[ℝ] ℝ where
  toFun Q := Q l.1 l.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The nine coordinate compressions of an instantaneous quadrupole observable. -/
def compressedFragmentQuadrupoleCoordinates {k : ℕ} {a : Type*}
    (K : Positions k → M) (u : a → sobolevGraphClosure k) (l : Coordinates) : Matrix a a ℂ :=
  compressedFragmentQuadrupoleTest K (quadrupoleCoordinateTest l) u

set_option maxHeartbeats 1800000 in
/-- Excluding zero from the mixed quadrupole means gives a positive definite physical
quadrupole test. The same test is positive on each mixed mean of these ground states. -/
theorem exists_posDef_fragmentQuadrupoleTest_of_zero_not_mem_mixedMean
    {k : ℕ} {a : Type*} [Fintype a]
    (m : Molecule) (Y : Configuration m) (hk : 0 < k) (hkN : k ≤ m.electrons)
    (u : a → sobolevGraphClosure k) (hu : ∀ i, IsClosedFragmentGroundMinimizer m Y k (u i))
    (K : Positions k → M) (hK : Continuous K) {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ 2)
    (hZero : 0 ∉ convexHull ℝ (pureMomentExpectations (compressedFragmentQuadrupoleCoordinates K u))) :
    ∃ L : M →ₗ[ℝ] ℝ, (compressedFragmentQuadrupoleTest K L u).PosDef ∧
      ∀ Q : M, (fun l : Coordinates => Q l.1 l.2) ∈
        convexHull ℝ (pureMomentExpectations (compressedFragmentQuadrupoleCoordinates K u)) → 0 < L Q := by
  let A := compressedFragmentQuadrupoleCoordinates K u
  have hA (l : Coordinates) : (A l).IsHermitian :=
    compressedFragmentQuadrupoleTest_isHermitian K (quadrupoleCoordinateTest l) u
  obtain ⟨c, hc⟩ := exists_posDef_sum_of_zero_not_mem_convexHull_pureMomentExpectations A hA hZero
  let L := ∑ l, c l • quadrupoleCoordinateTest l
  let f : (Coordinates → ℝ) →ₗ[ℝ] ℝ := ∑ l, c l • LinearMap.proj l
  have hL : (compressedFragmentQuadrupoleTest K L u).PosDef := by
    rw [compressedFragmentQuadrupoleTest_sum m Y hk hkN u hu K hK hC hGrowth c quadrupoleCoordinateTest]
    exact hc
  have hf : ∀ q ∈ pureMomentExpectations A, 0 < f q := by
    rintro _ ⟨x, hx, rfl⟩
    have hNorm : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    have hNonzero : WithLp.ofLp x ≠ 0 := by
      intro h
      have hX : x = 0 := by simpa using congrArg (WithLp.toLp 2) h
      simp [hX] at hNorm
    have hp := hc.re_dotProduct_pos hNonzero
    change 0 < (star (WithLp.ofLp x) ⬝ᵥ ((∑ l, c l • A l) *ᵥ WithLp.ofLp x)).re at hp
    simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      Complex.re_sum, Complex.smul_re, compressedMomentExpectation, f,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply] using hp
  have hMixed := convexHull_min hf (convex_halfSpace_gt f.isLinear 0)
  refine ⟨L, hL, fun Q hQ => ?_⟩
  have hp : 0 < f (fun l : Coordinates => Q l.1 l.2) := hMixed hQ
  simpa only [f, L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    quadrupoleCoordinateTest, LinearMap.coe_mk, AddHom.coe_mk] using hp

end Isomerization
