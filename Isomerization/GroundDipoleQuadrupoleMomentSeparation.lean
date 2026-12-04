import Isomerization.GroundCapDipoleSeparation
import Isomerization.GroundQuadrupoleMomentSeparation

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "TestIndex" => Fin 3 ⊕ (Fin 3 × Fin 3)

/-- The Cartesian rank-one and rank-two moment matrices of one fragment. -/
def bodyFrameDipoleQuadrupoleGroundCoordinates
    {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k) :
    TestIndex → Matrix a a ℂ :=
  Sum.elim (bodyFrameDipoleCartesianGroundMatrix m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u)
    (compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν side Z) u)

open private quadrupoleCoordinateTest from Isomerization.GroundQuadrupoleMomentSeparation in
set_option maxHeartbeats 3100000 in
/-- Strict separation of zero from the joint mixed dipole and quadrupole
expectations gives a positive definite combined physical moment test. -/
theorem exists_posDef_bodyFrameDipoleQuadrupoleTest_of_no_zero_mixedMoments
    {k : ℕ} {a : Type*} [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (u : a → sobolevGraphClosure k)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (hZero : ¬ ∃ ρ : Matrix a a ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      mixedMomentExpectation (bodyFrameDipoleQuadrupoleGroundCoordinates m ν side Z u) ρ = 0) :
    ∃ (d : Spatial) (L : M →ₗ[ℝ] ℝ),
      (bodyFrameDipoleGroundPencil m ν side Z (LinearIsometryEquiv.refl ℝ Spatial) u
        (fun i => (d i : ℂ)) +
          compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν side Z) L u).PosDef := by
  let A := bodyFrameDipoleQuadrupoleGroundCoordinates m ν side Z u
  let Q := bodyFrameChargeQuadrupole m ν side Z (k := k)
  have hA (i : TestIndex) : (A i).IsHermitian := by
    rcases i with j | l
    · exact bodyFrameDipoleCartesianGroundMatrix_isHermitian m ν side Z _ u j
    · exact compressedFragmentQuadrupoleTest_isHermitian Q (quadrupoleCoordinateTest l) u
  obtain ⟨c, hc⟩ := exists_posDef_sum_of_no_zero_mixedMomentExpectation A hA hZero
  let d : Spatial := WithLp.toLp 2 (fun i => c (.inl i))
  let L : M →ₗ[ℝ] ℝ := ∑ l : Fin 3 × Fin 3, c (.inr l) • quadrupoleCoordinateTest l
  obtain ⟨hCont, C, hC, hGrowth⟩ := continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν side Z k
  have hD := bodyFrameDipoleGroundPencil_real_eq_sum m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
    u (fun i => d i)
  have hQ := compressedFragmentQuadrupoleTest_sum _ Z hk hkN u hu Q hCont hC hGrowth
    (fun l => c (.inr l)) quadrupoleCoordinateTest
  refine ⟨d, L, ?_⟩
  change (bodyFrameDipoleGroundPencil m ν side Z (LinearIsometryEquiv.refl ℝ Spatial)
    u (fun i => (d i : ℂ)) + compressedFragmentQuadrupoleTest Q L u).PosDef
  change compressedFragmentQuadrupoleTest Q L u = _ at hQ
  rw [hD, hQ]
  rwa [Fintype.sum_sum_type] at hc

end Isomerization
