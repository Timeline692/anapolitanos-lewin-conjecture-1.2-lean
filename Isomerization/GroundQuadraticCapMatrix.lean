import Isomerization.GroundComplexCoulombDirectionMatrix
import Isomerization.GroundCapAxialMoments
import Isomerization.GroundDipoleQuadraticNullFactor
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity

open Metric MvPolynomial
open scoped BigOperators Matrix Kronecker

noncomputable section
namespace Isomerization

set_option warningAsError true

set_option maxHeartbeats 6500000 in
/-- The actual neutral quadratic multipole operator is the product of
the two physical dipole pencils on the complex null cone. -/
theorem eval_bodyFrameGroundComplexCoulombMatrix_two_eq_kroneckerDipoles
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hN₁ : S.card = (nuclearFragment m ν false).electrons)
    (hN₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) :
    let A := bodyFrameDipoleGroundPencil m ν false Z₁ U u
    let B := bodyFrameDipoleGroundPencil m ν true Z₂ V v
    (bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S U V
      (fun p : a × b => u p.1) (fun p : a × b => v p.2) 2).map (eval e) =
      (-3 : ℂ) • (A e ⊗ₖ B e) := by
  intro A B
  let f (p : a × b) := u p.1
  let g (p : a × b) := v p.2
  refine Matrix.ext fun i j => ?_
  have hStar : star (Pi.single i 1 : a × b → ℂ) = (Pi.single i 1 : a × b → ℂ) := by
    funext p
    simp [Pi.single_apply, Pi.star_apply, apply_ite (starRingEnd ℂ)]
  have hRaw := bodyFrameComplexCoulombCoefficient_two_of_ground_eq_kroneckerDipoles
    m ν Z₁ Z₂ S U V u v (Pi.single i 1) (Pi.single j 1) e he h₁ h₂ hN₁ hN₂ hu hv
  dsimp only at hRaw
  rw [bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν false Z₁ U h₁ hN₁.le u hu,
    bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν true Z₂ V h₂ hN₂.le v hv,
    hStar, Matrix.mulVec_single_one, single_one_dotProduct] at hRaw
  exact (eval_bodyFrameGroundComplexCoulombPolynomial m ν Z₁ Z₂ S U V f g h₁ h₂ hN₁.le hN₂.le
    (fun p => hu p.1) (fun p => hv p.2) _ _ 2 e).trans hRaw

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxHeartbeats 4500000 in
/-- At the identity frames the polynomial matrix expectation evaluates
to the actual multipole matrix coefficient in each physical unit direction. -/
theorem bodyFrameGroundComplexCoulombMatrix_identity_expectation_eq_actual
    {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (z w : ι → ℂ) (e : UnitSpatialSphere) :
    star z ⬝ᵥ ((bodyFrameGroundComplexCoulombMatrix m ν Z₁ Z₂ S 1 1 u v k).map
      (eval fun j => (e.val j : ℂ))) *ᵥ w =
      bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v z w e.val k := by
  rw [bodyFrameGroundComplexCoulombMatrix_expectation m ν Z₁ Z₂ S 1 1 u v h₁ h₂ hNe₁ hNe₂ hu hv]
  simpa only [rotateConfiguration_one, rotateClosedForm_one] using
    bodyFrameComplexCoulombCoefficient_of_unit m ν Z₁ Z₂ S 1 1 u v z w
      e.val (mem_sphere_zero_iff_norm.mp e.property) k

end Isomerization
