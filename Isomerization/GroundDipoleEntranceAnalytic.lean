import Isomerization.DipoleAngularFlowEigenfunctions

open Set
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

namespace SpatialSO3

private def matrixActionAt (a : Spatial) : M →L[ℝ] Spatial :=
  ({ toFun := fun A : M => A.toEuclideanLin a
     map_add' := fun A B => by rw [map_add, LinearMap.add_apply]
     map_smul' := fun c A => by simp } : M →ₗ[ℝ] Spatial).toContinuousLinearMap

/-- A finite dipole pairing extends analytically to all pairs of real matrices. -/
theorem jointDipoleAngular_has_analytic_extension {I : Type*} [Fintype I]
    (F : Spatial →L[ℝ] Spatial →L[ℝ] ℝ) (A B : I → Spatial) :
    ∃ H : M × M → ℝ, AnalyticOnNhd ℝ H univ ∧
      ∀ U : Frames, jointDipoleAngular F A B U = H (U.1.val, U.2.val) := by
  let H (W : M × M) := ∑ i, F (matrixActionAt (A i) W.1) (matrixActionAt (B i) W.2)
  refine ⟨H, ?_, fun _ => rfl⟩
  intro W _
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (F.analyticAt_bilinear _).comp
    (((matrixActionAt (A i)).analyticAt (x := W.1)).comp analyticAt_fst |>.prod
      (((matrixActionAt (B i)).analyticAt (x := W.2)).comp analyticAt_snd))

end SpatialSO3

open SpatialSO3

/-- The physical second multipole matrix coefficient of a neutral entangled
ground-space trial extends analytically in the entries of both rotations. -/
theorem bodyFrameMultipoleMatrixCoefficient_second_re_has_analytic_extension_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    ∃ H : M × M → ℝ, AnalyticOnNhd ℝ H univ ∧
      ∀ U : Frames,
        (bodyFrameMultipoleMatrixCoefficient m ν
          (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
          (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
          (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
          (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 2).re =
          H (U.1.val, U.2.val) := by
  obtain ⟨A, B, hAB⟩ := bodyFrameMultipoleMatrixCoefficient_second_re_eq_jointDipole_of_ground
    m ν Z₁ Z₂ S u v z z' e h₁ h₂ hNeutral₁ hNeutral₂ hu hv
  obtain ⟨H, hH, hEq⟩ := jointDipoleAngular_has_analytic_extension (coulombDipoleBilinear e) A B
  exact ⟨H, hH, fun U => (hAB U).trans (hEq U)⟩

end Isomerization
