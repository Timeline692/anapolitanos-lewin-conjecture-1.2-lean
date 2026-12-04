import Isomerization.AssignmentBodyMultipoleRotation

open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- The physical body-frame matrix element is unchanged when the line
of centres and the two electronic and nuclear frames rotate together.
This identity is valid at every retained multipole degree. -/
theorem bodyFrameMultipoleMatrixCoefficient_commonRotation
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (A B V : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (k : Fin 6) :
    bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) (V * A) Z₁)
      (rotateConfiguration (nuclearFragment m ν true) (V * B) Z₂) S
      (fun i => rotateClosedForm S.card (V * A) (u i))
      (fun i => rotateClosedForm (n - S.card) (V * B) (v i)) z z' (V e) k =
    bodyFrameMultipoleMatrixCoefficient m ν
      (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
      (fun i => rotateClosedForm S.card A (u i))
      (fun i => rotateClosedForm (n - S.card) B (v i)) z z' e k := by
  have hKernel (x : Positions S.card × Positions (n - S.card)) :
      bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ (V * A) (V * B)
        (fun w => coulombMultipoleCoeff (V e) w k) x =
      bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ A B (fun w => coulombMultipoleCoeff e w k) x := by
    unfold bodyFrameRotatedCrossKernelSum signedChargeCrossSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    let a := A (bodyFrameChargePosition m ν false Z₁ x.1 i)
    let b := B (bodyFrameChargePosition m ν true Z₂ x.2 j)
    have hCoeff : coulombMultipoleCoeff (V e) (V b - V a) k = coulombMultipoleCoeff e (b - a) k := by
      rw [← map_sub, coulombMultipoleCoeff, coulombMultipoleCoeff, V.inner_map_map, V.norm_map]
    exact congrArg (fun t => fragmentPointCharge m ν false i * fragmentPointCharge m ν true j * t) hCoeff
  simp only [bodyFrameMultipoleMatrixCoefficient_rotate, hKernel]

end Isomerization
