import Isomerization.GroundQuarticAngular
import Isomerization.QuadrupoleAngularSublevel

open Set

noncomputable section
namespace Isomerization

open SpatialSO3

/-- A degenerate zero of the full rotated neutral fourth Coulomb coefficient
admits the buffered exit on exact ground spinors when the compressed
dipoles vanish. The energy estimate is required uniformly on the arc. -/
theorem exists_joinedIn_lift_of_groundQuarticAngular_zero
    {n : ℕ} {ι X : Type*} [Fintype ι] [TopologicalSpace X] {L : ℝ}
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hDipoleZero₁ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false Z₁) u z z')
    (hDipoleZero₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true Z₂) v 1 1)
    (realize : Ici L × (SpatialSO3 × SpatialSO3) → X) (hRealize : Continuous realize)
    (E : X → ℝ) (D C : ℝ) (margin : SpatialSO3 × SpatialSO3 → ℝ)
    (hMargin : Continuous margin) :
    let H (U : SpatialSO3 × SpatialSO3) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 4).re
    ∀ U, margin U < 0 → H U = 0 → (∃ V, H V ≠ 0) →
      (∀ s : Ici L, 1 ≤ s.val → ∀ V,
        s.val ^ 6 * (E (realize (s, V)) - D) ≤ s.val * H V + margin V + C / s.val) →
      ∃ V R, H V < 0 ∧ max L 1 ≤ R ∧
        ∀ s : Ici L, R ≤ s.val → JoinedIn {x | E x < D} (realize (s, U)) (realize (s, V)) := by
  dsimp only
  intro U hMargin₀ hH₀ hNonzero hBound
  obtain ⟨A, B, hAS, hAT, hBS, hBT, hJoint⟩ :=
    bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_joint_of_ground m ν Z₁ Z₂ S u v z z' e he
      h₁ h₂ hNeutral₁ hNeutral₂ hu hv hDipoleZero₁ hDipoleZero₂
  obtain ⟨W, hW⟩ := hNonzero
  obtain ⟨V, R, hExit, hR, hJoined⟩ :=
    exists_joinedIn_lift_of_jointQuadrupoleAngular_zero
      (coulombQuadrupoleBilinear e) A B hAS hAT hBS hBT realize hRealize E D C margin hMargin U
      hMargin₀ ((hJoint U).symm.trans hH₀) ⟨W, fun h => hW ((hJoint W).trans h)⟩
      (fun s hs V => by rw [← hJoint V]; exact hBound s hs V)
  exact ⟨V, R, (hJoint V).trans_lt hExit, hR, hJoined⟩

end Isomerization
