import Isomerization.AngularAnalyticComparison
import Isomerization.GroundCubicAngularFlow

open Set
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem analyticAt_matrixAction (a : Spatial) (W : M) :
    AnalyticAt ℝ (fun D : M => D.toEuclideanLin a) W := by
  let L : M →ₗ[ℝ] Spatial :=
    { toFun := fun D => D.toEuclideanLin a
      map_add' := fun D E => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c D => by simp }
  exact L.toContinuousLinearMap.analyticAt (x := W)

private theorem analyticAt_quadrupoleConjugation (Q W : M) :
    AnalyticAt ℝ (fun D : M => D * Q * Dᵀ) W := by
  have hEntry (i j : Fin 3) : AnalyticAt ℝ (fun D : M => D i j) W := by
    let row : M →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i
    let col : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j
    exact (col.comp row).analyticAt (x := W)
  apply AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_
  exact analyticAt_mul_entries (B := fun D => Dᵀ)
    (fun p q => analyticAt_mul_entries (B := fun _ => Q) hEntry
      (fun _ _ => analyticAt_const) p q) (fun p q => hEntry q p) i j

/-- On neutral isolated ground families, the actual third multipole matrix
coefficient extends analytically in all entries of both rotation matrices. -/
theorem bodyFrameMultipoleMatrixCoefficient_third_re_has_analytic_extension_of_ground
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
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
          (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e 3).re =
          H (U.1.val, U.2.val) := by
  obtain ⟨a, b, A, B, _, _, hEq⟩ :=
    bodyFrameMultipoleMatrixCoefficient_third_re_eq_dipoleQuadrupole_of_ground
      m ν Z₁ Z₂ S u v z z' e he h₁ h₂ hNeutral₁ hNeutral₂ hu hv
  let L := coulombDipoleQuadrupoleBilinear e
  let F (W : M × M) := ∑ i, L (W.1.toEuclideanLin (a i)) (W.2 * B i * W.2ᵀ)
  let G (W : M × M) := ∑ i, (-L.flip) (W.1 * A i * W.1ᵀ) (W.2.toEuclideanLin (b i))
  have hF (W : M × M) : AnalyticAt ℝ F W := by
    unfold F
    apply Finset.analyticAt_fun_sum
    intro i _
    let P (D : M × M) : Spatial × M := (D.1.toEuclideanLin (a i), D.2 * B i * D.2ᵀ)
    have hP : AnalyticAt ℝ P W :=
      ((analyticAt_matrixAction (a i) W.1).comp analyticAt_fst).prod
        ((analyticAt_quadrupoleConjugation (B i) W.2).comp analyticAt_snd)
    change AnalyticAt ℝ ((fun x : Spatial × M => L x.1 x.2) ∘ P) W
    exact (L.analyticAt_bilinear (P W)).comp hP
  have hG (W : M × M) : AnalyticAt ℝ G W := by
    unfold G
    apply Finset.analyticAt_fun_sum
    intro i _
    let P (D : M × M) : M × Spatial := (D.1 * A i * D.1ᵀ, D.2.toEuclideanLin (b i))
    have hP : AnalyticAt ℝ P W :=
      ((analyticAt_quadrupoleConjugation (A i) W.1).comp analyticAt_fst).prod
        ((analyticAt_matrixAction (b i) W.2).comp analyticAt_snd)
    change AnalyticAt ℝ ((fun x : M × Spatial => (-L.flip) x.1 x.2) ∘ P) W
    exact ((-L.flip).analyticAt_bilinear (P W)).comp hP
  exact ⟨F + G, fun W _ => (hF W).add (hG W), hEq⟩

end Isomerization
