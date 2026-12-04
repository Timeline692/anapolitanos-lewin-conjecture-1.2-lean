import Isomerization.GroundMixedCoefficientProductIntegral
import Isomerization.GroundMixedAxialRotation
import Isomerization.HarmonicNullConeNonvanishing
import Isomerization.AngularSO3ZeroMeasure

open Filter MeasureTheory MvPolynomial Set

noncomputable section
namespace Isomerization

open SpatialSO3

local instance : IsTopologicalGroup SpatialSO3 where
  continuous_mul := continuous_multiplication
  continuous_inv := continuous_inverse

variable {n : ℕ} {ι κ a b : Type*} [Fintype ι] [Fintype κ] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : κ → sobolevGraphClosure (n - S.card))
  (z : a → ι → ℂ) (w : b → κ → ℂ) (α : a → ℝ) (β : b → ℝ) (k : Fin 6)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

local notation "Coeff" => mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β k
local notation "I" => LinearIsometryEquiv.refl ℝ Spatial

set_option maxHeartbeats 2400000 in
include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- Unrotated axial moments determine a nonzero actual harmonic polynomial
at the leading rank in every fixed pair of fragment orientations. -/
theorem bodyFrameMixedGroundCoulombPolynomial_ne_zero_of_reference_axial
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) {p q : ℕ} (hpq : p + q = k.val)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ I u α z e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ I v β w e d = 0)
    (hL : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁ I u α z e p ≠ 0)
    (hR : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂ I v β w e q ≠ 0) :
    bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S A B u v α β z w k ≠ 0 := by
  have hLA := (bodyFrameComplexAxialMixedMoment_exists_cone_ne_zero_rotation_iff m ν false Z₁ A u α z p).2 hL
  have hRB := (bodyFrameComplexAxialMixedMoment_exists_cone_ne_zero_rotation_iff m ν true Z₂ B v β w q).2 hR
  obtain ⟨P, hP⟩ := exists_polynomial_eval_bodyFrameComplexAxialMixedMoment
    m ν false Z₁ A h₁ hNe₁ u hu α z p
  obtain ⟨Q, hQ⟩ := exists_polynomial_eval_bodyFrameComplexAxialMixedMoment
    m ν true Z₂ B h₂ hNe₂ v hv β w q
  have hPN : ∃ e ∈ complexNullCone, P.eval e ≠ 0 := by simpa only [hP] using hLA
  have hQN : ∃ e ∈ complexNullCone, Q.eval e ≠ 0 := by simpa only [hQ] using hRB
  obtain ⟨e, he, hBoth⟩ := exists_complexNullCone_eval_mul_ne_zero hPN hQN
  rw [map_mul, hP, hQ, mul_ne_zero_iff] at hBoth
  have hLAzero (d : ℕ) (hd : d < p) : bodyFrameComplexAxialMixedMoment m ν false Z₁ A u α z e d = 0 :=
    (bodyFrameComplexAxialMixedMoment_on_cone_zero_rotation_iff m ν false Z₁ A u α z d).2
      (fun y hy => hLeft y hy d hd) e he
  have hRBzero (d : ℕ) (hd : d < q) : bodyFrameComplexAxialMixedMoment m ν true Z₂ B v β w e d = 0 :=
    (bodyFrameComplexAxialMixedMoment_on_cone_zero_rotation_iff m ν true Z₂ B v β w d).2
      (fun y hy => hRight y hy d hd) e he
  have hChoose : (k.val.choose p : ℂ) ≠ 0 := by
    have hp : p ≤ k.val := by omega
    exact_mod_cast (Nat.choose_pos hp).ne'
  have hEval : bodyFrameMixedComplexCoulombCoefficient m ν Z₁ Z₂ S A B u v α β z w e k ≠ 0 := by
    rw [bodyFrameMixedComplexCoulombCoefficient_eq_leading_axial m ν Z₁ Z₂ S A B u v α β z w
      h₁ h₂ hNe₁ hNe₂ hu hv e he k hpq.symm hLAzero hRBzero]
    exact mul_ne_zero (coulombNullConeFactor_ne_zero k)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hChoose)
        hBoth.1) hBoth.2)
  intro hZero
  apply hEval
  rw [← eval_complexified_bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S A B u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv e, hZero, map_zero, map_zero]

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- For any fixed pair of fragment orientations, the leading physical
coefficient is nonzero almost everywhere on a rotating unit direction. -/
theorem ae_mixedProductBodyFrameCoefficient_ne_zero_on_slice
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (axis₀ : UnitSpatialSphere) (U : SpatialSO3 × SpatialSO3) {p q : ℕ} (hpq : p + q = k.val)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ I u α z e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ I v β w e d = 0)
    (hL : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁ I u α z e p ≠ 0)
    (hR : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂ I v β w e q ≠ 0) :
    ∀ᵐ W ∂μ, Coeff (axis axis₀ W) U ≠ 0 := by
  let P := bodyFrameMixedGroundCoulombPolynomial m ν Z₁ Z₂ S (toIsometry U.1) (toIsometry U.2) u v α β z w k
  have hP : P ≠ 0 := bodyFrameMixedGroundCoulombPolynomial_ne_zero_of_reference_axial
    m ν Z₁ Z₂ S u v z w α β k h₁ h₂ hNe₁ hNe₂ hu hv (toIsometry U.1) (toIsometry U.2)
    hpq hLeft hRight hL hR
  have hHom : P.IsHomogeneous k.val := bodyFrameMixedGroundCoulombPolynomial_isHomogeneous
    m ν Z₁ Z₂ S (toIsometry U.1) (toIsometry U.2) u v α β z w k
  refine (ae_axis_eval_mvPolynomial_ne_zero μ P hP hHom axis₀).mono fun W hW => ?_
  rw [mixedProductBodyFrameCoefficient_eq_polynomial m ν Z₁ Z₂ S u v z w α β k (axis axis₀ W)
    h₁ h₂ hNe₁ hNe₂ hu hv U.1 U.2]
  exact hW

set_option maxHeartbeats 2500000 in
include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- A leading physical mixture coefficient is nonzero almost everywhere for
the product of the two Haar measures at a fixed laboratory direction. -/
theorem ae_mixedProductBodyFrameCoefficient_ne_zero_prod
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (μ : Measure SpatialSO3) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (axis₀ : UnitSpatialSphere) {p q : ℕ} (hpq : p + q = k.val)
    (hLeft : ∀ e ∈ complexNullCone, ∀ d < p,
      bodyFrameComplexAxialMixedMoment m ν false Z₁ I u α z e d = 0)
    (hRight : ∀ e ∈ complexNullCone, ∀ d < q,
      bodyFrameComplexAxialMixedMoment m ν true Z₂ I v β w e d = 0)
    (hL : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν false Z₁ I u α z e p ≠ 0)
    (hR : ∃ e ∈ complexNullCone, bodyFrameComplexAxialMixedMoment m ν true Z₂ I v β w e q ≠ 0)
    (hContinuous : Continuous (Coeff axis₀)) :
    ∀ᵐ U ∂μ.prod μ, Coeff axis₀ U ≠ 0 := by
  letI : SecondCountableTopology SpatialSO3 := secondCountableTopology_spatialSO3
  by_cases hμ : μ = 0
  · simp [hμ]
  letI : (ae μ).NeBot := ae_neBot.2 hμ
  let Frames := SpatialSO3 × SpatialSO3
  let T (F : Frames) (W : SpatialSO3) : Frames := (W⁻¹ * F.1, W⁻¹ * F.2)
  have hCov (F : Frames) (W : SpatialSO3) : Coeff axis₀ (T F W) = Coeff (axis axis₀ W) F := by
    have h := mixedProductBodyFrameCoefficient_commonRotation m ν Z₁ Z₂ S u v z w α β k
      axis₀ (axis axis₀ W) W (T F W) rfl
    change Coeff (axis axis₀ W) (W * (W⁻¹ * F.1), W * (W⁻¹ * F.2)) = Coeff axis₀ (T F W) at h
    rw [mul_inv_cancel_left, mul_inv_cancel_left] at h
    exact h.symm
  have hSlice (F : Frames) : ∀ᵐ W ∂μ, Coeff axis₀ (T F W) ≠ 0 := by
    simp only [hCov]
    exact ae_mixedProductBodyFrameCoefficient_ne_zero_on_slice m ν Z₁ Z₂ S u v z w α β k
      h₁ h₂ hNe₁ hNe₂ hu hv μ axis₀ F hpq hLeft hRight hL hR
  have hInv : Continuous (fun p : Frames × SpatialSO3 => p.2⁻¹) := continuous_inverse.comp continuous_snd
  have hA : Continuous (fun p : Frames × SpatialSO3 => p.1.1) := continuous_fst.comp continuous_fst
  have hB : Continuous (fun p : Frames × SpatialSO3 => p.1.2) := continuous_snd.comp continuous_fst
  have hT : Continuous (fun p : Frames × SpatialSO3 => T p.1 p.2) := (hInv.mul hA).prodMk (hInv.mul hB)
  have hMeas : MeasurableSet {p : Frames × SpatialSO3 | Coeff axis₀ (T p.1 p.2) ≠ 0} :=
    (isOpen_ne_fun (hContinuous.comp hT) continuous_const).measurableSet
  have hEx : ∀ᵐ W ∂μ, ∀ᵐ F ∂μ.prod μ, Coeff axis₀ (T F W) ≠ 0 :=
    (Measure.ae_ae_comm hMeas).mp (Eventually.of_forall hSlice)
  obtain ⟨W, hW⟩ := hEx.exists
  have hLift := (measurePreserving_mul_left (μ.prod μ) (W, W)).quasiMeasurePreserving.ae hW
  filter_upwards [hLift] with F hF
  have hCancel : T ((W, W) * F) W = F := by
    change (W⁻¹ * (W * F.1), W⁻¹ * (W * F.2)) = F
    rw [inv_mul_cancel_left, inv_mul_cancel_left]
  change Coeff axis₀ (T ((W, W) * F) W) ≠ 0 at hF
  rwa [hCancel] at hF

end Isomerization
