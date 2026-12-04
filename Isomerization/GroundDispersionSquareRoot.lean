import Isomerization.GroundDipoleModelCoherence
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

set_option maxHeartbeats 2500000 in
/-- The ambient realization of the reduced weak inverse is positive.
The Hermitian form supplies symmetry and the gap supplies nonnegativity. -/
theorem fullDecoupledAmbientReducedInverse_isPositive
    {n : ℕ} (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := fullProductAmbientEmbedding S
    ∀ U : FermionAmbientL2 n →L[ℂ] Q,
      (∀ f (v : Q), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v.val (U f).val =
        inner ℂ (J v.val) (f - P f)) →
      ((J.comp Q.subtypeL).comp U).IsPositive := by
  intro E P Q J U hWeak
  let R := (J.comp Q.subtypeL).comp U
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have hPair (x y : FermionAmbientL2 n) : inner ℂ x (R y) = F (U x).val (U y).val :=
    fullDecoupledAmbientReducedInverse_pairing_eq_form m₁ Y₁ m₂ Y₂ S hb₁ hb₂ U hWeak x y
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_, fun x => ?_⟩
  · intro x y
    change inner ℂ (R x) y = inner ℂ x (R y)
    calc
      _ = star (inner ℂ y (R x)) := (inner_conj_symm _ _).symm
      _ = star (F (U y).val (U x).val) := congrArg star (hPair y x)
      _ = F (U x).val (U y).val :=
        fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E (U y).val (U x).val
      _ = _ := (hPair x y).symm
  · change 0 ≤ (inner ℂ (R x) x).re
    rw [← inner_conj_symm (R x) x, Complex.conj_re, hPair x x]
    obtain ⟨g, hg, hGap⟩ :=
      exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    have h := fullDecoupledGroundComplement_massGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      hGap (U x).val (U x).property
    rw [fullProductFormMass_eq_norm_sq_ambientEmbedding] at h
    exact (mul_nonneg hg.le (sq_nonneg _)).trans h

/-- A positive bounded endomorphism has a positive square root whose
Hilbert pairing represents the original operator. -/
theorem exists_positive_squareRoot_pairing {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (hPositive : R.IsPositive) :
    ∃ L : H →L[ℂ] H, L.IsPositive ∧ L * L = R ∧
      (∀ f g, inner ℂ (L f) (L g) = inner ℂ f (R g)) ∧
      ∀ f, ‖L f‖ ^ 2 = (inner ℂ f (R f)).re := by
  have hR := (ContinuousLinearMap.nonneg_iff_isPositive R).mpr hPositive
  let L : H →L[ℂ] H := CFC.sqrt R
  have hL : L.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive L).mp (CFC.sqrt_nonneg R)
  have hSquare : L * L = R := CFC.sqrt_mul_sqrt_self R hR
  have hInner (f g : H) : inner ℂ (L f) (L g) = inner ℂ f (R g) := by
    calc
      _ = inner ℂ f (L.adjoint (L g)) := (ContinuousLinearMap.adjoint_inner_right L f (L g)).symm
      _ = inner ℂ f (L (L g)) := by rw [hL.isSelfAdjoint.adjoint_eq]
      _ = _ := congrArg (inner ℂ f) (DFunLike.congr_fun hSquare g)
  exact ⟨L, hL, hSquare, hInner, fun f =>
    (inner_self_eq_norm_sq (𝕜 := ℂ) (L f)).symm.trans (congrArg Complex.re (hInner f f))⟩

/-- The positive square root of the actual ambient reduced inverse
represents its source pairing as the ambient Hilbert inner product. -/
theorem exists_fullDecoupledAmbientReducedInverse_squareRoot
    {n : ℕ} (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := fullProductAmbientEmbedding S
    ∀ U : FermionAmbientL2 n →L[ℂ] Q,
      (∀ f (v : Q), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v.val (U f).val =
        inner ℂ (J v.val) (f - P f)) →
      ∃ L : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n,
        L.IsPositive ∧ L * L = (J.comp Q.subtypeL).comp U ∧
        (∀ f g, inner ℂ (L f) (L g) = inner ℂ f (J (U g).val)) ∧
        ∀ f, ‖L f‖ ^ 2 = (inner ℂ f (J (U f).val)).re := by
  intro E P Q J U hWeak
  exact exists_positive_squareRoot_pairing _
    (fullDecoupledAmbientReducedInverse_isPositive m₁ Y₁ m₂ Y₂ S hb₁ hb₂ U hWeak)

end Isomerization
