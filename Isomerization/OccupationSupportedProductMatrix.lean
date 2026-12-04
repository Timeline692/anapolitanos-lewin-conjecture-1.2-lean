import Isomerization.OccupationSupportedProductEnergy

open Metric
open scoped ComplexConjugate

noncomputable section

namespace Isomerization

private theorem sesquilinear_eq_of_diag {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F G : H →L⋆[ℂ] H →L[ℂ] ℂ) (h : ∀ x, F x x = G x x) (x y : H) :
    F x y = G x y := by
  have hs : F x y + F y x = G x y + G y x := by
    have he := h (x + y)
    simp only [map_add, ContinuousLinearMap.add_apply] at he
    linear_combination he - (h x) - (h y)
  have hI : Complex.I * F x y - Complex.I * F y x = Complex.I * G x y - Complex.I * G y x := by
    have he := h (x + Complex.I • y)
    simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.map_smulₛₗ, map_smul,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.conj_I] at he
    linear_combination he - (h x) + (Complex.I * Complex.I) * (h y)
  have hd : F x y - F y x = G x y - G y x :=
    mul_left_cancel₀ Complex.I_ne_zero (by simpa only [mul_sub] using hI)
  linear_combination (1 / 2 : ℂ) * hs + (1 / 2 : ℂ) * hd

private theorem real_of_conj_eq (z : ℂ) (hz : conj z = z) : z = (z.re : ℂ) := by
  apply Complex.ext
  · exact (Complex.ofReal_re z.re).symm
  · have h := congrArg Complex.im hz
    simp only [Complex.conj_im] at h
    rw [Complex.ofReal_im]
    linarith only [h]

private def pullbackSesquilinear {H K : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    (B : H →L⋆[ℂ] H →L[ℂ] ℂ) (L R : K →L[ℂ] H) : K →L⋆[ℂ] K →L[ℂ] ℂ :=
  ((B.flip.comp R).flip).comp L

private theorem closedMassPair_diag_eq_coe {n : ℕ} (u : sobolevGraphClosure n) :
    closedMassPair n u u = (closedMass u : ℂ) := by
  rw [closedMassPair_eq_physical, inner_self_eq_norm_sq_to_K, closedMass_eq_norm_sq_formEmbedding,
    Complex.ofReal_pow]
  rfl

private theorem product_diagonal_eq_of_re (z e₁ e₂ p₁ p₂ : ℂ) (r₁ r₂ : ℝ)
    (hz : conj z = z) (he₁ : conj e₁ = e₁) (he₂ : conj e₂ = e₂)
    (hp₁ : p₁ = (r₁ : ℂ)) (hp₂ : p₂ = (r₂ : ℂ))
    (h : z.re = e₁.re * r₂ + r₁ * e₂.re) :
    z = e₁ * p₂ + p₁ * e₂ := by
  calc
    z = (z.re : ℂ) := real_of_conj_eq z hz
    _ = ((e₁.re * r₂ + r₁ * e₂.re : ℝ) : ℂ) := congrArg Complex.ofReal h
    _ = e₁ * p₂ + p₁ * e₂ := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
        ← real_of_conj_eq e₁ he₁, ← real_of_conj_eq e₂ he₂, hp₁, hp₂]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Matrix elements of the closed occupation form between supported product
lifts split into the two isolated matrix elements weighted by the other
fragment's physical inner product. -/
theorem closedOccupationDecoupledPair_of_supportedProducts
    {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (v v' : sobolevGraphClosure S.card) (w w' : sobolevGraphClosure (n - S.card))
    (hv : v ∈ closedDirichletFormDomain (ball (fun _ : Fin S.card => c false) R))
    (hv' : v' ∈ closedDirichletFormDomain (ball (fun _ : Fin S.card => c false) R))
    (hw : w ∈ closedDirichletFormDomain (ball (fun _ : Fin (n - S.card) => c true) R))
    (hw' : w' ∈ closedDirichletFormDomain (ball (fun _ : Fin (n - S.card) => c true) R))
    {u u' : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q))
    (hu' : u' ∈ closedDirichletFormDomain (clusterOccupationSector R c q))
    (hRep : occupationRepresentativeProductMap R c q σ S u =
      l2ProductTensor (fermionFormJointL2 S.card v) (fermionFormJointL2 (n - S.card) w))
    (hRep' : occupationRepresentativeProductMap R c q σ S u' =
      l2ProductTensor (fermionFormJointL2 S.card v') (fermionFormJointL2 (n - S.card) w')) :
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let Y₁ := nuclearFragmentConfiguration m Y ν false
    let Y₂ := nuclearFragmentConfiguration m Y ν true
    closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u' =
      closedShiftedElectronicPair m₁ Y₁ S.card (nuclearRepulsion m₁ Y₁ - 1) v v' *
          closedMassPair (n - S.card) w w' +
        closedMassPair S.card v v' *
          closedShiftedElectronicPair m₂ Y₂ (n - S.card) (nuclearRepulsion m₂ Y₂ - 1) w w' := by
  let A := closedDirichletFormDomain (ball (fun _ : Fin S.card => c false) R)
  let B := closedDirichletFormDomain (ball (fun _ : Fin (n - S.card) => c true) R)
  let D := closedDirichletFormDomain (clusterOccupationSector R c q)
  letI : NormedSpace ℂ A := Submodule.normedSpace A
  letI : NormedSpace ℂ B := Submodule.normedSpace B
  letI : NormedSpace ℂ D := Submodule.normedSpace D
  let J := Submodule.subtypeL D
  let JL := Submodule.subtypeL A
  let JR := Submodule.subtypeL B
  let a : A := ⟨v, hv⟩
  let a' : A := ⟨v', hv'⟩
  let b : B := ⟨w, hw⟩
  let b' : B := ⟨w', hw'⟩
  obtain ⟨P, hP⟩ := exists_supportedOccupationProductBilinear hR c hFour q σ hσ S hS
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  let F := closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1)
  let E₁ := closedShiftedElectronicPair m₁ Y₁ S.card (nuclearRepulsion m₁ Y₁ - 1)
  let E₂ := closedShiftedElectronicPair m₂ Y₂ (n - S.card) (nuclearRepulsion m₂ Y₂ - 1)
  let M₁ := closedMassPair S.card
  let M₂ := closedMassPair (n - S.card)
  have hDiag (x : A) (y : B) :
      F (J (P x y)) (J (P x y)) = E₁ x.val x.val * M₂ y.val y.val + M₁ x.val x.val * E₂ y.val y.val := by
    have hF : conj (F (J (P x y)) (J (P x y))) = F (J (P x y)) (J (P x y)) :=
      closedOccupationDecoupledPair_hermitian m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1)
      (J (P x y)) (J (P x y))
    have hE₁ : conj (E₁ x.val x.val) = E₁ x.val x.val :=
      closedShiftedElectronicPair_hermitian m₁ Y₁ (nuclearRepulsion m₁ Y₁ - 1) x.val x.val
    have hE₂ : conj (E₂ y.val y.val) = E₂ y.val y.val :=
      closedShiftedElectronicPair_hermitian m₂ Y₂ (nuclearRepulsion m₂ Y₂ - 1) y.val y.val
    exact product_diagonal_eq_of_re (F (J (P x y)) (J (P x y))) (E₁ x.val x.val)
      (E₂ y.val y.val) (M₁ x.val x.val) (M₂ y.val y.val) (closedMass x.val) (closedMass y.val)
      hF hE₁ hE₂ (closedMassPair_diag_eq_coe x.val) (closedMassPair_diag_eq_coe y.val)
      (closedOccupationDecoupledPair_diag_of_supportedProduct m Y ν hR hd c q hsep hFour hY σ hσ S hS
        x.val y.val x.property y.property (P x y).property (hP x y))
  have hLeft (x x' : A) (y : B) :
      F (J (P x y)) (J (P x' y)) = E₁ x.val x'.val * M₂ y.val y.val + M₁ x.val x'.val * E₂ y.val y.val := by
    let Q := J.comp (P.flip y)
    let F' := pullbackSesquilinear F Q Q
    let G' := M₂ y.val y.val • pullbackSesquilinear E₁ JL JL +
      E₂ y.val y.val • pullbackSesquilinear M₁ JL JL
    have h (z : A) : F' z z = G' z z := by
      change F (J (P z y)) (J (P z y)) = M₂ y.val y.val * E₁ z.val z.val + E₂ y.val y.val * M₁ z.val z.val
      rw [hDiag z y]
      ring
    have he := sesquilinear_eq_of_diag F' G' h x x'
    change F (J (P x y)) (J (P x' y)) = M₂ y.val y.val * E₁ x.val x'.val + E₂ y.val y.val * M₁ x.val x'.val at he
    simpa only [mul_comm (M₂ y.val y.val), mul_comm (E₂ y.val y.val)] using he
  let F' := pullbackSesquilinear F (J.comp (P a)) (J.comp (P a'))
  let G' := E₁ a.val a'.val • pullbackSesquilinear M₂ JR JR +
    M₁ a.val a'.val • pullbackSesquilinear E₂ JR JR
  have h (x : B) : F' x x = G' x x := hLeft a a' x
  have heq : u = (P a b).val :=
    occupationRepresentativeProductMap_injOn hR hFour q σ hσ S hu (P a b).property (hRep.trans (hP a b).symm)
  have heq' : u' = (P a' b').val :=
    occupationRepresentativeProductMap_injOn hR hFour q σ hσ S hu' (P a' b').property (hRep'.trans (hP a' b').symm)
  dsimp only
  rw [heq, heq']
  exact sesquilinear_eq_of_diag F' G' h b b'

end Isomerization
