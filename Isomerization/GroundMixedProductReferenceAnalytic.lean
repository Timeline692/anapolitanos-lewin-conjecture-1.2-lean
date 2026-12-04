import Isomerization.GroundMixedCoefficientProductIntegral
import Isomerization.AngularAnalyticComparison

open Filter MeasureTheory MvPolynomial Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

open SpatialSO3

/-- The entries of the two ambient real matrices, with their fragment labels. -/
abbrev MixedReferenceMatrixIndex := (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "PointIndex" => Fin 3 ⊕ Fin 3

def mixedReferenceMatrixEntries (A B : M) : MixedReferenceMatrixIndex → ℝ :=
  Sum.elim (fun i => A i.1 i.2) (fun i => B i.1 i.2)

private def realCoulombDisplacementPolynomial (e : Spatial) (k : Fin 6) : MvPolynomial (Fin 3) ℝ :=
  let A : MvPolynomial (Fin 3) ℝ := ∑ i, X i * C (e i)
  let B : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, X i ^ 2
  ![1, -A, C (3 / 2) * A ^ 2 + C (-1 / 2) * B,
    C (-5 / 2) * A ^ 3 + C (3 / 2) * (A * B),
    C (35 / 8) * A ^ 4 + C (-30 / 8) * (A ^ 2 * B) + C (3 / 8) * B ^ 2,
    C (-63 / 8) * A ^ 5 + C (70 / 8) * (A ^ 3 * B) + C (-15 / 8) * (A * B ^ 2)] k

private theorem eval_realCoulombDisplacementPolynomial (e x : Spatial) (k : Fin 6) :
    (realCoulombDisplacementPolynomial e k).eval (fun i => x i) = coulombMultipoleCoeff e x k := by
  have hI : (∑ i : Fin 3, x i * e i) = ⟪e, x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rfl
  have hN : (∑ i : Fin 3, x i ^ 2) = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  fin_cases k <;>
    simp [realCoulombDisplacementPolynomial, coulombMultipoleCoeff, coulombHomogeneousCoeff, hI, hN] <;> ring

private def ambientMatrixDisplacement (j : Fin 3) :
    MvPolynomial (MixedReferenceMatrixIndex ⊕ PointIndex) ℝ :=
  (∑ l, X (.inl (.inr (j, l))) * X (.inr (.inr l))) -
    (∑ l, X (.inl (.inl (j, l))) * X (.inr (.inl l)))

private def mixedReferenceKernelPolynomial (e : Spatial) (k : Fin 6) :
    MvPolynomial (MixedReferenceMatrixIndex ⊕ PointIndex) ℝ :=
  eval₂Hom C ambientMatrixDisplacement (realCoulombDisplacementPolynomial e k)

private theorem eval_ambientMatrixDisplacement (A B : M) (x y : Spatial) (j : Fin 3) :
    (ambientMatrixDisplacement j).eval
      (Sum.elim (mixedReferenceMatrixEntries A B) (Sum.elim (fun i => x i) (fun i => y i))) =
      (B.toEuclideanLin y - A.toEuclideanLin x) j := by
  have hEntry (D : M) (v : Spatial) : (D.toEuclideanLin v) j = ∑ l, D j l * v l := by
    change WithLp.ofLp (D.toEuclideanLin v) j = _
    rw [Matrix.ofLp_toEuclideanLin_apply]
    rfl
  simp only [ambientMatrixDisplacement, map_sub, map_sum, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr,
    mixedReferenceMatrixEntries, PiLp.sub_apply, hEntry]

private theorem eval_mixedReferenceKernelPolynomial (e x y : Spatial) (k : Fin 6) (A B : M) :
    (mixedReferenceKernelPolynomial e k).eval
      (Sum.elim (mixedReferenceMatrixEntries A B) (Sum.elim (fun i => x i) (fun i => y i))) =
      coulombMultipoleCoeff e (B.toEuclideanLin y - A.toEuclideanLin x) k := by
  rw [mixedReferenceKernelPolynomial, map_eval₂Hom]
  have hc :
      (eval (Sum.elim (mixedReferenceMatrixEntries A B) (Sum.elim (fun i => x i) (fun i => y i)))).comp C =
        RingHom.id ℝ := by
    ext c
    exact eval_C c
  rw [hc]
  simp_rw [eval_ambientMatrixDisplacement]
  exact eval_realCoulombDisplacementPolynomial e _ k

private theorem integrate_product_polynomial
    {I J K X₀ Y₀ : Type*} [Fintype I] [Fintype J] [Fintype K]
    [MeasurableSpace X₀] [MeasurableSpace Y₀] {μ : Measure X₀} {ν : Measure Y₀} [SFinite μ] [SFinite ν]
    (p : MvPolynomial (I ⊕ (J ⊕ K)) ℝ)
    (x : X₀ → J → ℝ) (y : Y₀ → K → ℝ) (f : X₀ → ℝ) (g : Y₀ → ℝ)
    (hf : ∀ d : J → ℕ, Integrable (fun a => f a * ∏ i, x a i ^ d i) μ)
    (hg : ∀ d : K → ℕ, Integrable (fun b => g b * ∏ i, y b i ^ d i) ν) :
    ∃ q : MvPolynomial I ℝ, ∀ w : I → ℝ,
      let F (p₀ : X₀ × Y₀) := p.eval (Sum.elim w (Sum.elim (x p₀.1) (y p₀.2))) * (f p₀.1 * g p₀.2)
      Integrable F (μ.prod ν) ∧ q.eval w = ∫ p₀, F p₀ ∂μ.prod ν := by
  classical
  let a (t : (I ⊕ (J ⊕ K)) →₀ ℕ) (p₀ : X₀) := f p₀ * ∏ i : J, x p₀ i ^ t (.inr (.inl i))
  let b (t : (I ⊕ (J ⊕ K)) →₀ ℕ) (p₀ : Y₀) := g p₀ * ∏ i : K, y p₀ i ^ t (.inr (.inr i))
  let Q : MvPolynomial I ℝ := ∑ t ∈ p.support,
    C (p.coeff t * ((∫ p₀, a t p₀ ∂μ) * ∫ p₀, b t p₀ ∂ν)) * ∏ i : I, X i ^ t (.inl i)
  refine ⟨Q, fun w => ?_⟩
  let F (t : (I ⊕ (J ⊕ K)) →₀ ℕ) (p₀ : X₀ × Y₀) :=
    (p.coeff t * ∏ i : I, w i ^ t (.inl i)) * (a t p₀.1 * b t p₀.2)
  have hF (t : (I ⊕ (J ⊕ K)) →₀ ℕ) : Integrable (F t) (μ.prod ν) :=
    ((hf _).mul_prod (hg _)).const_mul _
  have hEq (p₀ : X₀ × Y₀) :
      p.eval (Sum.elim w (Sum.elim (x p₀.1) (y p₀.2))) * (f p₀.1 * g p₀.2) =
        ∑ t ∈ p.support, F t p₀ := by
    rw [eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [F, a, b, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring
  dsimp only
  simp_rw [hEq]
  refine ⟨integrable_finset_sum _ (fun t _ => hF t), ?_⟩
  rw [integral_finset_sum _ (fun t _ => hF t)]
  simp only [Q, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [F, integral_const_mul, integral_prod_mul]
  ring

private theorem integrable_mixedBodyFrameCoordinateMonomial_of_ground
    {k : ℕ} {i a : Type*} [Fintype i] [Fintype a]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (b : Bool) (Z : Configuration (nuclearFragment m ν b))
    (hk : 0 < k) (hNe : k ≤ (nuclearFragment m ν b).electrons)
    (u : i → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν b) Z k (u i))
    (z : a → i → ℂ) (α : a → ℝ) (l : FragmentChargeIndex m ν b k) (d : Fin 3 → ℕ) :
    Integrable (fun p : Positions k => (∑ h, α h * fragmentCoefficientDensity u (z h) p) *
      ∏ i, bodyFrameChargePosition m ν b Z p l i ^ d i) := by
  let K (p : Positions k) : ℝ := ∏ i, bodyFrameChargePosition m ν b Z p l i ^ d i
  let B := 1 + ‖Z.val‖
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hP : Continuous (fun p : Positions k => bodyFrameChargePosition m ν b Z p l) := by
    cases l with
    | inl j => exact continuous_const
    | inr j => exact continuous_apply j
  have hK : Continuous K := continuous_finset_prod _ fun i _ =>
    (((EuclideanSpace.proj i).continuous).comp hP).pow _
  have hGrowth (p : Positions k) : ‖K p‖ ≤ B ^ (∑ i, d i) * (1 + ‖p‖) ^ (∑ i, d i) := by
    have hNorm : ‖bodyFrameChargePosition m ν b Z p l‖ ≤ B * (1 + ‖p‖) := by
      cases l with
      | inl j =>
        change ‖Z.val j‖ ≤ B * (1 + ‖p‖)
        dsimp only [B]
        nlinarith only [norm_le_pi_norm Z.val j, norm_nonneg p, norm_nonneg Z.val,
          mul_nonneg (norm_nonneg Z.val) (norm_nonneg p)]
      | inr j =>
        change ‖p j‖ ≤ B * (1 + ‖p‖)
        dsimp only [B]
        nlinarith only [norm_le_pi_norm p j, norm_nonneg Z.val,
          mul_nonneg (norm_nonneg Z.val) (norm_nonneg p)]
    dsimp only [K]
    rw [norm_prod]
    calc
      _ ≤ ∏ i, (B * (1 + ‖p‖)) ^ d i := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le _ i).trans hNorm) _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum, mul_pow]
  exact integrable_mixedFragmentCoefficientDensity_smul_of_ground _ Z hk hNe u hu z α K hK
    (pow_nonneg hB _) _ hGrowth

section Product

variable {n : ℕ} {i j a b : Type*} [Fintype i] [Fintype j] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
  (z : a → i → ℂ) (w : b → j → ℂ) (α : a → ℝ) (β : b → ℝ) (k : Fin 6) (axis₀ : UnitSpatialSphere)
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v j))

local notation "Coeff" => mixedProductBodyFrameCoefficient m ν Z₁ Z₂ S u v z w α β k axis₀
local notation "X₀" => Positions S.card
local notation "Y₀" => Positions (n - S.card)
local notation "f" => (fun p : X₀ => ∑ h, α h * fragmentCoefficientDensity u (z h) p)
local notation "g" => (fun p : Y₀ => ∑ h, β h * fragmentCoefficientDensity v (w h) p)
local notation "q" => (fragmentPointCharge m ν false (n := S.card))
local notation "r" => (fragmentPointCharge m ν true (n := n - S.card))
local notation "x" => (bodyFrameChargePosition m ν false Z₁ (k := S.card))
local notation "y" => (bodyFrameChargePosition m ν true Z₂ (k := n - S.card))

include h₁ h₂ hNe₁ hNe₂ hu hv in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem mixedProductBodyFrameCoefficient_unrotated_integral (U V : SpatialSO3) :
    Coeff (U, V) =
      ∫ p : X₀ × Y₀, chargeCrossSum q r (fun i j => coulombMultipoleCoeff axis₀.val
        (toIsometry V (y p.2 j) - toIsometry U (x p.1 i)) k) * (f p.1 * g p.2) := by
  let A := toIsometry U
  let B := toIsometry V
  let Z₁' := rotateConfiguration (nuclearFragment m ν false) A Z₁
  let Z₂' := rotateConfiguration (nuclearFragment m ν true) B Z₂
  let u' (l : i) := rotateClosedForm S.card A (u l)
  let v' (l : j) := rotateClosedForm (n - S.card) B (v l)
  let f' (p : X₀) := ∑ h, α h * fragmentCoefficientDensity u' (z h) p
  let g' (p : Y₀) := ∑ h, β h * fragmentCoefficientDensity v' (w h) p
  let D := bodyFrameRotatePositions S.card (n - S.card) A B
  let K : X₀ × Y₀ → ℝ := bodyFrameCrossKernelSum m ν Z₁' Z₂' (fun d => coulombMultipoleCoeff axis₀.val d k)
  let F (p : X₀ × Y₀) := K p * (f' p.1 * g' p.2)
  have hu' (l : i) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁' _ (u' l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₁ A (u l) (hu l)
  have hv' (l : j) : IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂' _ (v' l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm _ Z₂ B (v l) (hv l)
  have hBase := bodyFrameMultipoleMatrixCoefficient_mixedProduct_eq_integral_of_ground
    m ν Z₁' Z₂' S u' v' z w α β k axis₀.val h₁ h₂ hNe₁ hNe₂ hu' hv'
  change Coeff (U,V) = ∫ p, F p ∂volume.prod volume at hBase
  rw [← Measure.volume_eq_prod] at hBase
  have hFst : ∀ᵐ p : X₀ × Y₀ ∂volume, f' (D p).1 = f p.1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (mixedFragmentCoefficientDensity_rotate_ae u z α A)
  have hSnd : ∀ᵐ p : X₀ × Y₀ ∂volume, g' (D p).2 = g p.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (mixedFragmentCoefficientDensity_rotate_ae v w β B)
  calc
    _ = ∫ p, F p := hBase
    _ = ∫ p, F (D p) :=
      ((measurePreserving_bodyFrameRotatePositions S.card (n - S.card) A B).integral_comp
        D.measurableEmbedding F).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hFst, hSnd] with p hp h'p
      change K (D p) * (f' (D p).1 * g' (D p).2) = _
      rw [hp, h'p]
      change bodyFrameCrossKernelSum m ν Z₁' Z₂' (fun d => coulombMultipoleCoeff axis₀.val d k) (D p) * _ = _
      rw [bodyFrameCrossKernelSum_rotate]
      rfl

include h₁ h₂ hNe₁ hNe₂ hu hv in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
/-- The actual mixed physical coefficient on the two labelled proper frames
is the restriction of one finite real polynomial in the 18 matrix entries.
The construction applies at every retained Coulomb order. -/
theorem mixedProductBodyFrameCoefficient_has_ambient_polynomial :
    ∃ P : MvPolynomial MixedReferenceMatrixIndex ℝ, ∀ U : SpatialSO3 × SpatialSO3,
      Coeff U = P.eval (mixedReferenceMatrixEntries U.1.val U.2.val) := by
  classical
  let K := mixedReferenceKernelPolynomial axis₀.val k
  have hTerm (i : FragmentChargeIndex m ν false S.card) (j : FragmentChargeIndex m ν true (n - S.card)) :=
    integrate_product_polynomial (μ := volume) (ν := volume) K
      (fun p l => x p i l) (fun p l => y p j l) f g
      (integrable_mixedBodyFrameCoordinateMonomial_of_ground m ν false Z₁ h₁ hNe₁ u hu z α i)
      (integrable_mixedBodyFrameCoordinateMonomial_of_ground m ν true Z₂ h₂ hNe₂ v hv w β j)
  choose P hP using hTerm
  refine ⟨∑ i, ∑ j, C (q i * r j) * P i j, fun U => ?_⟩
  let A := U.1.val
  let B := U.2.val
  let F (i : FragmentChargeIndex m ν false S.card) (j : FragmentChargeIndex m ν true (n - S.card))
      (p : X₀ × Y₀) := coulombMultipoleCoeff axis₀.val (toIsometry U.2 (y p.2 j) - toIsometry U.1 (x p.1 i)) k *
        (f p.1 * g p.2)
  have hEval (i) (j) (p : X₀ × Y₀) :
      K.eval (Sum.elim (mixedReferenceMatrixEntries A B)
        (Sum.elim (fun l => x p.1 i l) (fun l => y p.2 j l))) * (f p.1 * g p.2) = F i j p := by
    change (mixedReferenceKernelPolynomial axis₀.val k).eval _ * _ = _
    rw [eval_mixedReferenceKernelPolynomial]
    rfl
  have hInt (i) (j) : Integrable (F i j) (volume.prod volume) :=
    ((hP i j (mixedReferenceMatrixEntries A B)).1).congr (Eventually.of_forall (hEval i j))
  have hIntegral (i) (j) : (P i j).eval (mixedReferenceMatrixEntries A B) =
      ∫ p, F i j p ∂volume.prod volume :=
    ((hP i j (mixedReferenceMatrixEntries A B)).2).trans (integral_congr_ae (Eventually.of_forall (hEval i j)))
  have hKernel (p : X₀ × Y₀) :
      chargeCrossSum q r (fun i j => coulombMultipoleCoeff axis₀.val
        (toIsometry U.2 (y p.2 j) - toIsometry U.1 (x p.1 i)) k) * (f p.1 * g p.2) =
        ∑ i, ∑ j, (q i * r j) * F i j p := by
    unfold chargeCrossSum
    simp only [Finset.sum_mul, F]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [mixedProductBodyFrameCoefficient_unrotated_integral m ν Z₁ Z₂ S u v z w α β k axis₀
    h₁ h₂ hNe₁ hNe₂ hu hv U.1 U.2, Measure.volume_eq_prod]
  change (∫ p : X₀ × Y₀, _ ∂volume.prod volume) =
    (∑ i, ∑ j, C (q i * r j) * P i j).eval (mixedReferenceMatrixEntries A B)
  simp only [hKernel, map_sum, map_mul, eval_C, hIntegral]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => (hInt i j).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => (hInt i j).const_mul _)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private theorem analyticOnNhd_mixedReferenceMatrixPolynomial (P : MvPolynomial MixedReferenceMatrixIndex ℝ) :
    AnalyticOnNhd ℝ (fun W : M × M => P.eval (mixedReferenceMatrixEntries W.1 W.2)) univ := by
  have hEntry (i : Fin 3 × Fin 3) :
      AnalyticOnNhd ℝ (fun D : M => D i.1 i.2) univ := by
    let row : M →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => Fin 3 → ℝ) i.1
    let col : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i.2
    exact (col.comp row).analyticOnNhd univ
  have hVar (i : MixedReferenceMatrixIndex) :
      AnalyticOnNhd ℝ (fun W : M × M => mixedReferenceMatrixEntries W.1 W.2 i) univ := by
    cases i with
    | inl i => exact fun W _ => (hEntry i W.1 (mem_univ _)).comp analyticAt_fst
    | inr i => exact fun W _ => (hEntry i W.2 (mem_univ _)).comp analyticAt_snd
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticOnNhd_const (v := c) (s := (univ : Set (M × M))))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, eval_X] using hP.mul (hVar i)

include h₁ h₂ hNe₁ hNe₂ hu hv in
/-- The literal physical reference coefficient has a real-analytic extension
to all ambient pairs of matrices, with no lower-moment assumptions. -/
theorem mixedProductBodyFrameCoefficient_has_analytic_extension :
    ∃ H : M × M → ℝ, AnalyticOnNhd ℝ H univ ∧
      ∀ U : SpatialSO3 × SpatialSO3, Coeff U = H (U.1.val, U.2.val) := by
  obtain ⟨P, hP⟩ := mixedProductBodyFrameCoefficient_has_ambient_polynomial
    m ν Z₁ Z₂ S u v z w α β k axis₀ h₁ h₂ hNe₁ hNe₂ hu hv
  exact ⟨fun W => P.eval (mixedReferenceMatrixEntries W.1 W.2), analyticOnNhd_mixedReferenceMatrixPolynomial P, hP⟩

end Product

end Isomerization
