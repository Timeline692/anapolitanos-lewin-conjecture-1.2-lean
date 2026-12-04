import Isomerization.DispersionStrictPositivity

open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace

noncomputable section
namespace Isomerization

/-- At a nonzero multiplier value, varying one electron in the first fragment
can scale the whole dipole interaction to first order. -/
theorem fderiv_productDipoleMultiplier_ne_of_value_ne {n : ℕ} (S : Finset (Fin n))
    (hn : 0 < S.card) (e d₁ d₂ : Spatial) (x : Positions n)
    (hx : productDipoleMultiplier S e d₁ d₂ x ≠ 0) :
    fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x ≠ 0 := by
  classical
  let i : Fin S.card := ⟨0, hn⟩
  let D := d₁ - ∑ j, (electronicClusterFinSplit S x).1 j
  let u : Positions S.card := Pi.single i (-D)
  let v : Positions n := (electronicClusterFinSplit S).symm (u, 0)
  let line (t : ℝ) := x + t • v
  have hLeft (t : ℝ) (j : Fin S.card) :
      (electronicClusterFinSplit S (line t)).1 j =
        (electronicClusterFinSplit S x).1 j + t • u j := by
    obtain ⟨j, rfl⟩ := (clusterInsideIndex S).surjective j
    simp only [line, electronicClusterFinSplit_left, Pi.add_apply, Pi.smul_apply, v,
      electronicClusterFinSplit_symm_inside]
  have hRight (t : ℝ) (j : Fin (n - S.card)) :
      (electronicClusterFinSplit S (line t)).2 j = (electronicClusterFinSplit S x).2 j := by
    obtain ⟨j, rfl⟩ := (clusterOutsideIndex S).surjective j
    simp only [line, electronicClusterFinSplit_right, Pi.add_apply, Pi.smul_apply, v,
      electronicClusterFinSplit_symm_outside, Pi.zero_apply, smul_zero, add_zero]
  have hSum (t : ℝ) :
      ∑ j, (electronicClusterFinSplit S (line t)).1 j =
        (∑ j, (electronicClusterFinSplit S x).1 j) + t • (-D) := by
    simp only [hLeft, Finset.sum_add_distrib, ← Finset.smul_sum]
    have hu : ∑ j, u j = -D := by simp [u]
    rw [hu]
  have hDipole (t : ℝ) :
      d₁ - ∑ j, (electronicClusterFinSplit S (line t)).1 j = (1 + t) • D := by
    rw [hSum, smul_neg, add_smul, one_smul]
    dsimp only [D]
    abel
  have hScale (t : ℝ) :
      productDipoleMultiplier S e d₁ d₂ (line t) =
        (1 + t) * productDipoleMultiplier S e d₁ d₂ x := by
    simp only [productDipoleMultiplier, electronicDipoleInteraction, hDipole, hRight,
      dipoleDipoleCoefficient, real_inner_smul_left, real_inner_smul_right]
    dsimp only [D]
    ring
  have hLine : HasDerivAt line v 0 := by
    simpa only [line, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF := ((contDiff_productDipoleMultiplier S e d₁ d₂).differentiable (by simp) x).hasFDerivAt
  have hAlong := HasFDerivAt.comp_hasDerivAt_of_eq 0 hF hLine (by simp [line])
  have hAffine : HasDerivAt (fun t : ℝ => (1 + t) * productDipoleMultiplier S e d₁ d₂ x)
      (productDipoleMultiplier S e d₁ d₂ x) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const
      (productDipoleMultiplier S e d₁ d₂ x)
  have hDeriv : fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x v =
      productDipoleMultiplier S e d₁ d₂ x := by
    have hEq : productDipoleMultiplier S e d₁ d₂ ∘ line =
        fun t => (1 + t) * productDipoleMultiplier S e d₁ d₂ x := funext hScale
    rw [hEq] at hAlong
    exact hAlong.unique hAffine
  intro hzero
  apply hx
  rw [← hDeriv, hzero]
  rfl

/-- The gradient of the actual product dipole multiplier is nonzero almost
everywhere for a unit axis and two occupied fragments. -/
theorem ae_fderiv_productDipoleMultiplier_ne {n : ℕ} (S : Finset (Fin n))
    (hn : 0 < S.card) (hk : 0 < n - S.card) (e d₁ d₂ : Spatial) (he : ‖e‖ = 1) :
    ∀ᵐ x ∂volume, fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x ≠ 0 :=
  (ae_productDipoleMultiplier_ne S hn hk e d₁ d₂ he 0).mono
    (fun x => fderiv_productDipoleMultiplier_ne_of_value_ne S hn e d₁ d₂ x)

private theorem integral_weighted_state_sq_pos {n : ℕ} (g : Positions n → ℝ)
    (hg : ∀ᵐ x ∂volume, 0 < g x)
    (ψ : Positions n → ℂ) (hψ : ¬ (ψ =ᵐ[volume] 0))
    (hi : Integrable (fun x => g x * ‖ψ x‖ ^ 2)) :
    0 < ∫ x, g x * ‖ψ x‖ ^ 2 := by
  have hNonnegative : 0 ≤ᵐ[volume] (fun x => g x * ‖ψ x‖ ^ 2) :=
    hg.mono (fun x hx => mul_nonneg hx.le (sq_nonneg ‖ψ x‖))
  refine lt_of_le_of_ne (integral_nonneg_of_ae hNonnegative) (Ne.symm ?_)
  intro h
  have hZero := (integral_eq_zero_iff_of_nonneg_ae hNonnegative hi).mp h
  apply hψ
  filter_upwards [hZero, hg] with x hx hWeight
  exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hx).resolve_left hWeight.ne'))

/-- An integrable squared dipole gradient has a strictly positive integral
against the squared modulus of any nonzero state. -/
theorem productDipoleMultiplier_gradient_sq_integral_pos {n : ℕ} (S : Finset (Fin n))
    (hn : 0 < S.card) (hk : 0 < n - S.card) (e d₁ d₂ : Spatial) (he : ‖e‖ = 1)
    (ψ : Positions n → ℂ) (hψ : ¬ (ψ =ᵐ[volume] 0))
    (hi : Integrable (fun x => ‖fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x‖ ^ 2 * ‖ψ x‖ ^ 2)) :
    0 < ∫ x, ‖fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x‖ ^ 2 * ‖ψ x‖ ^ 2 :=
  integral_weighted_state_sq_pos _
    ((ae_fderiv_productDipoleMultiplier_ne S hn hk e d₁ d₂ he).mono
      (fun _ hx => pow_pos (norm_pos_iff.mpr hx) 2)) ψ hψ hi

/-- Hilbert-space form of the strictly positive gradient integral. -/
theorem productDipoleMultiplier_gradient_sq_integral_L2_pos {n : ℕ} (S : Finset (Fin n))
    (hn : 0 < S.card) (hk : 0 < n - S.card) (e d₁ d₂ : Spatial) (he : ‖e‖ = 1)
    (ψ : SpinorL2 n) (hψ : ψ ≠ 0)
    (hi : Integrable (fun x => ‖fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x‖ ^ 2 * ‖ψ x‖ ^ 2)) :
    0 < ∫ x, ‖fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  refine productDipoleMultiplier_gradient_sq_integral_pos S hn hk e d₁ d₂ he ψ ?_ hi
  intro h
  exact hψ (Lp.ext (h.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)).symm))

private theorem coordinate_squares_pos_of_ne {n : ℕ} (T : Positions n →L[ℝ] ℝ) (hT : T ≠ 0) :
    0 < ∑ i, ∑ j : Fin 3, (T (coordinateDirection i j)) ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm ?_)
  intro hZero
  have hEntry (i : Fin n) (j : Fin 3) : T (coordinateDirection i j) = 0 := by
    have hInner : (T (coordinateDirection i j)) ^ 2 ≤ ∑ j : Fin 3, (T (coordinateDirection i j)) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (T (coordinateDirection i k))) (Finset.mem_univ j)
    have hOuter : (∑ j : Fin 3, (T (coordinateDirection i j)) ^ 2) ≤
        ∑ i, ∑ j : Fin 3, (T (coordinateDirection i j)) ^ 2 :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => sq_nonneg (T (coordinateDirection l k)))
        (Finset.mem_univ i)
    exact pow_eq_zero (le_antisymm ((hInner.trans hOuter).trans_eq hZero) (sq_nonneg _))
  apply hT
  apply ContinuousLinearMap.ext
  intro v
  have hExpand : (∑ ij : Fin n × Fin 3, v ij.1 ij.2 • coordinateDirection ij.1 ij.2) = v := by
    rw [Fintype.sum_prod_type]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, coordinateDirection]
    rw [Finset.sum_eq_single i]
    · simpa only [Pi.single_eq_same, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v i)
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji.symm]
    · simp
  change T v = 0
  rw [← hExpand, map_sum]
  simp [hEntry]

/-- The squared coordinate gradient in the Coulomb kinetic form. -/
def productDipoleMultiplierGradientSq {n : ℕ} (S : Finset (Fin n)) (e d₁ d₂ : Spatial)
    (x : Positions n) : ℝ :=
  ∑ i, ∑ j : Fin 3, (fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x (coordinateDirection i j)) ^ 2

theorem productDipoleMultiplierGradientSq_nonneg {n : ℕ} (S : Finset (Fin n))
    (e d₁ d₂ : Spatial) (x : Positions n) : 0 ≤ productDipoleMultiplierGradientSq S e d₁ d₂ x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ae_productDipoleMultiplierGradientSq_pos {n : ℕ} (S : Finset (Fin n))
    (hn : 0 < S.card) (hk : 0 < n - S.card) (e d₁ d₂ : Spatial) (he : ‖e‖ = 1) :
    ∀ᵐ x ∂volume, 0 < productDipoleMultiplierGradientSq S e d₁ d₂ x :=
  (ae_fderiv_productDipoleMultiplier_ne S hn hk e d₁ d₂ he).mono
    (fun _ hx => coordinate_squares_pos_of_ne _ hx)

/-- The exact spin-summed Coulomb gradient integral is strictly positive
for a nonzero ambient state whenever its spin terms are integrable. -/
theorem productDipoleMultiplier_coordinateGradient_sq_integral_ambient_pos
    {n : ℕ} (S : Finset (Fin n)) (hn : 0 < S.card) (hk : 0 < n - S.card)
    (e d₁ d₂ : Spatial) (he : ‖e‖ = 1) (ψ : FermionAmbientL2 n) (hψ : ψ ≠ 0)
    (hi : ∀ s, Integrable (fun x => productDipoleMultiplierGradientSq S e d₁ d₂ x * ‖ψ s x‖ ^ 2)) :
    0 < ∑ s, ∫ x, productDipoleMultiplierGradientSq S e d₁ d₂ x * ‖ψ s x‖ ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, ψ s ≠ 0 := by
    by_contra! h
    exact hψ (PiLp.ext h)
  have hState : ¬ ((ψ s : Positions n → ℂ) =ᵐ[volume] 0) := by
    intro h
    exact hs (Lp.ext (h.trans (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)).symm))
  have hTerm := integral_weighted_state_sq_pos _
    (ae_productDipoleMultiplierGradientSq_pos S hn hk e d₁ d₂ he) (ψ s) hState (hi s)
  exact hTerm.trans_le (Finset.single_le_sum
    (fun t _ => integral_nonneg (fun x => mul_nonneg
      (productDipoleMultiplierGradientSq_nonneg S e d₁ d₂ x) (sq_nonneg ‖ψ t x‖)))
    (Finset.mem_univ s))

end Isomerization
