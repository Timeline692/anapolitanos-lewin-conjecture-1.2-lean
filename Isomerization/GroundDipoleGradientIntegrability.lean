import Isomerization.GroundDipoleMultiplierGradient

open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace

noncomputable section
namespace Isomerization

private theorem sum_electronicClusterFinSplit_fst {n : ℕ} (S : Finset (Fin n)) (x : Positions n) :
    (∑ i, (electronicClusterFinSplit S x).1 i) = ∑ i ∈ S, x i := by
  rw [← Equiv.sum_comp (clusterInsideIndex S)]
  simp only [electronicClusterFinSplit_left]
  rw [Finset.univ_eq_attach, Finset.sum_attach]

private theorem sum_electronicClusterFinSplit_snd {n : ℕ} (S : Finset (Fin n)) (x : Positions n) :
    (∑ i, (electronicClusterFinSplit S x).2 i) = ∑ i ∈ Sᶜ, x i := by
  let c : (Sᶜ : Finset (Fin n)) ≃ {i : Fin n // i ∉ S} := Equiv.setCongr S.coe_compl
  rw [← Equiv.sum_comp (c.trans (clusterOutsideIndex S))]
  simp only [Equiv.trans_apply, electronicClusterFinSplit_right]
  change (∑ i : (Sᶜ : Finset (Fin n)), x i) = _
  rw [Finset.univ_eq_attach, Finset.sum_attach]

private theorem sum_add_smul_coordinateDirection {n : ℕ} (S : Finset (Fin n))
    (x : Positions n) (i : Fin n) (j : Fin 3) (t : ℝ) :
    (∑ l ∈ S, (x + t • coordinateDirection i j) l) =
      (∑ l ∈ S, x l) + t • (if i ∈ S then EuclideanSpace.single j (1 : ℝ) else 0) := by
  simp [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
    coordinateDirection, Pi.single_apply, Finset.sum_ite_eq']

/-- A derivative in one electron coordinate couples its unit displacement
to the total dipole of the other fragment. -/
theorem fderiv_productDipoleMultiplier_coordinateDirection {n : ℕ}
    (S : Finset (Fin n)) (e d₁ d₂ : Spatial) (x : Positions n) (i : Fin n) (j : Fin 3) :
    fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x (coordinateDirection i j) =
      if i ∈ S then
        dipoleDipoleCoefficient e (-EuclideanSpace.single j 1)
          (d₂ - ∑ l, (electronicClusterFinSplit S x).2 l)
      else
        dipoleDipoleCoefficient e (d₁ - ∑ l, (electronicClusterFinSplit S x).1 l)
          (-EuclideanSpace.single j 1) := by
  let a : Spatial := EuclideanSpace.single j 1
  let W := productDipoleMultiplier S e d₁ d₂
  let line (t : ℝ) := x + t • coordinateDirection i j
  let w := if i ∈ S then
      dipoleDipoleCoefficient e (-a) (d₂ - ∑ l, (electronicClusterFinSplit S x).2 l)
    else dipoleDipoleCoefficient e (d₁ - ∑ l, (electronicClusterFinSplit S x).1 l) (-a)
  have hLeft (t : ℝ) : (∑ l, (electronicClusterFinSplit S (line t)).1 l) =
      (∑ l, (electronicClusterFinSplit S x).1 l) + t • (if i ∈ S then a else 0) := by
    simpa only [line, a, sum_electronicClusterFinSplit_fst] using
      sum_add_smul_coordinateDirection S x i j t
  have hRight (t : ℝ) : (∑ l, (electronicClusterFinSplit S (line t)).2 l) =
      (∑ l, (electronicClusterFinSplit S x).2 l) + t • (if i ∈ S then 0 else a) := by
    rw [sum_electronicClusterFinSplit_snd, sum_electronicClusterFinSplit_snd,
      show line t = x + t • coordinateDirection i j by rfl, sum_add_smul_coordinateDirection]
    by_cases hi : i ∈ S <;> simp [a, hi]
  have hAffine : W ∘ line = fun t => W x + t * w := by
    funext t
    simp only [Function.comp_apply, W, productDipoleMultiplier, electronicDipoleInteraction,
      hLeft, hRight, w]
    by_cases hi : i ∈ S <;>
      simp only [hi, if_true, if_false, smul_zero, add_zero, sub_add_eq_sub_sub,
        dipoleDipoleCoefficient, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, inner_neg_left, inner_neg_right] <;> ring
  have hLine : HasDerivAt line (coordinateDirection i j) 0 := by
    simpa only [line, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateDirection i j)).const_add x
  have hF : HasFDerivAt W (fderiv ℝ W x) x :=
    ((contDiff_productDipoleMultiplier S e d₁ d₂).differentiable (by simp) x).hasFDerivAt
  have hAlong := HasFDerivAt.comp_hasDerivAt_of_eq 0 hF hLine (by simp [line])
  rw [hAffine] at hAlong
  exact hAlong.unique (by simpa only [one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add (W x))

/-- Each coordinate derivative of the dipole multiplier grows at most
linearly in the opposite cluster coordinates. -/
theorem norm_fderiv_productDipoleMultiplier_coordinateDirection_le {n : ℕ}
    (S : Finset (Fin n)) (e d₁ d₂ : Spatial) (x : Positions n) (i : Fin n) (j : Fin 3) :
    ‖fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x (coordinateDirection i j)‖ ≤
      (1 + 3 * ‖e‖ ^ 2) * (if i ∈ S then
        ‖d₂‖ + ((n - S.card : ℕ) : ℝ) * ‖(electronicClusterFinSplit S x).2‖
      else ‖d₁‖ + (S.card : ℝ) * ‖(electronicClusterFinSplit S x).1‖) := by
  rw [fderiv_productDipoleMultiplier_coordinateDirection]
  by_cases hi : i ∈ S
  · simpa [hi, electronicDipoleInteraction, EuclideanSpace.norm_single] using
      norm_electronicDipoleInteraction_bound e (-EuclideanSpace.single j 1) d₂
        (0 : Positions 0) (electronicClusterFinSplit S x).2
  · simpa [hi, electronicDipoleInteraction, EuclideanSpace.norm_single] using
      norm_electronicDipoleInteraction_bound e d₁ (-EuclideanSpace.single j 1)
        (electronicClusterFinSplit S x).1 (0 : Positions 0)

/-- The coordinate derivative is the difference of dipole multipliers
after shifting the constant dipole of the varied fragment. -/
theorem fderiv_productDipoleMultiplier_coordinateDirection_eq_shift_sub {n : ℕ}
    (S : Finset (Fin n)) (e d₁ d₂ : Spatial) (x : Positions n) (i : Fin n) (j : Fin 3) :
    fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x (coordinateDirection i j) =
      productDipoleMultiplier S e
        (d₁ - if i ∈ S then EuclideanSpace.single j 1 else 0)
        (d₂ - if i ∈ S then 0 else EuclideanSpace.single j 1) x -
      productDipoleMultiplier S e d₁ d₂ x := by
  rw [fderiv_productDipoleMultiplier_coordinateDirection]
  by_cases hi : i ∈ S <;>
    simp only [hi, if_true, if_false, sub_zero, productDipoleMultiplier, electronicDipoleInteraction,
      dipoleDipoleCoefficient, inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right] <;> ring

set_option maxHeartbeats 2500000 in
/-- The exact Coulomb coordinate-gradient weight of the product dipole
multiplier is integrable against every spin density in the full ground span. -/
theorem integrable_productDipoleMultiplierGradientSq_fullProductAmbientGroundSpan {n : ℕ}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn : 0 < S.card) (hk : 0 < n - S.card)
    (hnZ : S.card ≤ m₁.electrons) (hkZ : n - S.card ≤ m₂.electrons)
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (e d₁ d₂ : Spatial) (q : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) (s : Spins n) :
    Integrable (fun x => productDipoleMultiplierGradientSq S e d₁ d₂ x * ‖q.val s x‖ ^ 2) := by
  obtain ⟨g, _, hg⟩ := exists_physical_productDipole_source
    m₁ Y₁ m₂ Y₂ S hn hk hnZ hkZ hb₁ hb₂ e d₁ d₂ q
  simp only [productDipoleMultiplierGradientSq, Finset.sum_mul]
  refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
  let dLeft := d₁ - if i ∈ S then EuclideanSpace.single j 1 else 0
  let dRight := d₂ - if i ∈ S then 0 else EuclideanSpace.single j 1
  obtain ⟨g', _, hg'⟩ := exists_physical_productDipole_source
    m₁ Y₁ m₂ Y₂ S hn hk hnZ hkZ hb₁ hb₂ e dLeft dRight q
  refine (spinorL2_integrable_norm_sq (g' s - g s)).congr ?_
  filter_upwards [Lp.coeFn_sub (g' s) (g s), hg' s, hg s] with x hSub hShift hBase
  rw [hSub, Pi.sub_apply, hShift, hBase, ← sub_smul]
  have hDeriv : fderiv ℝ (productDipoleMultiplier S e d₁ d₂) x (coordinateDirection i j) =
      productDipoleMultiplier S e dLeft dRight x - productDipoleMultiplier S e d₁ d₂ x :=
    fderiv_productDipoleMultiplier_coordinateDirection_eq_shift_sub S e d₁ d₂ x i j
  rw [← hDeriv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The exact Coulomb gradient contribution is strictly positive at every
nonzero vector of the full physical product ground span. -/
theorem productDipoleMultiplier_coordinateGradient_sq_integral_ground_pos {n : ℕ}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn : 0 < S.card) (hk : 0 < n - S.card)
    (hnZ : S.card ≤ m₁.electrons) (hkZ : n - S.card ≤ m₂.electrons)
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (e d₁ d₂ : Spatial) (he : ‖e‖ = 1)
    (q : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) (hq : q ≠ 0) :
    0 < ∑ s, ∫ x, productDipoleMultiplierGradientSq S e d₁ d₂ x * ‖q.val s x‖ ^ 2 :=
  productDipoleMultiplier_coordinateGradient_sq_integral_ambient_pos S hn hk e d₁ d₂ he
    q.val (fun h => hq (Subtype.ext h))
    (integrable_productDipoleMultiplierGradientSq_fullProductAmbientGroundSpan
      m₁ Y₁ m₂ Y₂ S hn hk hnZ hkZ hb₁ hb₂ e d₁ d₂ q)

end Isomerization
