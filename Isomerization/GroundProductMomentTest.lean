import Isomerization.GroundCubicAngularFlow

open MeasureTheory
open scoped BigOperators ComplexConjugate

noncomputable section
namespace Isomerization

private def groundMomentTestSpinEntry {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Positions k → E) (L : E →L[ℝ] ℝ)
    (u v : sobolevGraphClosure k) (s : Spins k) : ℂ :=
  ∫ x, conj (u.val (s, none) x) * v.val (s, none) x * (L (K x) : ℂ)

/-- The spin-summed compression of a real linear test on a fragment moment. -/
def compressedFragmentRealMomentTest {k : ℕ} {a E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : Positions k → E) (L : E →L[ℝ] ℝ)
    (u : a → sobolevGraphClosure k) : Matrix a a ℂ :=
  fun i j => ∑ s, groundMomentTestSpinEntry K L (u i) (u j) s

private theorem groundWeightedMomentTest_components
    {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (m : Molecule) (Y : Configuration m) (hk : 0 < k) (hkN : k ≤ m.electrons)
    (u v : sobolevGraphClosure k) (hu : IsClosedFragmentGroundMinimizer m Y k u)
    (hv : IsClosedFragmentGroundMinimizer m Y k v) (s : Spins k) (b c : ℂ)
    (K : Positions k → E) (L : E →L[ℝ] ℝ) (hK : Continuous K) {C : ℝ} (hC : 0 ≤ C)
    (d : ℕ) (hGrowth : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d) :
    let w (x : Positions k) := conj (b * u.val (s, none) x) * (c * v.val (s, none) x)
    let a := conj b * groundMomentTestSpinEntry K L u v s * c
    L (∫ x, (w x).re • K x) = a.re ∧ L (∫ x, (w x).im • K x) = a.im := by
  intro w a
  let f (x : Positions k) := w x * (L (K x) : ℂ)
  have h := integrable_ground_weighted_multipole m Y hk hkN u v hu hv s b c K hK hC d hGrowth
  have hRe (x : Positions k) : L ((w x).re • K x) = (f x).re := by
    simp [f, Complex.mul_re, mul_comm]
  have hIm (x : Positions k) : L ((w x).im • K x) = (f x).im := by
    simp [f, Complex.mul_im, mul_comm]
  have hInt : Integrable f := Integrable.re_im_iff.mp
    ⟨(L.integrable_comp h.1).congr (ae_of_all _ hRe), (L.integrable_comp h.2).congr (ae_of_all _ hIm)⟩
  have hFactor : (∫ x, f x) = a := by
    unfold a groundMomentTestSpinEntry
    rw [← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [f, w, map_mul]; ring)
  constructor
  · rw [← hFactor]
    change L (∫ x, (w x).re • K x) = Complex.reCLM (∫ x, f x)
    rw [← Complex.reCLM.integral_comp_comm hInt, ← L.integral_comp_comm h.1]
    exact integral_congr_ae (ae_of_all _ hRe)
  · rw [← hFactor]
    change L (∫ x, (w x).im • K x) = Complex.imCLM (∫ x, f x)
    rw [← Complex.imCLM.integral_comp_comm hInt, ← L.integral_comp_comm h.2]
    exact integral_congr_ae (ae_of_all _ hIm)

set_option maxHeartbeats 5500000 in
/-- Separate real tests of the unchanged weighted moment arrays give the
exact product-space expectation of the two fragment compressions. -/
theorem bodyFrameWeightedMomentArray_separatedTest_eq_compressed
    {n : ℕ} {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m₁ m₂ : Molecule) (Z₁ : Configuration m₁) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (K : Positions S.card → E) (J : Positions (n - S.card) → F)
    (L : E →L[ℝ] ℝ) (R : F →L[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card) (hNe₁ : S.card ≤ m₁.electrons) (hNe₂ : n - S.card ≤ m₂.electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v i))
    (d₁ d₂ : ℕ)
    (hK : Continuous K ∧ ∃ C ≥ 0, ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ d₁)
    (hJ : Continuous J ∧ ∃ C ≥ 0, ∀ y, ‖J y‖ ≤ C * (1 + ‖y‖) ^ d₂) :
    let κ := Spins n × (ι × ι)
    let f (i : κ) := bodyFrameProductWeightLeft S u z z' i.1 i.2
    let g (i : κ) := bodyFrameProductWeightRight S v i.1 i.2
    let A := compressedFragmentRealMomentTest K L u
    let B := compressedFragmentRealMomentTest J R v
    (∑ l : κ ⊕ κ, L (weightedMomentArray K f 1 l) * R (weightedMomentArray J g (-1) l)) =
      ∑ i, ∑ j, (conj (z i) * A i j * z' j * B i j).re := by
  intro κ f g A B
  let spin := electronicClusterSpinSplit S
  let a (s : Spins S.card) (ij : ι × ι) :=
    conj (z ij.1) * groundMomentTestSpinEntry K L (u ij.1) (u ij.2) s * z' ij.2
  let b (t : Spins (n - S.card)) (ij : ι × ι) := groundMomentTestSpinEntry J R (v ij.1) (v ij.2) t
  obtain ⟨hContK, C, hC, hGrowthK⟩ := hK
  obtain ⟨hContJ, B₀, hB₀, hGrowthJ⟩ := hJ
  have hL (i : κ) := groundWeightedMomentTest_components m₁ Z₁ h₁ hNe₁ _ _ (hu i.2.1) (hu i.2.2)
    (spin i.1).1 (z i.2.1) (z' i.2.2) K L hContK hC d₁ hGrowthK
  have hR (i : κ) := groundWeightedMomentTest_components m₂ Z₂ h₂ hNe₂ _ _ (hv i.2.1) (hv i.2.2)
    (spin i.1).2 1 1 J R hContJ hB₀ d₂ hGrowthJ
  have hLR (i : κ) : L (weightedMomentArray K f 1 (.inl i)) = (a (spin i.1).1 i.2).re := (hL i).1
  have hLI (i : κ) : L (weightedMomentArray K f 1 (.inr i)) = (a (spin i.1).1 i.2).im := by
    simpa only [weightedMomentArray, Sum.elim_inr, one_smul] using (hL i).2
  have hRR (i : κ) : R (weightedMomentArray J g (-1) (.inl i)) = (b (spin i.1).2 i.2).re := by
    simpa only [g, b, bodyFrameProductWeightRight, one_mul, map_one, mul_one] using (hR i).1
  have hRI (i : κ) : R (weightedMomentArray J g (-1) (.inr i)) = -(b (spin i.1).2 i.2).im := by
    simp only [weightedMomentArray, Sum.elim_inr, neg_smul, one_smul, map_neg]
    congr 1
    simpa only [g, b, bodyFrameProductWeightRight, one_mul, map_one, mul_one] using (hR i).2
  rw [Fintype.sum_sum_type]
  simp only [hLR, hLI, hRR, hRI, mul_neg, ← Finset.sum_add_distrib, ← sub_eq_add_neg, ← Complex.mul_re]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Fintype.sum_prod_type (fun ij : ι × ι => (conj (z ij.1) * A ij.1 ij.2 * z' ij.2 * B ij.1 ij.2).re)]
  apply Finset.sum_congr rfl
  intro ij _
  rw [← Complex.re_sum, ← spin.symm.sum_comp]
  simp only [spin.apply_symm_apply, Fintype.sum_prod_type, a, b, A, B, compressedFragmentRealMomentTest,
    ← Finset.mul_sum, ← Finset.sum_mul]

end Isomerization
