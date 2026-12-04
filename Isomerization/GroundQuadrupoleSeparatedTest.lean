import Isomerization.GroundQuarticAngular
import Isomerization.PositiveCompressedMomentPair
import Isomerization.CoulombQuadrupoleInjectivity

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.Elementwise ComplexConjugate ComplexOrder

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ

private def fragmentQuadrupoleSpinEntry {k : ℕ}
    (K : Positions k → M) (L : M →ₗ[ℝ] ℝ)
    (u v : sobolevGraphClosure k) (s : Spins k) : ℂ :=
  ∫ x, conj (u.val (s, none) x) * v.val (s, none) x * (L (K x) : ℂ)

/-- The compressed real linear quadrupole combination in a fragment basis. -/
def compressedFragmentQuadrupoleTest {k : ℕ} {a : Type*}
    (K : Positions k → M) (L : M →ₗ[ℝ] ℝ)
    (u : a → sobolevGraphClosure k) : Matrix a a ℂ :=
  fun i j => ∑ s : Spins k, fragmentQuadrupoleSpinEntry K L (u i) (u j) s

/-- Real observables give Hermitian compressed matrices. -/
theorem compressedFragmentQuadrupoleTest_isHermitian {k : ℕ} {a : Type*}
    (K : Positions k → M) (L : M →ₗ[ℝ] ℝ) (u : a → sobolevGraphClosure k) :
    (compressedFragmentQuadrupoleTest K L u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (∑ s, fragmentQuadrupoleSpinEntry K L (u j) (u i) s) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold fragmentQuadrupoleSpinEntry
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by simp [map_mul, mul_comm]

private theorem groundWeightedQuadrupoleTest_components
    {k : ℕ} (m : Molecule) (Y : Configuration m) (hk : 0 < k) (hkN : k ≤ m.electrons)
    (u v : sobolevGraphClosure k) (hu : IsClosedFragmentGroundMinimizer m Y k u)
    (hv : IsClosedFragmentGroundMinimizer m Y k v) (s : Spins k)
    (b c : ℂ) (K : Positions k → M) (L : M →ₗ[ℝ] ℝ) (hK : Continuous K)
    {C : ℝ} (hC : 0 ≤ C) (hGrowth : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ 2) :
    let w (x : Positions k) := conj (b * u.val (s, none) x) * (c * v.val (s, none) x)
    let a := conj b * fragmentQuadrupoleSpinEntry K L u v s * c
    L (∫ x, (w x).re • K x) = a.re ∧ L (∫ x, (w x).im • K x) = a.im := by
  let w (x : Positions k) := conj (b * u.val (s, none) x) * (c * v.val (s, none) x)
  let f (x : Positions k) := w x * (L (K x) : ℂ)
  let L' := L.toContinuousLinearMap
  have h := integrable_ground_weighted_multipole m Y hk hkN u v hu hv s b c K hK hC 2 hGrowth
  have hReal (x : Positions k) : L' ((w x).re • K x) = (f x).re := by
    simp [f, L', Complex.mul_re, mul_comm]
  have hImag (x : Positions k) : L' ((w x).im • K x) = (f x).im := by
    simp [f, L', Complex.mul_im, mul_comm]
  have hInt : Integrable f := by
    apply Integrable.re_im_iff.mp
    constructor
    · exact (L'.integrable_comp h.1).congr (ae_of_all _ hReal)
    · exact (L'.integrable_comp h.2).congr (ae_of_all _ hImag)
  have hFactor : (∫ x, f x) = conj b * fragmentQuadrupoleSpinEntry K L u v s * c := by
    unfold fragmentQuadrupoleSpinEntry
    rw [← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [f, w, map_mul]; ring)
  constructor
  · rw [← hFactor]
    change L' (∫ x, (w x).re • K x) = Complex.reCLM (∫ x, f x)
    rw [← Complex.reCLM.integral_comp_comm hInt, ← L'.integral_comp_comm h.1]
    exact integral_congr_ae (ae_of_all _ hReal)
  · rw [← hFactor]
    change L' (∫ x, (w x).im • K x) = Complex.imCLM (∫ x, f x)
    rw [← Complex.imCLM.integral_comp_comm hInt, ← L'.integral_comp_comm h.2]
    exact integral_congr_ae (ae_of_all _ hImag)

set_option maxHeartbeats 1600000 in
/-- Compression commutes with real linear combinations of body quadrupole tests. -/
theorem compressedFragmentQuadrupoleTest_sum
    {k : ℕ} {a ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (hk : 0 < k) (hkN : k ≤ m.electrons)
    (u : a → sobolevGraphClosure k) (hu : ∀ i, IsClosedFragmentGroundMinimizer m Y k (u i))
    (K : Positions k → M) (hK : Continuous K) {C : ℝ} (hC : 0 ≤ C)
    (hGrowth : ∀ x, ‖K x‖ ≤ C * (1 + ‖x‖) ^ 2)
    (c : ι → ℝ) (L : ι → M →ₗ[ℝ] ℝ) :
    compressedFragmentQuadrupoleTest K (∑ l, c l • L l) u =
      ∑ l, c l • compressedFragmentQuadrupoleTest K (L l) u := by
  ext i j : 1
  simp only [compressedFragmentQuadrupoleTest, Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hEntry (T : M →ₗ[ℝ] ℝ) :=
    groundWeightedQuadrupoleTest_components m Y hk hkN (u i) (u j) (hu i) (hu j)
      s 1 1 K T hK hC hGrowth
  have hRe (T : M →ₗ[ℝ] ℝ) : (fragmentQuadrupoleSpinEntry K T (u i) (u j) s).re =
      T (∫ x, (conj ((u i).val (s, none) x) * (u j).val (s, none) x).re • K x) :=
    by simpa only [map_one, one_mul, mul_one] using (hEntry T).1.symm
  have hIm (T : M →ₗ[ℝ] ℝ) : (fragmentQuadrupoleSpinEntry K T (u i) (u j) s).im =
      T (∫ x, (conj ((u i).val (s, none) x) * (u j).val (s, none) x).im • K x) :=
    by simpa only [map_one, one_mul, mul_one] using (hEntry T).2.symm
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.smul_re, hRe, LinearMap.sum_apply, LinearMap.smul_apply]
  · simp only [Complex.im_sum, Complex.smul_im, hIm, LinearMap.sum_apply, LinearMap.smul_apply]

set_option maxHeartbeats 2300000 in
/-- Evaluating the actual joint moment arrays by two real linear tests
is the real expectation of the corresponding compressed complex moments. -/
theorem bodyFrameJointQuadrupole_separatedTest_eq_compressed
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (L R : M →ₗ[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) :
    let A := compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u
    let B := compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R v
    (∑ l, L (bodyFrameJointQuadrupoleLeft m ν Z₁ S u z z' l) *
      R (bodyFrameJointQuadrupoleRight m ν Z₂ S v l)) =
      ∑ i, ∑ j, (conj (z i) * A i j * z' j * B i j).re := by
  let K := bodyFrameChargeQuadrupole m ν false Z₁ (k := S.card)
  let J := bodyFrameChargeQuadrupole m ν true Z₂ (k := n - S.card)
  let spin := electronicClusterSpinSplit S
  let a (s : Spins S.card) (ij : ι × ι) :=
    conj (z ij.1) * fragmentQuadrupoleSpinEntry K L (u ij.1) (u ij.2) s * z' ij.2
  let b (t : Spins (n - S.card)) (ij : ι × ι) :=
    fragmentQuadrupoleSpinEntry J R (v ij.1) (v ij.2) t
  obtain ⟨hK, C, hC, hGrowthK⟩ :=
    continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν false Z₁ S.card
  obtain ⟨hJ, D, hD, hGrowthJ⟩ :=
    continuous_and_polynomialGrowth_bodyFrameChargeQuadrupole m ν true Z₂ (n - S.card)
  have hL (i : Spins n × (ι × ι)) :=
    groundWeightedQuadrupoleTest_components _ Z₁ h₁ hNe₁ (u i.2.1) (u i.2.2)
      (hu i.2.1) (hu i.2.2) (spin i.1).1 (z i.2.1) (z' i.2.2) K L hK hC hGrowthK
  have hR (i : Spins n × (ι × ι)) :=
    groundWeightedQuadrupoleTest_components _ Z₂ h₂ hNe₂ (v i.2.1) (v i.2.2)
      (hv i.2.1) (hv i.2.2) (spin i.1).2 1 1 J R hJ hD hGrowthJ
  have hLR (i : Spins n × (ι × ι)) :
      L (bodyFrameJointQuadrupoleLeft m ν Z₁ S u z z' (.inl i)) = (a (spin i.1).1 i.2).re :=
    by simpa [bodyFrameJointQuadrupoleLeft, jointQuadrupoleMoment, bodyFrameProductWeightLeft, a, spin] using (hL i).1
  have hLI (i : Spins n × (ι × ι)) :
      L (bodyFrameJointQuadrupoleLeft m ν Z₁ S u z z' (.inr i)) = (a (spin i.1).1 i.2).im :=
    by simpa [bodyFrameJointQuadrupoleLeft, jointQuadrupoleMoment, bodyFrameProductWeightLeft, a, spin] using (hL i).2
  have hRR (i : Spins n × (ι × ι)) :
      R (bodyFrameJointQuadrupoleRight m ν Z₂ S v (.inl i)) = (b (spin i.1).2 i.2).re :=
    by simpa [bodyFrameJointQuadrupoleRight, jointQuadrupoleMoment, bodyFrameProductWeightRight, b, spin] using (hR i).1
  have hRI (i : Spins n × (ι × ι)) :
      R (bodyFrameJointQuadrupoleRight m ν Z₂ S v (.inr i)) = -(b (spin i.1).2 i.2).im := by
    simp only [bodyFrameJointQuadrupoleRight, jointQuadrupoleMoment, Sum.elim_inr,
      neg_one_mul, neg_smul, integral_neg, map_neg]
    congr 1
    simpa [bodyFrameProductWeightRight, b, spin] using (hR i).2
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [hLR, hLI, hRR, hRI, mul_neg]
  rw [← Finset.sum_add_distrib]
  simp only [← sub_eq_add_neg, ← Complex.mul_re]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  let A := compressedFragmentQuadrupoleTest K L u
  let B := compressedFragmentQuadrupoleTest J R v
  change _ = ∑ i, ∑ j, (conj (z i) * A i j * z' j * B i j).re
  rw [← Fintype.sum_prod_type (fun ij : ι × ι => (conj (z ij.1) * A ij.1 ij.2 * z' ij.2 * B ij.1 ij.2).re)]
  apply Finset.sum_congr rfl
  intro ij _
  rw [← Complex.re_sum, ← spin.symm.sum_comp]
  simp only [spin.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp only [a, b, A, B, compressedFragmentQuadrupoleTest, ← Finset.mul_sum, ← Finset.sum_mul]

set_option maxHeartbeats 1600000 in
/-- Positive definite fragment moment combinations give a positive
separated test for the physical joint arrays on a nonzero product-space vector. -/
theorem bodyFrameJointQuadrupole_separatedTest_pos_of_compressed
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card)
    (v : b → sobolevGraphClosure (n - S.card)) (z : a × b → ℂ) (hz : z ≠ 0)
    (L R : M →ₗ[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hA : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hB : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R v).PosDef) :
    0 < ∑ l, L (bodyFrameJointQuadrupoleLeft m ν Z₁ S (fun i => u i.1) z z l) *
      R (bodyFrameJointQuadrupoleRight m ν Z₂ S (fun i => v i.2) l) := by
  let A : Matrix a a ℂ := compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u
  let B : Matrix b b ℂ := compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R v
  have hTest := bodyFrameJointQuadrupole_separatedTest_eq_compressed (ι := a × b)
    m ν Z₁ Z₂ S (fun i => u i.1) (fun i => v i.2) z z L R h₁ h₂ hNe₁ hNe₂
    (fun i => hu i.1) (fun i => hv i.2)
  change _ = ∑ i : a × b, ∑ j : a × b, (conj (z i) * A i.1 j.1 * z j * B i.2 j.2).re at hTest
  rw [hTest]
  have hEntry (i j : a × b) :
      (conj (z i) * A i.1 j.1 * z j * B i.2 j.2).re =
      (conj (z i) * A i.1 j.1 * z j).re * (B i.2 j.2).re -
        (conj (z i) * A i.1 j.1 * z j).im * (B i.2 j.2).im := Complex.mul_re _ _
  simp_rw [hEntry]
  exact compressedMomentPair_real_test_pos A B hA hB z hz

set_option maxHeartbeats 3000000 in
/-- Positive fragment tests detect the actual rotated fifth-order
coefficient when the compressed dipole terms cancel. -/
theorem groundRotatedQuartic_nonzero_of_compressed_quadrupole_tests
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card)
    (v : b → sobolevGraphClosure (n - S.card)) (z : a × b → ℂ) (hz : z ≠ 0)
    (L R : M →ₗ[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hA : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hB : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R v).PosDef)
    (hDipole₁ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false Z₁)
      (fun i : a × b => u i.1) z z)
    (hDipole₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true Z₂)
      (fun i : a × b => v i.2) 1 1) :
    ∃ U : SpatialSO3 × SpatialSO3,
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i.1))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i.2)) z z thirdAxis.val 4).re ≠ 0 := by
  let A := bodyFrameJointQuadrupoleLeft m ν Z₁ S (fun i : a × b => u i.1) z z
  let B := bodyFrameJointQuadrupoleRight m ν Z₂ S (fun i : a × b => v i.2)
  have he : ‖thirdAxis.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property
  obtain ⟨hAS, hAT, hBS, hBT, hJoint⟩ :=
    bodyFrameQuadrupoleExpectation_eq_joint_moments_of_ground (ι := a × b) m ν Z₁ Z₂ S
      (fun i => u i.1) (fun i => v i.2) z z thirdAxis.val he h₁ h₂ hNeutral₁.le hNeutral₂.le
      (fun i => hu i.1) (fun i => hv i.2)
  have hPos : 0 < ∑ l, L (A l) * R (B l) :=
    bodyFrameJointQuadrupole_separatedTest_pos_of_compressed m ν Z₁ Z₂ S u v z hz L R
      h₁ h₂ hNeutral₁.le hNeutral₂.le hu hv hA hB
  obtain ⟨U, hU⟩ := jointQuadrupoleAngular_nonzero_of_linearTest A B hAS hAT hBS hBT L R hPos.ne'
  refine ⟨U, ?_⟩
  have hFull := bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_expectation_of_ground
    (ι := a × b) m ν Z₁ Z₂ S (fun i => u i.1) (fun i => v i.2) z z thirdAxis.val he
    h₁ h₂ hNeutral₁ hNeutral₂ (fun i => hu i.1) (fun i => hv i.2) hDipole₁ hDipole₂ U
  exact fun hzero => hU ((hFull.trans (hJoint U)).symm.trans hzero)

set_option maxHeartbeats 3000000 in
/-- The actual rotated coefficient cannot be a negative multiple of a product reference
whose body quadrupole tensors have positive values under the same fragment tests. -/
theorem groundRotatedQuartic_not_negativeProportional_productReference
    {n : ℕ} {a b : Type*} [Fintype a] [Fintype b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : a → sobolevGraphClosure S.card)
    (v : b → sobolevGraphClosure (n - S.card)) (z : a × b → ℂ) (hz : z ≠ 0)
    (L R : M →ₗ[ℝ] ℝ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (hA : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν false Z₁) L u).PosDef)
    (hB : (compressedFragmentQuadrupoleTest (bodyFrameChargeQuadrupole m ν true Z₂) R v).PosDef)
    (hDipole₁ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν false Z₁)
      (fun i : a × b => u i.1) z z)
    (hDipole₂ : bodyFrameCompressedDipolesZero (bodyFrameChargeDipole m ν true Z₂)
      (fun i : a × b => v i.2) 1 1)
    (Q P : M) (hQS : Qᵀ = Q) (hQT : Q.trace = 0) (hPS : Pᵀ = P) (hPT : P.trace = 0)
    (hQ : 0 < L Q) (hP : 0 < R P) (c : ℝ) (hc : 0 < c) :
    ¬ ∀ U : SpatialSO3 × SpatialSO3,
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i.1))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i.2)) z z thirdAxis.val 4).re =
      -c * coulombQuadrupoleBilinear thirdAxis.val (rotateQuadrupole U.1 Q) (rotateQuadrupole U.2 P) := by
  let A := bodyFrameJointQuadrupoleLeft m ν Z₁ S (fun i : a × b => u i.1) z z
  let B := bodyFrameJointQuadrupoleRight m ν Z₂ S (fun i : a × b => v i.2)
  have he : ‖thirdAxis.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property
  obtain ⟨hAS, hAT, hBS, hBT, hJoint⟩ :=
    bodyFrameQuadrupoleExpectation_eq_joint_moments_of_ground (ι := a × b) m ν Z₁ Z₂ S
      (fun i => u i.1) (fun i => v i.2) z z thirdAxis.val he h₁ h₂ hNeutral₁.le hNeutral₂.le
      (fun i => hu i.1) (fun i => hv i.2)
  have hPos : 0 < ∑ l, L (A l) * R (B l) :=
    bodyFrameJointQuadrupole_separatedTest_pos_of_compressed m ν Z₁ Z₂ S u v z hz L R
      h₁ h₂ hNeutral₁.le hNeutral₂.le hu hv hA hB
  have hRef : 0 < ∑ _ : Unit, L Q * R P := by
    simpa only [Fintype.sum_unique] using mul_pos hQ hP
  intro h
  refine (jointQuadrupoleAngular_not_negative_proportional A B (fun _ : Unit => Q) (fun _ : Unit => P)
    hAS hAT hBS hBT (fun _ => hQS) (fun _ => hQT) (fun _ => hPS) (fun _ => hPT) L R hPos hRef c hc)
    (fun U => ?_)
  have hFull := bodyFrameMultipoleMatrixCoefficient_quartic_re_eq_expectation_of_ground
    (ι := a × b) m ν Z₁ Z₂ S (fun i => u i.1) (fun i => v i.2) z z thirdAxis.val he
    h₁ h₂ hNeutral₁ hNeutral₂ (fun i => hu i.1) (fun i => hv i.2) hDipole₁ hDipole₂ U
  exact (hFull.trans (hJoint U)).symm.trans (by
    simpa only [jointQuadrupoleAngular, Fintype.sum_unique] using h U)

end Isomerization
