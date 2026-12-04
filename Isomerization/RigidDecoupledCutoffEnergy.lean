import Isomerization.AssignmentGroundDipoleSource
import Isomerization.FullDecoupledGroundInverse
import Isomerization.FullProductCutoffLowEnergy
import Isomerization.ResolventRayleigh

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology ComplexConjugate

noncomputable section
namespace Isomerization

private theorem scaledProductBallCutoff_fderiv_zero_on_inner {n : ℕ}
    (c : Spatial) {R : ℝ} (hR : 0 < R) (x : Positions n)
    (hx : x ∉ multiClusterExteriorRegion (R / 16 / 2) (fun _ : Unit => c)) :
    fderiv ℝ (scaledProductBallCutoff (fun _ : Fin n => c) R) x = 0 := by
  have hInner (i : Fin n) : dist (x i) c < R / 16 := by
    by_contra! h
    exact hx ⟨i, fun _ => by linarith only [h]⟩
  let V : Set (Positions n) := ⋂ i : Fin n, {y | dist (y i) c < R / 16}
  have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const
  have hConst : scaledProductBallCutoff (fun _ : Fin n => c) R =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [hV.mem_nhds (mem_iInter.mpr hInner)] with y hy
    exact scaledProductBallCutoff_one _ _ hR fun i => ((mem_iInter.mp hy) i).le
  rw [hConst.fderiv_eq]
  exact congrFun (fderiv_const (𝕜 := ℝ) (E := Positions n) (1 : ℝ)) x

/-- The scaled cutoff excess bound is uniform over any compact family of
collision-free internal shapes. -/
theorem exists_closedFragmentEnergy_scaledGroundBallCutoff_excess_le_on_compact
    {n : ℕ} (m : Molecule) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (Configuration m)} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ Z ∈ K, ∀ (c : Spatial) {R : ℝ} (hR : 0 < R)
      (u : sobolevGraphClosure n), IsClosedFragmentGroundMinimizer m (translate m c Z) n u →
      let v := scaledGroundBallFormCutoff c hR u
      closedFragmentEnergyForm m (translate m c Z) n v -
        fragmentGroundEnergy m (translate m c Z) n * closedMass v ≤ M / R ^ 2 * Real.exp (-a * R) := by
  obtain ⟨a, M, ha, hM, hTail⟩ := exists_singleClusterGround_exponential_tail_on_compact m hn hnZ hK hKne
  let κ := (scaledProductBallCutoff_derivative_bounds n).choose
  have hκ : 0 ≤ κ := (scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.1
  let C : ℝ := (n : ℝ) * 3 * κ ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨a / 8, C * M, by positivity, mul_nonneg hC hM, fun Z hZ c R hR u hu => ?_⟩
  let A := multiClusterExteriorRegion (n := n) (R / 16 / 2) (fun _ : Unit => c)
  let f := scaledProductBallCutoff (fun _ : Fin n => c) R
  have hSlope (x : Positions n) (i : Fin n) (j : Fin 3) :
      ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ κ / R :=
    ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 _ hR).1 x i j
  have hWhere (x : Positions n) (hx : x ∉ A) (i : Fin n) (j : Fin 3) :
      fderiv ℝ f x (coordinateDirection i j) = 0 := by
    rw [scaledProductBallCutoff_fderiv_zero_on_inner c hR x hx, ContinuousLinearMap.zero_apply]
  have hSum (x : Positions n) :
      (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤ C / R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin 3, (κ / R) ^ 2 := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hSlope x i j) 2
      _ = _ := by simp [C, div_pow]; ring
  have hCut := closedFragmentEnergyForm_scalarMultiplier_sub_le_massOn (m := m) (Y := translate m c Z)
    u hu A (measurableSet_multiClusterExteriorRegion _ _) f (scaledProductBallCutoff_contDiff _ R)
    (div_nonneg hC (sq_nonneg R)) (scaledProductBallCutoff_norm_le_one _ R)
    hSlope (fun p x => scaledProductBallCutoff_perm _ R p (fun _ => rfl) x) hWhere hSum
  have hT : closedMassOn A u ≤ Real.exp (-2 * a * (R / 16)) * M :=
    hTail Z hZ c u hu (R / 16)
  refine hCut.trans ((mul_le_mul_of_nonneg_left hT (div_nonneg hC (sq_nonneg R))).trans_eq ?_)
  rw [show -2 * a * (R / 16) = -(a / 8) * R by ring]
  ring

/-- The constants for the exact one-fragment scaled cutoff are uniform over
all rotations and translations of the reference shape. -/
theorem exists_closedFragmentEnergy_scaledGroundBallCutoff_excess_le_rigid_uniform
    {n : ℕ} (m : Molecule) (Z : Configuration m) (hn : 0 < n) (hnZ : n ≤ m.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧
      ∀ (A : Spatial ≃ₗᵢ[ℝ] Spatial) (c : Spatial) {R : ℝ} (hR : 0 < R)
        (u : sobolevGraphClosure n),
        let Y := translate m c (rotateConfiguration m A Z)
        IsClosedFragmentGroundMinimizer m Y n u →
        let v := scaledGroundBallFormCutoff c hR u
        closedFragmentEnergyForm m Y n v - fragmentGroundEnergy m Y n * closedMass v ≤
          M / R ^ 2 * Real.exp (-a * R) := by
  obtain ⟨K, hK, hZ, hRot⟩ := exists_compact_rigidShapeFamily m Z
  obtain ⟨a, M, ha, hM, hExcess⟩ :=
    exists_closedFragmentEnergy_scaledGroundBallCutoff_excess_le_on_compact m hn hnZ hK ⟨Z, hZ⟩
  exact ⟨a, M, ha, hM, fun A => hExcess _ (hRot A)⟩

set_option maxHeartbeats 4000000 in
/-- A single exponential bound controls the clipped decoupled diagonal of
each ground product under independent rigid motions of the two fragments. -/
theorem exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_excess_le_rigid_uniform
    {n : ℕ} (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons)
    (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial)
      {R : ℝ} (hR : 0 < R) (v : sobolevGraphClosure S.card) (w : sobolevGraphClosure (n - S.card))
      (u : fullProductFormDomain S),
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ B Z₂)
      IsClosedFragmentGroundMinimizer m₁ Y₁ S.card v →
      IsClosedFragmentGroundMinimizer m₂ Y₂ (n - S.card) w →
      fullProductAmbientEmbedding S u = spinorAmbientProduct S (formEmbedding S.card v).val
        (formEmbedding (n - S.card) w).val →
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      let uR := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u
      (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E uR uR).re ≤ M / R ^ 2 * Real.exp (-a * R) := by
  obtain ⟨a₁, M₁, ha₁, hM₁, hCut₁⟩ :=
    exists_closedFragmentEnergy_scaledGroundBallCutoff_excess_le_rigid_uniform m₁ Z₁ hn₁ hZ₁
  obtain ⟨a₂, M₂, ha₂, hM₂, hCut₂⟩ :=
    exists_closedFragmentEnergy_scaledGroundBallCutoff_excess_le_rigid_uniform m₂ Z₂ hn₂ hZ₂
  let a := min a₁ a₂
  refine ⟨a, M₁ + M₂, lt_min ha₁ ha₂, add_nonneg hM₁ hM₂, ?_⟩
  intro A B c₁ c₂ R hR v w u Y₁ Y₂ hv hw hu E uR
  let vR := scaledGroundBallFormCutoff c₁ hR v
  let wR := scaledGroundBallFormCutoff c₂ hR w
  let e₁ := closedFragmentEnergyForm m₁ Y₁ S.card vR - fragmentGroundEnergy m₁ Y₁ S.card * closedMass vR
  let e₂ := closedFragmentEnergyForm m₂ Y₂ (n - S.card) wR -
    fragmentGroundEnergy m₂ Y₂ (n - S.card) * closedMass wR
  let t := Real.exp (-a * R)
  have hvMass : closedMass v = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hv.1, one_pow]
  have hwMass : closedMass w = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hw.1, one_pow]
  have hMass₁ : closedMass vR ≤ 1 := (closedMass_scaledGroundBallFormCutoff_le c₁ hR v).trans_eq hvMass
  have hMass₂ : closedMass wR ≤ 1 := (closedMass_scaledGroundBallFormCutoff_le c₂ hR w).trans_eq hwMass
  have hm₁ : 0 ≤ closedMass vR := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hm₂ : 0 ≤ closedMass wR := by rw [closedMass_eq_norm_sq_formEmbedding]; positivity
  have hExp (b : ℝ) (hb : a ≤ b) : Real.exp (-b * R) ≤ t := by
    apply Real.exp_le_exp.mpr
    dsimp only [t]
    linarith only [mul_le_mul_of_nonneg_right hb hR.le]
  have he₁ : e₁ ≤ M₁ / R ^ 2 * t := (hCut₁ A c₁ hR v hv).trans
    (mul_le_mul_of_nonneg_left (hExp a₁ (min_le_left _ _)) (div_nonneg hM₁ (sq_nonneg R)))
  have he₂ : e₂ ≤ M₂ / R ^ 2 * t := (hCut₂ B c₂ hR w hw).trans
    (mul_le_mul_of_nonneg_left (hExp a₂ (min_le_right _ _)) (div_nonneg hM₂ (sq_nonneg R)))
  calc
    _ = e₁ * closedMass wR + closedMass vR * e₂ := by
      have hDiag := fullDecoupledAtEnergyPair_scaledGroundBallFormCutoff_product_diag
        m₁ Y₁ m₂ Y₂ S E c₁ c₂ hR v w u hu
      dsimp only [E, fullProductGroundEnergy, e₁, e₂, vR, wR, uR] at hDiag ⊢
      rw [hDiag]
      ring
    _ ≤ (M₁ / R ^ 2 * t) * 1 + 1 * (M₂ / R ^ 2 * t) := add_le_add
      (mul_le_mul he₁ hMass₂ hm₂ (mul_nonneg (div_nonneg hM₁ (sq_nonneg R)) (Real.exp_nonneg _)))
      (by
        rw [mul_comm (closedMass vR) e₂, mul_comm (1 : ℝ) (M₂ / R ^ 2 * t)]
        exact mul_le_mul he₂ hMass₁ hm₁ (mul_nonneg (div_nonneg hM₂ (sq_nonneg R)) (Real.exp_nonneg _)))
    _ = _ := by rw [add_div]; ring

private theorem norm_hermitianPair_le_mean_diagonals {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] (F : H →L⋆[ℂ] H →L[ℂ] ℂ)
    (hHerm : ∀ u v, conj (F u v) = F v u) (hPos : ∀ u, 0 ≤ (F u u).re) (u v : H) :
    ‖F u v‖ ≤ ((F u u).re + (F v v).re) / 2 := by
  have hMean : 0 ≤ ((F u u).re + (F v v).re) / 2 :=
    div_nonneg (add_nonneg (hPos u) (hPos v)) (by norm_num)
  by_cases hz : F u v = 0
  · simpa only [hz, norm_zero] using hMean
  by_cases hu : (F u u).re = 0
  · have hZero := hermitianForm_pair_eq_zero_of_diag_zero F hHerm hPos u v hu
    rw [← Complex.conj_conj (F u v), hHerm u v, hZero, map_zero, norm_zero]
    exact hMean
  let z := F u v
  let t := ‖z‖
  have ht : 0 < t := norm_pos_iff.mpr hz
  have hMul : z * conj z = ((t ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hPhase : F u (conj z • v) = ((t ^ 2 : ℝ) : ℂ) := by
    rw [map_smul]
    exact (mul_comm _ _).trans hMul
  have hDiag : (F (conj z • v) (conj z • v)).re = t ^ 2 * (F v v).re := by
    have hLeft : F (conj z • v) = conj (conj z) • F v :=
      ContinuousLinearMap.map_smulₛₗ F _ _
    rw [hLeft, ContinuousLinearMap.smul_apply, map_smul]
    change (conj (conj z) * (conj z * F v v)).re = _
    rw [Complex.conj_conj, ← mul_assoc, hMul, Complex.re_ofReal_mul]
  have hCS := sq_re_sesquilinear_le F hHerm hPos u (conj z • v)
    (lt_of_le_of_ne (hPos u) (Ne.symm hu))
  rw [hPhase, Complex.ofReal_re, hDiag] at hCS
  have hSquare : t ^ 2 ≤ (F u u).re * (F v v).re := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    nlinarith only [hCS]
  change t ≤ _
  apply (sq_le_sq₀ ht.le hMean).mp
  nlinarith only [hSquare, sq_nonneg ((F u u).re - (F v v).re)]

private theorem norm_sesquilinear_sum_le_of_entry_le
    {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (F : H →L⋆[ℂ] H →L[ℂ] ℂ) (u : ι → H) (z z' : PiLp 2 (fun _ : ι => ℂ))
    (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) {b : ℝ}
    (hEntry : ∀ i j, ‖F (u i) (u j)‖ ≤ b) :
    ‖F (∑ i, z i • u i) (∑ i, z' i • u i)‖ ≤ (Fintype.card ι : ℝ) ^ 2 * b := by
  have hExpand : F (∑ i, z i • u i) (∑ i, z' i • u i) =
      ∑ i, ∑ j, (starRingEnd ℂ (z i) * z' j) * F (u i) (u j) := by
    simp only [map_sum, map_smul, map_smulₛₗ, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hExpand]
  calc
    _ ≤ ∑ i : ι, ∑ _j : ι, b := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hzi := (PiLp.norm_apply_le z i).trans hz
      have hzj := (PiLp.norm_apply_le z' j).trans hz'
      have hc : ‖starRingEnd ℂ (z i) * z' j‖ ≤ 1 := by
        rw [norm_mul, starRingEnd_apply, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) hzi).trans hzj
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by simpa using hEntry i j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

set_option maxHeartbeats 4500000 in
/-- On every finite family of actual product ground states, the decoupled
cutoff form at threshold has an inverse-seventh bound independent of the two
fragment rotations, the centers, and the chosen normalized states. -/
theorem exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_sum_le_inv_seventh_rigid_uniform
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons)
    (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) {r R : ℝ},
      0 < r → τ * r ≤ R → ∀ (hR : 0 < R)
      (v : ι → sobolevGraphClosure S.card) (w : ι → sobolevGraphClosure (n - S.card))
      (u : ι → fullProductFormDomain S) (z z' : PiLp 2 (fun _ : ι => ℂ)),
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ B Z₂)
      ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
      (∀ i, IsClosedFragmentGroundMinimizer m₁ Y₁ S.card (v i)) →
      (∀ i, IsClosedFragmentGroundMinimizer m₂ Y₂ (n - S.card) (w i)) →
      (∀ i, fullProductAmbientEmbedding S (u i) = spinorAmbientProduct S (formEmbedding S.card (v i)).val
        (formEmbedding (n - S.card) (w i)).val) →
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      let T := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
      ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (T (∑ i, z i • u i)) (T (∑ i, z' i • u i))‖ ≤
        C * r⁻¹ ^ 7 := by
  obtain ⟨a, M, ha, hM, hDiag⟩ :=
    exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_excess_le_rigid_uniform
      m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  let D := (Fintype.card ι : ℝ) ^ 2 * M
  let C := (Nat.factorial 5 : ℝ) * D / a ^ 5
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C / τ ^ 7, by positivity, ?_⟩
  intro A B c₁ c₂ r R hr hScale hR v w u z z' Y₁ Y₂ hz hz' hv hw hu E T
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let b := M / R ^ 2 * Real.exp (-a * R)
  have hDiag' (i : ι) : (F (T (u i)) (T (u i))).re ≤ b :=
    hDiag A B c₁ c₂ hR (v i) (w i) (u i) (hv i) (hw i) (hu i)
  have hEntry (i j : ι) : ‖F (T (u i)) (T (u j))‖ ≤ b := by
    refine (norm_hermitianPair_le_mean_diagonals F
      (fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E)
      (fullDecoupledAtGroundPair_nonneg m₁ Y₁ m₂ Y₂ S) (T (u i)) (T (u j))).trans ?_
    linarith only [hDiag' i, hDiag' j]
  have hSum := norm_sesquilinear_sum_le_of_entry_le F (fun i => T (u i)) z z' hz hz' hEntry
  have hMap (q : PiLp 2 (fun _ : ι => ℂ)) : T (∑ i, q i • u i) = ∑ i, q i • T (u i) := by
    simp only [map_sum, map_smul]
  change ‖F (T (∑ i, z i • u i)) (T (∑ i, z' i • u i))‖ ≤ _
  rw [hMap z, hMap z']
  refine hSum.trans ?_
  calc
    _ = D / R ^ 2 * Real.exp (-a * R) := by dsimp only [D, b]; ring
    _ ≤ C / R ^ 7 := scaledGroundCutoffEnergy_rate_le_inv_seventh ha hD hR
    _ ≤ C / (τ * r) ^ 7 := div_le_div_of_nonneg_left hC (pow_pos (mul_pos hτ hr) 7)
      (pow_le_pow_left₀ (mul_nonneg hτ.le hr.le) hScale 7)
    _ = (C / τ ^ 7) * r⁻¹ ^ 7 := by rw [mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow]; ring

private theorem groundMinimizer_translate_for_scaled_cutoff (m : Molecule) (Z : Configuration m)
    {k : ℕ} (c : Spatial) (u : sobolevGraphClosure k)
    (hu : IsClosedFragmentGroundMinimizer m Z k u) :
    IsClosedFragmentGroundMinimizer m (translate m c Z) k (translateClosedForm k c u) := by
  have hm : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hmt : closedMass (translateClosedForm k c u) = 1 := (closedMass_translateClosedForm k c u).trans hm
  refine ⟨?_, ?_⟩
  · rw [formEmbedding_translateClosedForm, LinearIsometry.norm_map]
    exact hu.1
  · rw [← closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m (translate m c Z) k _ _ hmt,
      closedFragmentEnergyForm_translate, closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m Z k
        (coulombFormShift m k) u hm, fragmentGroundEnergy_translate]
    exact hu.2

set_option maxHeartbeats 4000000 in
/-- The same rigid-uniform seventh-order estimate on the assignment ground
product sums used in the physical low block. The form is evaluated at the
fixed body-frame reference threshold. -/
theorem exists_assignmentGroundProductSum_decoupled_cutoff_le_inv_seventh_rigid_uniform
    {n : ℕ} {ι : Type*} [Fintype ι] (σ : Fin n → Bool)
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) :
    let S := electronicRegionIndices (some ∘ σ) false
    0 < S.card → 0 < n - S.card → S.card ≤ m₁.electrons → n - S.card ≤ m₂.electrons →
    ∀ {τ : ℝ}, 0 < τ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c : Bool → Spatial) {r R : ℝ},
      0 < r → τ * r ≤ R → ∀ (hR : 0 < R)
      (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
      (z z' : PiLp 2 (fun _ : ι => ℂ)) (p p' : fullProductFormDomain S),
        (∀ i, IsClosedFragmentGroundMinimizer m₁ (rotateConfiguration m₁ A Z₁) S.card (u i)) →
        (∀ i, IsClosedFragmentGroundMinimizer m₂ (rotateConfiguration m₂ B Z₂) (n - S.card) (v i)) →
        ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
        fullProductAmbientEmbedding S p = assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v →
        fullProductAmbientEmbedding S p' = assignmentGroundProductSum σ c Finset.univ (fun i => z' i) u v →
        let Y₁ := translate m₁ (c false) (rotateConfiguration m₁ A Z₁)
        let Y₂ := translate m₂ (c true) (rotateConfiguration m₂ B Z₂)
        let T := fullProductScaledGroundBallFormCutoff S (c false) (c true) hR
        ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S) (T p) (T p')‖ ≤
          C * r⁻¹ ^ 7 := by
  classical
  intro S hn₁ hn₂ hZ₁ hZ₂ τ hτ
  obtain ⟨C, hC, hSum⟩ :=
    exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_sum_le_inv_seventh_rigid_uniform
      (ι := ι) m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂ hτ
  refine ⟨C, hC, ?_⟩
  intro A B c r R hr hScale hR u v z z' p p' hu hv hz hz' hp hp' Y₁ Y₂ T
  let uc (i : ι) := translateClosedForm S.card (c false) (u i)
  let vc (i : ι) := translateClosedForm (n - S.card) (c true) (v i)
  have hLiftSingle (i : ι) : ∃ w : fullProductFormDomain S,
      fullProductAmbientEmbedding S w = spinorAmbientProduct S (formEmbedding S.card (uc i)).val
        (formEmbedding (n - S.card) (vc i)).val := by
    obtain ⟨w, hw, _⟩ := exists_fullProductTensorLift S (uc i) (vc i)
    refine ⟨w, (spinorL2ClusterSplit S).injective ?_⟩
    exact hw.trans (spinorL2ClusterSplit_product S _ _).symm
  choose w hw using hLiftSingle
  have hRef (i : ι) : fullProductAmbientEmbedding S (w i) = assignmentGroundProduct σ c (u i) (v i) := by
    rw [hw i]
    dsimp only [uc, vc, assignmentGroundProduct, S]
    rw [formEmbedding_translateClosedForm, formEmbedding_translateClosedForm]
  have hLift (q : PiLp 2 (fun _ : ι => ℂ)) (v₀ : fullProductFormDomain S)
      (hh : fullProductAmbientEmbedding S v₀ = assignmentGroundProductSum σ c Finset.univ (fun i => q i) u v) :
      v₀ = ∑ i, q i • w i := by
    apply fullProductAmbientEmbedding_injective S
    rw [hh, map_sum]
    simp only [map_smul, hRef, assignmentGroundProductSum]
  have hEnergy : fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S = fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S := by
    simp only [Y₁, Y₂, fullProductGroundEnergy, fragmentGroundEnergy_translate, fragmentGroundEnergy_rotate]
  rw [← hEnergy, hLift z p hp, hLift z' p' hp']
  exact hSum A B (c false) (c true) hr hScale hR uc vc w z z' hz hz'
    (fun i => groundMinimizer_translate_for_scaled_cutoff m₁ _ (c false) _ (hu i))
    (fun i => groundMinimizer_translate_for_scaled_cutoff m₂ _ (c true) _ (hv i)) hw

end Isomerization
