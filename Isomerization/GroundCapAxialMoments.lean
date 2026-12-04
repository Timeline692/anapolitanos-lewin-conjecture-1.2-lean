import Isomerization.GroundCapCubicCompression
import Isomerization.GroundCoulombNullIntegration

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace ComplexOrder

noncomputable section
namespace Isomerization

private def bodyFrameChargeObservable (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (K : Spatial → ℂ) {k : ℕ} (p : Positions k) : ℂ :=
  ∑ j : FragmentChargeIndex m ν side k, (fragmentPointCharge m ν side j : ℂ) *
    K (U (bodyFrameChargePosition m ν side Z p j))

private def bodyFrameChargeObservableGroundMatrix {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (K : Spatial → ℂ) (u : a → sobolevGraphClosure k) : Matrix a a ℂ :=
  fun i j => ∑ s : Spins k, ∫ p,
    (conj ((u i).val (s, none) p) * (u j).val (s, none) p) * bodyFrameChargeObservable m ν side Z U K p

private theorem integrable_ground_chargeObservable
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    {k : ℕ} (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (u v : sobolevGraphClosure k)
    (hu : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k u)
    (hv : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k v) (s : Spins k)
    (K : Spatial → ℂ) (hK : Continuous K) (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ w, ‖K w‖ ≤ C * ‖w‖ ^ d) :
    Integrable (fun p => (conj (u.val (s, none) p) * v.val (s, none) p) *
      bodyFrameChargeObservable m ν side Z U K p) := by
  let q : FragmentChargeIndex m ν side k → ℝ := fragmentPointCharge m ν side
  let B := 1 + ∑ j, ‖Z.val j‖
  let M := bodyFrameChargeObservable m ν side Z U K (k := k)
  let W (p : Positions k) := conj (u.val (s, none) p) * v.val (s, none) p
  have hBsum : (0 : ℝ) ≤ ∑ j, ‖Z.val j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 ≤ B := add_nonneg zero_le_one hBsum
  have hPos (i : FragmentChargeIndex m ν side k) :
      Continuous (fun p : Positions k => bodyFrameChargePosition m ν side Z p i) := by
    cases i
    · exact continuous_const
    · exact continuous_apply _
  have hPosBound (p : Positions k) (i : FragmentChargeIndex m ν side k) :
      ‖bodyFrameChargePosition m ν side Z p i‖ ≤ B * (1 + ‖p‖) := by
    cases i with
    | inl i =>
      change ‖Z.val i‖ ≤ _
      have h := Finset.single_le_sum (fun j _ => norm_nonneg (Z.val j)) (Finset.mem_univ i)
      dsimp [B]
      nlinarith [norm_nonneg p, mul_nonneg hBsum (norm_nonneg p)]
    | inr i =>
      change ‖p i‖ ≤ _
      have h := norm_le_pi_norm p i
      dsimp [B]
      nlinarith [norm_nonneg p, mul_nonneg hBsum (norm_nonneg p)]
  have hM : Continuous M := by
    change Continuous (fun p : Positions k => ∑ i, (q i : ℂ) * K (U (bodyFrameChargePosition m ν side Z p i)))
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (hK.comp (U.continuous.comp (hPos i)))
  let D := (∑ i, ‖q i‖) * C * B ^ d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hGrowth (p : Positions k) : ‖M p‖ ≤ D * (1 + ‖p‖) ^ d := calc
    _ ≤ ∑ i, ‖(q i : ℂ) * K (U (bodyFrameChargePosition m ν side Z p i))‖ := by
      change ‖∑ i, (q i : ℂ) * K (U (bodyFrameChargePosition m ν side Z p i))‖ ≤ _
      exact norm_sum_le _ _
    _ ≤ ∑ i, ‖q i‖ * (C * (B * (1 + ‖p‖)) ^ d) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real]
      refine mul_le_mul_of_nonneg_left ((hBound _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) ?_ d) hC)) (norm_nonneg _)
      rw [U.norm_map]
      exact hPosBound p i
    _ = _ := by rw [← Finset.sum_mul, mul_pow]; dsimp only [D]; ring
  obtain ⟨hRe, hIm⟩ := integrable_ground_weighted_multipole _ Z hk hkN u v hu hv s 1 1 M hM hD d hGrowth
  simp only [one_mul] at hRe hIm
  refine (hRe.add (hIm.const_mul Complex.I)).congr (ae_of_all _ fun p => ?_)
  change ((W p).re • M p) + Complex.I * ((W p).im • M p) = W p * M p
  simp only [Complex.real_smul]
  calc
    _ = (↑(W p).re + ↑(W p).im * Complex.I) * M p := by ring
    _ = _ := by rw [Complex.re_add_im]

private theorem ground_chargeObservableMatrix_eq_sum
    {k : ℕ} {a ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (K : Spatial → ℂ) (J : ι → Spatial → ℂ) (c : ι → ℂ) (u : a → sobolevGraphClosure k)
    (hEq : ∀ w, K w = ∑ l, c l * J l w)
    (hInt : ∀ l i j (s : Spins k), Integrable (fun p => (conj ((u i).val (s, none) p) *
      (u j).val (s, none) p) * bodyFrameChargeObservable m ν side Z U (J l) p)) :
    bodyFrameChargeObservableGroundMatrix m ν side Z U K u =
      ∑ l, c l • bodyFrameChargeObservableGroundMatrix m ν side Z U (J l) u := by
  refine Matrix.ext fun i j => ?_
  simp only [bodyFrameChargeObservableGroundMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset (Spins k)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  let W (p : Positions k) := conj ((u i).val (s, none) p) * (u j).val (s, none) p
  have hPoint (p : Positions k) : W p * bodyFrameChargeObservable m ν side Z U K p =
      ∑ l, c l * (W p * bodyFrameChargeObservable m ν side Z U (J l) p) := by
    simp only [bodyFrameChargeObservable, hEq, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (FragmentChargeIndex m ν side k)))
      (t := (Finset.univ : Finset ι))]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  change (∫ p, W p * bodyFrameChargeObservable m ν side Z U K p) = _
  rw [integral_congr_ae (ae_of_all _ hPoint), integral_finset_sum _ fun l _ => (hInt l i j s).const_mul (c l)]
  simp only [integral_const_mul]

private theorem ground_chargeObservableMatrix_isHermitian
    {k : ℕ} {a : Type*} (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (K : Spatial → ℝ) (u : a → sobolevGraphClosure k) :
    (bodyFrameChargeObservableGroundMatrix m ν side Z U (fun w => (K w : ℂ)) u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change conj (∑ s, ∫ p, (conj ((u j).val (s, none) p) * (u i).val (s, none) p) *
    bodyFrameChargeObservable m ν side Z U (fun w => (K w : ℂ)) p) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by simp [bodyFrameChargeObservable, map_sum, map_mul, mul_comm]

/-- The Cartesian degree-three charge component with its isotropic traces removed. -/
def symmetricTraceFreeCubicChargeKernel (i j k : Fin 3) (w : Spatial) : ℝ :=
  w i * w j * w k - (‖w‖ ^ 2 / 5) *
    ((if i = j then w k else 0) + (if i = k then w j else 0) + (if j = k then w i else 0))

private theorem symmetricTraceFreeCubicChargeKernel_swapFirst (i j k : Fin 3) (w : Spatial) :
    symmetricTraceFreeCubicChargeKernel i j k w = symmetricTraceFreeCubicChargeKernel j i k w := by
  unfold symmetricTraceFreeCubicChargeKernel
  rw [show (if j = i then w k else 0) = (if i = j then w k else 0) by simp [eq_comm]]
  ring

private theorem symmetricTraceFreeCubicChargeKernel_swapLast (i j k : Fin 3) (w : Spatial) :
    symmetricTraceFreeCubicChargeKernel i j k w = symmetricTraceFreeCubicChargeKernel i k j w := by
  unfold symmetricTraceFreeCubicChargeKernel
  rw [show (if k = j then w i else 0) = (if j = k then w i else 0) by simp [eq_comm]]
  ring

private theorem symmetricTraceFreeCubicChargeKernel_trace (i : Fin 3) (w : Spatial) :
    ∑ j, symmetricTraceFreeCubicChargeKernel i j j w = 0 := by
  have hNorm : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  fin_cases i <;> simp [Fin.sum_univ_three, symmetricTraceFreeCubicChargeKernel, hNorm] <;> ring

private theorem symmetricTraceFreeCubicChargeKernel_eval_on_cone (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone)
    (w : Spatial) : complexCoulombAxial z w ^ 3 = ∑ i, ∑ j, ∑ k,
      (z i * z j * z k) * (symmetricTraceFreeCubicChargeKernel i j k w : ℂ) := by
  have h : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by
    change ∑ i, z i ^ 2 = 0 at hz
    simpa only [Fin.sum_univ_three] using hz
  simp only [Fin.sum_univ_three, complexCoulombAxial]
  norm_num [symmetricTraceFreeCubicChargeKernel, Fin.ext_iff]
  linear_combination ((3 / 5 : ℂ) * (‖w‖ : ℂ) ^ 2 *
    (z 0 * (w 0 : ℂ) + z 1 * (w 1 : ℂ) + z 2 * (w 2 : ℂ))) * h

private theorem symmetricTraceFreeCubicChargeKernel_continuous (i j k : Fin 3) :
    Continuous (symmetricTraceFreeCubicChargeKernel i j k) := by
  unfold symmetricTraceFreeCubicChargeKernel
  have h (l : Fin 3) : Continuous (fun w : Spatial => w l) := (EuclideanSpace.proj l).continuous
  split_ifs <;> fun_prop

private theorem symmetricTraceFreeCubicChargeKernel_norm_le (i j k : Fin 3) (w : Spatial) :
    ‖symmetricTraceFreeCubicChargeKernel i j k w‖ ≤ 2 * ‖w‖ ^ 3 := by
  let D (i j k : Fin 3) : ℝ := if i = j then w k else 0
  have hD (i j k : Fin 3) : ‖D i j k‖ ≤ ‖w‖ := by
    unfold D
    split_ifs
    · exact PiLp.norm_apply_le w k
    · simp only [norm_zero, norm_nonneg]
  have hSum : ‖D i j k + D i k j + D j k i‖ ≤ 3 * ‖w‖ := by
    calc
      _ ≤ ‖D i j k‖ + ‖D i k j‖ + ‖D j k i‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := by linarith only [hD i j k, hD i k j, hD j k i]
  have hProduct : ‖w i * w j * w k‖ ≤ ‖w‖ ^ 3 := by
    rw [norm_mul, norm_mul, pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul (PiLp.norm_apply_le w i) (PiLp.norm_apply_le w j)
      (norm_nonneg _) (norm_nonneg _)) (PiLp.norm_apply_le w k) (norm_nonneg _) (by positivity)
  change ‖w i * w j * w k - (‖w‖ ^ 2 / 5) * (D i j k + D i k j + D j k i)‖ ≤ _
  calc
    _ ≤ ‖w i * w j * w k‖ + ‖(‖w‖ ^ 2 / 5) * (D i j k + D i k j + D j k i)‖ := norm_sub_le _ _
    _ ≤ ‖w‖ ^ 3 + (‖w‖ ^ 2 / 5) * (3 * ‖w‖) := by
      rw [norm_mul (‖w‖ ^ 2 / 5) (D i j k + D i k j + D j k i),
        Real.norm_of_nonneg (by positivity : 0 ≤ ‖w‖ ^ 2 / 5)]
      exact add_le_add hProduct (mul_le_mul_of_nonneg_left hSum (by positivity))
    _ ≤ _ := by nlinarith [pow_nonneg (norm_nonneg w) 3]

/-- Spin-summed ground-space matrix of a physical symmetric trace-free cubic component. -/
def bodyFrameSTFCubicGroundMatrix {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (i j l : Fin 3) : Matrix a a ℂ :=
  bodyFrameChargeObservableGroundMatrix m ν side Z U (fun w => (symmetricTraceFreeCubicChargeKernel i j l w : ℂ)) u

theorem bodyFrameSTFCubicGroundMatrix_swapFirst {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (i j l : Fin 3) :
    bodyFrameSTFCubicGroundMatrix m ν side Z U u i j l = bodyFrameSTFCubicGroundMatrix m ν side Z U u j i l :=
  congrArg (fun K => bodyFrameChargeObservableGroundMatrix m ν side Z U K u)
    (funext fun w => congrArg (fun r : ℝ => (r : ℂ)) (symmetricTraceFreeCubicChargeKernel_swapFirst i j l w))

theorem bodyFrameSTFCubicGroundMatrix_swapLast {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (i j l : Fin 3) :
    bodyFrameSTFCubicGroundMatrix m ν side Z U u i j l = bodyFrameSTFCubicGroundMatrix m ν side Z U u i l j :=
  congrArg (fun K => bodyFrameChargeObservableGroundMatrix m ν side Z U K u)
    (funext fun w => congrArg (fun r : ℝ => (r : ℂ)) (symmetricTraceFreeCubicChargeKernel_swapLast i j l w))

private theorem integrable_ground_stfCubicKernel
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    {k : ℕ} (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons)
    (u v : sobolevGraphClosure k)
    (hu : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k u)
    (hv : IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k v) (s : Spins k) (i j l : Fin 3) :
    Integrable (fun p => (conj (u.val (s, none) p) * v.val (s, none) p) *
      bodyFrameChargeObservable m ν side Z U (fun w => (symmetricTraceFreeCubicChargeKernel i j l w : ℂ)) p) :=
  integrable_ground_chargeObservable m ν side Z U hk hkN u v hu hv s _
    (Complex.continuous_ofReal.comp (symmetricTraceFreeCubicChargeKernel_continuous i j l)) 3 2
    (by norm_num) (fun w => by simpa only [Complex.norm_real] using symmetricTraceFreeCubicChargeKernel_norm_le i j l w)

/-- The actual compressed cubic coefficient is trace-free. -/
theorem bodyFrameSTFCubicGroundMatrix_trace {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons) (u : a → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i)) (i : Fin 3) :
    ∑ j, bodyFrameSTFCubicGroundMatrix m ν side Z U u i j j = 0 := by
  have h := ground_chargeObservableMatrix_eq_sum m ν side Z U (fun _ => 0)
    (fun (j : Fin 3) w => (symmetricTraceFreeCubicChargeKernel i j j w : ℂ)) (fun _ => 1) u
    (fun w => by
      simp only [one_mul]
      exact_mod_cast (symmetricTraceFreeCubicChargeKernel_trace i w).symm)
    (fun j a b s => integrable_ground_stfCubicKernel m ν side Z U hk hkN _ _ (hu a) (hu b) s i j j)
  have hZero : bodyFrameChargeObservableGroundMatrix m ν side Z U (fun _ => 0) u = 0 := by
    refine Matrix.ext fun a b => ?_
    simp [bodyFrameChargeObservableGroundMatrix, bodyFrameChargeObservable]
  simpa only [bodyFrameSTFCubicGroundMatrix, hZero, one_smul] using h.symm

/-- The physical cubic axial compression agrees on the null cone with the
contraction of the symmetric trace-free Cartesian ground matrices. -/
theorem bodyFrameComplexAxialGroundMatrix_three_eq_stfCubic_on_cone {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons) (u : a → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i))
    (z : Fin 3 → ℂ) (hz : z ∈ complexNullCone) :
    bodyFrameComplexAxialGroundMatrix m ν side Z U z 3 u =
      ∑ i, ∑ j, ∑ l, (z i * z j * z l) • bodyFrameSTFCubicGroundMatrix m ν side Z U u i j l := by
  have h := ground_chargeObservableMatrix_eq_sum m ν side Z U (fun w => complexCoulombAxial z w ^ 3)
    (fun (t : Fin 3 × Fin 3 × Fin 3) w => (symmetricTraceFreeCubicChargeKernel t.1 t.2.1 t.2.2 w : ℂ))
    (fun t => z t.1 * z t.2.1 * z t.2.2) u
    (fun w => by simpa only [Fintype.sum_prod_type] using symmetricTraceFreeCubicChargeKernel_eval_on_cone z hz w)
    (fun t i j s => integrable_ground_stfCubicKernel m ν side Z U hk hkN _ _ (hu i) (hu j) s t.1 t.2.1 t.2.2)
  simpa only [Fintype.sum_prod_type] using h

/-- The physical Cartesian dipole matrix. -/
def bodyFrameDipoleCartesianGroundMatrix {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (i : Fin 3) : Matrix a a ℂ :=
  bodyFrameChargeObservableGroundMatrix m ν side Z U (fun w => (w i : ℂ)) u

/-- The actual complex-linear dipole pencil in the Cartesian direction. -/
def bodyFrameDipoleGroundPencil {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) : (Fin 3 → ℂ) →ₗ[ℂ] Matrix a a ℂ :=
  ∑ i, (LinearMap.proj i).smulRight (bodyFrameDipoleCartesianGroundMatrix m ν side Z U u i)

/-- The dipole pencil is Hermitian on every real direction. -/
theorem bodyFrameDipoleGroundPencil_isHermitian_real {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure k) (x : Fin 3 → ℝ) :
    (bodyFrameDipoleGroundPencil m ν side Z U u (fun i => (x i : ℂ))).IsHermitian := by
  have hHerm (i : Fin 3) : (bodyFrameDipoleCartesianGroundMatrix m ν side Z U u i).IsHermitian :=
    ground_chargeObservableMatrix_isHermitian m ν side Z U (fun w => w i) u
  simp only [bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  unfold Matrix.IsHermitian
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, fun i => (hHerm i).eq]

/-- The actual first axial charge moment equals its complex-linear dipole pencil. -/
theorem bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil {k : ℕ} {a : Type*}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (hk : 0 < k) (hkN : k ≤ (nuclearFragment m ν side).electrons) (u : a → sobolevGraphClosure k)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν side) Z k (u i)) (z : Fin 3 → ℂ) :
    bodyFrameComplexAxialGroundMatrix m ν side Z U z 1 u = bodyFrameDipoleGroundPencil m ν side Z U u z := by
  change bodyFrameChargeObservableGroundMatrix m ν side Z U (fun w => complexCoulombAxial z w ^ 1) u = _
  simp only [pow_one, bodyFrameDipoleGroundPencil, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  refine ground_chargeObservableMatrix_eq_sum m ν side Z U _ (fun i w => (w i : ℂ)) z u (fun _ => rfl)
    (fun i a b s => ?_)
  exact integrable_ground_chargeObservable m ν side Z U hk hkN (u a) (u b) (hu a) (hu b) s _
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous) 1 1 zero_le_one
    (fun w => by simpa only [Complex.norm_real, one_mul, pow_one] using PiLp.norm_apply_le w i)

/-- Realize a compressed ground-basis matrix on the ambient space by
extending its action by zero on the orthogonal complement. -/
def capGroundBasisMatrixLift {E a : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype a] [DecidableEq a]
    (W : Submodule ℂ E) (basis : Module.Basis a ℂ W) (A : Matrix a a ℂ) : E →ₗ[ℂ] E :=
  W.subtype.comp ((Matrix.toLin basis basis A).comp W.orthogonalProjection.toLinearMap)

theorem capCompressedGroundBasisMatrixLift_toMatrix {E a : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype a] [DecidableEq a]
    (W : Submodule ℂ E) (basis : Module.Basis a ℂ W) (A : Matrix a a ℂ) :
    (capCompressedLinearMap W (capGroundBasisMatrixLift W basis A)).toMatrix basis basis = A := by
  have hMap : capCompressedLinearMap W (capGroundBasisMatrixLift W basis A) = Matrix.toLin basis basis A := by
    apply LinearMap.ext
    intro x
    change W.orthogonalProjection
      (↑(Matrix.toLin basis basis A (W.orthogonalProjection (x : E))) : E) = Matrix.toLin basis basis A x
    simp only [Submodule.orthogonalProjection_mem_subspace_eq_self]
  rw [hMap, LinearMap.toMatrix_toLin]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
/-- The physical cubic cap step with the actual compressed cubic matrices and
dipole pencil, realized in any basis of the current compression subspace. -/
theorem bodyFrameCapCubicMoment_slices_mem_physical_compressionNext
    {n : ℕ} {E a b : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : a → sobolevGraphClosure S.card) (v : b → sobolevGraphClosure (n - S.card))
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (W : Submodule ℂ E) (basis : Module.Basis a ℂ W) (slice : b → W)
    (d : Fin 3 → ℝ)
    (hd : (bodyFrameDipoleGroundPencil m ν true Z₂ U₂ v (fun i => (d i : ℂ))).PosDef)
    {C : Set UnitSpatialSphere} (hC : IsOpen C) (hNonempty : C.Nonempty) :
    let ξ (p : a × b) := basis.repr (slice p.2) p.1
    let L (z : Fin 3 → ℂ) (k : ℕ) := bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ z k u
    let P (e : UnitSpatialSphere) := bodyFramePhysicalQuarticGroundMatrix m ν Z₁ Z₂ S U₁ U₂ u v e.val
    let M (i j l : Fin 3) := capGroundBasisMatrixLift W basis (bodyFrameSTFCubicGroundMatrix m ν false Z₁ U₁ u i j l)
    (∀ z ∈ complexNullCone, L z 1 = 0 ∧ L z 2 = 0) →
    (∀ e ∈ C, (P e).PosSemidef) → (∀ e ∈ C, (star ξ ⬝ᵥ (P e) *ᵥ ξ).re ≤ 0) →
    ∀ l, (slice l : E) ∈ capCompressionNext W (fun ijk : Fin 3 × Fin 3 × Fin 3 => M ijk.1 ijk.2.1 ijk.2.2) := by
  intro ξ L P M hLower hPos hExp
  have hM (i j l : Fin 3) : (capCompressedLinearMap W (M i j l)).toMatrix basis basis =
      bodyFrameSTFCubicGroundMatrix m ν false Z₁ U₁ u i j l :=
    capCompressedGroundBasisMatrixLift_toMatrix W basis _
  refine bodyFrameCapCubicMoment_slices_mem_compressionNext m ν Z₁ Z₂ S U₁ U₂ u v
    h₁ h₂ hNeutral₁ hNeutral₂ hu hv W basis M slice (bodyFrameDipoleGroundPencil m ν true Z₂ U₂ v)
    (bodyFrameDipoleGroundPencil_isHermitian_real m ν true Z₂ U₂ v) d hd hC hNonempty
    ?_ ?_ ?_ hLower ?_ ?_ hPos hExp
  · intro i j l
    simp only [hM]
    exact bodyFrameSTFCubicGroundMatrix_swapFirst m ν false Z₁ U₁ u i j l
  · intro i j l
    simp only [hM]
    exact bodyFrameSTFCubicGroundMatrix_swapLast m ν false Z₁ U₁ u i j l
  · intro i
    simp only [hM]
    exact bodyFrameSTFCubicGroundMatrix_trace m ν false Z₁ U₁ h₁ hNeutral₁.le u hu i
  · intro z hz
    simp only [hM]
    exact bodyFrameComplexAxialGroundMatrix_three_eq_stfCubic_on_cone m ν false Z₁ U₁
      h₁ hNeutral₁.le u hu z hz
  · intro z _
    exact bodyFrameComplexAxialGroundMatrix_one_eq_dipolePencil m ν true Z₂ U₂ h₂ hNeutral₂.le v hv z

end Isomerization
