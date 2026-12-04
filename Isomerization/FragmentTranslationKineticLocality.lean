import Isomerization.FragmentTranslationClosedDerivative

open Filter Set Metric MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The corrected weak derivative is the original weak derivative wherever
the one-electron differential is the identity on an open region. -/
theorem fragmentTranslationClosedDerivative_ae_on_rigidRegion (r : ℝ) (c y : ι → Spatial)
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    {O : Set Spatial} (hO : IsOpen O)
    (hRigid : ∀ z ∈ O, fderiv ℝ (fragmentTranslationMap r c y) z = ContinuousLinearMap.id ℝ Spatial)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    ∀ᵐ x : Positions n ∂volume, x i ∈ O →
      fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u x =
        u.val (s, some (i, j)) x := by
  filter_upwards [fragmentTranslationClosedDerivative_ae r c y H hSmooth hLip hJ hB u s i j]
    with x hWeak hx
  have hInv : fragmentTranslationInverseAxis H (x i) j = EuclideanSpace.single j 1 := by
    have h := congrArg (fun T : Spatial →L[ℝ] Spatial => T (EuclideanSpace.single j 1))
      (inverse_fragmentTranslationDifferential_eq r c y H hMap hSmooth A hA (x i))
    change (A (x i)).symm (EuclideanSpace.single j 1) = fragmentTranslationInverseAxis H (x i) j at h
    rw [← h]
    have hId := (hA (x i)).trans (hRigid (x i) hx)
    have hApp := congrArg (fun T : Spatial →L[ℝ] Spatial =>
      T ((A (x i)).symm (EuclideanSpace.single j 1))) hId
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearMap.id_apply] using hApp.symm
  have hLog : (fun z => Real.log (fragmentTranslationSingleJacobian r c y z)) =ᶠ[𝓝 (x i)]
      fun _ => (0 : ℝ) := by
    filter_upwards [hO.mem_nhds hx] with z hz
    change Real.log ((fderiv ℝ (fragmentTranslationMap r c y) z).det) = 0
    rw [hRigid z hz, show (ContinuousLinearMap.id ℝ Spatial).det = 1 from LinearMap.det_id, Real.log_one]
  have hCoeff : fragmentTranslationLogCoefficient r c y H (x i) j = 0 := by
    unfold fragmentTranslationLogCoefficient
    rw [hLog.fderiv_eq]
    simp
  rw [hWeak]
  change (∑ k : Fin 3, fragmentTranslationInverseAxis H (x i) j k • u.val (s, some (i, k)) x) -
      fragmentTranslationLogCoefficient r c y H (x i) j • u.val (s, none) x = _
  rw [hInv, hCoeff, zero_smul, sub_zero, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single_apply]
  · intro k _ hkj
    simp [EuclideanSpace.single_apply, hkj]
  · simp

/-- Inside any rigid electronic core the kinetic expression is unchanged.
Only configurations where the given electron is outside all open cores can
contribute to the corresponding kinetic difference. -/
theorem fragmentTranslationClosedDerivative_ae_on_fragmentCores (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    ∀ᵐ x : Positions n ∂volume, (∃ a, dist (x i) (c a) < r / 8) →
      fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u x =
        u.val (s, some (i, j)) x := by
  let O := ⋃ a, ball (c a) (r / 8)
  have hO : IsOpen O := isOpen_iUnion fun _ => isOpen_ball
  have hRigid (z : Spatial) (hz : z ∈ O) :
      fderiv ℝ (fragmentTranslationMap r c y) z = ContinuousLinearMap.id ℝ Spatial := by
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    exact fderiv_fragmentTranslationMap_eq_on_core r hr c y hSep a z (mem_ball.mp ha)
  exact (fragmentTranslationClosedDerivative_ae_on_rigidRegion r c y H hMap hSmooth hLip hJ hB
    A hA hO hRigid u s i j).mono fun x h ⟨a, ha⟩ => h (mem_iUnion.mpr ⟨a, mem_ball.mpr ha⟩)

/-- The change of each closed kinetic component is an integral over the
positions for which its electron lies outside all open fragment cores. -/
theorem fragmentTranslationKineticDifference_eq_integral_coreExterior (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    let d := fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u
    let w := u.val (s, some (i, j))
    ‖d‖ ^ 2 - ‖w‖ ^ 2 =
      ∫ x in {x : Positions n | ∀ a, r / 8 ≤ dist (x i) (c a)}, ‖d x‖ ^ 2 - ‖w x‖ ^ 2 := by
  classical
  intro d w
  let S : Set (Positions n) := {x | ∀ a, r / 8 ≤ dist (x i) (c a)}
  have hClosed : IsClosed S := by
    have hSet : S = ⋂ a, {x : Positions n | r / 8 ≤ dist (x i) (c a)} := by
      ext x
      simp only [S, mem_iInter, mem_setOf_eq]
    rw [hSet]
    exact isClosed_iInter fun a => isClosed_le continuous_const ((continuous_apply i).dist continuous_const)
  rw [spinorL2_norm_sq_eq_integral, spinorL2_norm_sq_eq_integral,
    ← integral_sub (spinorL2_integrable_norm_sq d) (spinorL2_integrable_norm_sq w),
    ← integral_indicator hClosed.measurableSet]
  apply integral_congr_ae
  filter_upwards [fragmentTranslationClosedDerivative_ae_on_fragmentCores r hr c y hSep H hMap
    hSmooth hLip hJ hB A hA u s i j] with x hx
  by_cases hIn : x ∈ S
  · exact (indicator_of_mem hIn (fun x : Positions n => ‖d x‖ ^ 2 - ‖w x‖ ^ 2)).symm
  · have hNear : ∃ a, dist (x i) (c a) < r / 8 := by
      change ¬ ∀ a, r / 8 ≤ dist (x i) (c a) at hIn
      obtain ⟨a, ha⟩ := not_forall.mp hIn
      exact ⟨a, lt_of_not_ge ha⟩
    have h := hx hNear
    change d x = w x at h
    rw [indicator_of_notMem hIn, h, sub_self]

/-- The absolute kinetic error of each electron component is bounded by
the original mass and derivative density of that electron outside the cores. -/
theorem abs_fragmentTranslationKineticDifference_le_coreExterior (r : ℝ) (hr : 0 < r)
    (c y : ι → Spatial) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (H : Spatial ≃ₜ Spatial) (hMap : (H : Spatial → Spatial) = fragmentTranslationMap r c y)
    (hSmooth : ContDiff ℝ ∞ (H.symm : Spatial → Spatial)) (hLip : LipschitzWith 2 H.symm)
    (hJ : ∀ z, 0 < fragmentTranslationSingleJacobian r c y z) {B : ℝ}
    (hB : ∀ z, ‖fderiv ℝ (fun w => Real.log (fragmentTranslationSingleJacobian r c y w)) z‖ ≤ B)
    (A : Spatial → Spatial ≃L[ℝ] Spatial)
    (hA : ∀ z, (A z : Spatial →L[ℝ] Spatial) = fderiv ℝ (fragmentTranslationMap r c y) z)
    (u : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (j : Fin 3) :
    let d := fragmentTranslationClosedDerivative r c y H hSmooth hLip hJ hB s i j u
    let w := u.val (s, some (i, j))
    |‖d‖ ^ 2 - ‖w‖ ^ 2| ≤ (9 + 2 * B ^ 2) *
      (∫ x in {x : Positions n | ∀ a, r / 8 ≤ dist (x i) (c a)},
        ‖u.val (s, none) x‖ ^ 2 + ∑ k : Fin 3, ‖u.val (s, some (i, k)) x‖ ^ 2) := by
  intro d w
  let S : Set (Positions n) := {x | ∀ a, r / 8 ≤ dist (x i) (c a)}
  let p (x : Positions n) := ‖d x‖ ^ 2 - ‖w x‖ ^ 2
  let q (x : Positions n) := ‖u.val (s, none) x‖ ^ 2 + ∑ k : Fin 3, ‖u.val (s, some (i, k)) x‖ ^ 2
  have hP : Integrable p := (spinorL2_integrable_norm_sq d).sub (spinorL2_integrable_norm_sq w)
  have hQ : Integrable q := (spinorL2_integrable_norm_sq (u.val (s, none))).add
    (integrable_finset_sum _ fun k _ => spinorL2_integrable_norm_sq (u.val (s, some (i, k))))
  have hAE : ∀ᵐ x : Positions n ∂volume, |p x| ≤ (9 + 2 * B ^ 2) * q x := by
    filter_upwards [fragmentTranslationClosedDerivative_sq_le_ae r c y H hSmooth hLip hJ hB u s i j]
      with x h
    let mass := ‖u.val (s, none) x‖ ^ 2
    let deri := ∑ k : Fin 3, ‖u.val (s, some (i, k)) x‖ ^ 2
    have hMass : 0 ≤ mass := sq_nonneg _
    have hDeri : 0 ≤ deri := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hW : ‖w x‖ ^ 2 ≤ deri := Finset.single_le_sum (fun k _ => sq_nonneg
      ‖u.val (s, some (i, k)) x‖) (Finset.mem_univ j)
    change ‖d x‖ ^ 2 ≤ 8 * deri + 2 * B ^ 2 * mass at h
    change |‖d x‖ ^ 2 - ‖w x‖ ^ 2| ≤ (9 + 2 * B ^ 2) * (mass + deri)
    apply abs_le.mpr
    constructor <;> nlinarith only [h, hMass, hDeri, hW, sq_nonneg ‖d x‖, sq_nonneg ‖w x‖,
      mul_nonneg (sq_nonneg B) hDeri]
  rw [fragmentTranslationKineticDifference_eq_integral_coreExterior r hr c y hSep H hMap hSmooth
    hLip hJ hB A hA u s i j]
  change |∫ x in S, p x| ≤ (9 + 2 * B ^ 2) * ∫ x in S, q x
  rw [← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono_ae hP.abs.integrableOn (hQ.const_mul _).integrableOn (ae_restrict_of_ae hAE)

end Isomerization
