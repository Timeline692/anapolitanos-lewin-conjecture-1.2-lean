import Isomerization.CoulombIntegrability
import Mathlib.Analysis.Calculus.ContDiff.Operations

open Set MeasureTheory Metric
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

private def electronInsertion {n : ℕ} (i : Fin (n + 1)) : Spatial →L[ℝ] Positions (n + 1) :=
  ContinuousLinearMap.pi fun j => if j = i then ContinuousLinearMap.id ℝ Spatial else 0

private theorem electronInsertion_apply {n : ℕ} (i : Fin (n + 1)) (z : Spatial) :
    electronInsertion i z = Pi.single i z := by
  funext j
  by_cases h : j = i
  · subst j
    simp [electronInsertion]
  · simp [electronInsertion, h]

private theorem insertNth_eq_add {n : ℕ} (i : Fin (n + 1)) (y : Positions n) (z : Spatial) :
    i.insertNth z y = electronInsertion i z + i.insertNth 0 y := by
  rw [electronInsertion_apply]
  funext j
  by_cases h : j = i
  · subst j
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp [Fin.succAbove_ne]

private theorem smooth_electron_slice {n : ℕ} {f : Positions (n + 1) → ℂ}
    (hf : ContDiff ℝ ∞ f) (i : Fin (n + 1)) (y : Positions n) :
    ContDiff ℝ ∞ (fun z => f (i.insertNth z y)) := by
  rw [show (fun z => f (i.insertNth z y)) =
    (fun z => f (electronInsertion i z + i.insertNth 0 y)) by
    funext z
    rw [insertNth_eq_add i y z]]
  exact hf.comp ((electronInsertion i).contDiff.add contDiff_const)

private theorem compact_electron_slice {n : ℕ} {f : Positions (n + 1) → ℂ}
    (hc : HasCompactSupport f) (i : Fin (n + 1)) (y : Positions n) :
    HasCompactSupport (fun z => f (i.insertNth z y)) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hc.isBounded
  have hsub : Function.support (fun z => f (i.insertNth z y)) ⊆
      closedBall (0 : Spatial) R := by
    intro z hz
    have hs : i.insertNth z y ∈ Function.support f := hz
    have hcfg := hR (subset_tsupport f hs)
    rw [mem_closedBall_zero_iff] at hcfg ⊢
    have hnorm : ‖(i.insertNth z y : Positions (n + 1)) i‖ ≤
        ‖(i.insertNth z y : Positions (n + 1))‖ :=
      norm_le_pi_norm (i.insertNth z y : Positions (n + 1)) i
    rw [Fin.insertNth_apply_same] at hnorm
    exact hnorm.trans hcfg
  exact (isCompact_closedBall (0 : Spatial) R).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)

private theorem fderiv_electron_slice {n : ℕ} {f : Positions (n + 1) → ℂ}
    (hf : Differentiable ℝ f) (i : Fin (n + 1)) (y : Positions n) (z w : Spatial) :
    fderiv ℝ (fun u => f (i.insertNth u y)) z w =
      fderiv ℝ f (i.insertNth z y) (Pi.single i w) := by
  have hslice : HasFDerivAt (fun u : Spatial => (i.insertNth u y : Positions (n + 1)))
      (electronInsertion i) z := by
    rw [show (fun u : Spatial => i.insertNth u y) =
      (fun u : Spatial => electronInsertion i u + i.insertNth 0 y)
      from funext (insertNth_eq_add i y)]
    exact (electronInsertion i).hasFDerivAt.add_const _
  have hd := (hf (i.insertNth z y)).hasFDerivAt.comp z hslice
  change fderiv ℝ (f ∘ fun u : Spatial => i.insertNth u y) z w = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, electronInsertion_apply]

private theorem integrate_one_electron {n : ℕ} (i : Fin (n + 1))
    {g : Positions (n + 1) → ℝ} (hg : Integrable g) :
    (∫ x, g x) = ∫ y : Positions n, ∫ z : Spatial, g (i.insertNth z y) := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Spatial) i
  have hp : MeasurePreserving split :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Spatial) i
  let h : Spatial × Positions n → ℝ := fun p => g (split.symm p)
  have hh : Integrable h := (hp.symm.integrable_comp_emb split.symm.measurableEmbedding).mpr hg
  calc
    (∫ x, g x) = ∫ p, h p := by
      exact (hp.symm.integral_comp split.symm.measurableEmbedding g).symm
    _ = ∫ y : Positions n, ∫ z : Spatial, h (z, y) := integral_prod_symm _ hh
    _ = ∫ y : Positions n, ∫ z : Spatial, g (i.insertNth z y) := rfl

private theorem integrable_outer_electron_integral {n : ℕ} (i : Fin (n + 1))
    {g : Positions (n + 1) → ℝ} (hg : Integrable g) :
    Integrable (fun y : Positions n => ∫ z : Spatial, g (i.insertNth z y)) := by
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Spatial) i
  have hp : MeasurePreserving split :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Spatial) i
  have hh : Integrable (fun p => g (split.symm p)) :=
    (hp.symm.integrable_comp_emb split.symm.measurableEmbedding).mpr hg
  exact hh.swap.integral_prod_left

private theorem lift_spatial_estimate {n : ℕ} (i : Fin (n + 1))
    (kernel : Spatial → Positions n → ℝ) (ε C : ℝ)
    (single : ∀ (y : Positions n) (u : Spatial → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ z, kernel z y * ‖u z‖ ^ 2) ≤
        ε * (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
        C * (∫ z, ‖u z‖ ^ 2))
    {f : Positions (n + 1) → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hpot : Integrable (fun x =>
      kernel (x i) (fun j => x (i.succAbove j)) * ‖f x‖ ^ 2)) :
    (∫ x, kernel (x i) (fun j => x (i.succAbove j)) * ‖f x‖ ^ 2) ≤
      ε * (∫ x, ∑ k : Fin 3, ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2) +
      C * (∫ x, ‖f x‖ ^ 2) := by
  let P : Positions (n + 1) → ℝ :=
    fun x => kernel (x i) (fun j => x (i.succAbove j)) * ‖f x‖ ^ 2
  let T : Positions (n + 1) → ℝ :=
    fun x => ∑ k : Fin 3, ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2
  let M : Positions (n + 1) → ℝ := fun x => ‖f x‖ ^ 2
  have hT : Integrable T := by
    apply integrable_finset_sum
    intro k _
    exact continuous_compact_mass_integrable
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ (coordinateDirection i k))
  have hM : Integrable M := continuous_compact_mass_integrable hf.continuous hc
  change (∫ x, P x) ≤ ε * (∫ x, T x) + C * (∫ x, M x)
  rw [integrate_one_electron i hpot, integrate_one_electron i hT, integrate_one_electron i hM,
    ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_outer_electron_integral i hT).const_mul ε)
      ((integrable_outer_electron_integral i hM).const_mul C)]
  apply integral_mono (integrable_outer_electron_integral i hpot)
    (((integrable_outer_electron_integral i hT).const_mul ε).add
      ((integrable_outer_electron_integral i hM).const_mul C))
  intro y
  let u : Spatial → ℂ := fun z => f (i.insertNth z y)
  have hb := single y u (smooth_electron_slice hf i y)
    (compact_electron_slice hc i y)
  have hdf := fderiv_electron_slice (hf.differentiable (by simp)) i y
  simpa only [P, T, M, u, coordinateDirection, hdf, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove] using hb

/-- A bound in one electron coordinate lifts to the molecular form with
the same constants. The centre can vary with the other electron
coordinates because it is held fixed in each slice. -/
theorem lift_coulomb_slice_bound {n : ℕ} (i : Fin (n + 1))
    (center : Positions n → Spatial) (ε C : ℝ)
    (single : ∀ (a : Spatial) (u : Spatial → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ z, invDistance z a * ‖u z‖ ^ 2) ≤
        ε * (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
        C * (∫ z, ‖u z‖ ^ 2))
    {f : Positions (n + 1) → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hpot : Integrable (fun x =>
      invDistance (x i) (center (fun j => x (i.succAbove j))) * ‖f x‖ ^ 2)) :
    (∫ x, invDistance (x i) (center (fun j => x (i.succAbove j))) * ‖f x‖ ^ 2) ≤
      ε * (∫ x, ∑ k : Fin 3, ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2) +
      C * (∫ x, ‖f x‖ ^ 2) :=
  lift_spatial_estimate i (fun z y => invDistance z (center y)) ε C
    (fun y => single (center y)) hf hc hpot

/-- The spatial estimate lifts to every electron--nucleus interaction. -/
theorem lift_electron_nucleus_bound {n : ℕ} (i : Fin n) (a : Spatial) (ε C : ℝ)
    (single : ∀ (b : Spatial) (u : Spatial → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ z, invDistance z b * ‖u z‖ ^ 2) ≤
        ε * (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
        C * (∫ z, ‖u z‖ ^ 2))
    {f : Positions n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, invDistance (x i) a * ‖f x‖ ^ 2) ≤
      ε * (∫ x, ∑ k : Fin 3, ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2) +
      C * (∫ x, ‖f x‖ ^ 2) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    exact lift_coulomb_slice_bound i (fun _ => a) ε C single hf hc
      (integrable_weighted_electron_nucleus i a (hf.continuous.norm.pow 2)
        (hc.norm.mono fun _ => by simp))

/-- A second electron is a fixed centre when taking a slice in the first
electron's variable, so the same constants also bound its interaction. -/
theorem lift_electron_electron_bound {n : ℕ} (i j : Fin n) (hij : i ≠ j) (ε C : ℝ)
    (single : ∀ (b : Spatial) (u : Spatial → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ z, invDistance z b * ‖u z‖ ^ 2) ≤
        ε * (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
        C * (∫ z, ‖u z‖ ^ 2))
    {f : Positions n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, invDistance (x i) (x j) * ‖f x‖ ^ 2) ≤
      ε * (∫ x, ∑ k : Fin 3, ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2) +
      C * (∫ x, ‖f x‖ ^ 2) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
    exact lift_coulomb_slice_bound i (fun y => y k) ε C single hf hc
      (integrable_weighted_electron_electron i (i.succAbove k) (hf.continuous.norm.pow 2)
        (hc.norm.mono fun _ => by simp))

/-- The form estimate for moving one Coulomb centre lifts to all electronic
coordinates, with the same position-dependent mass coefficient. -/
theorem lift_coulomb_shift_bound {n : ℕ} (i : Fin n) (a b : Spatial) (ε C : ℝ)
    (single : ∀ (u : Spatial → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u →
      (∫ z, |invDistance z a - invDistance z b| * ‖u z‖ ^ 2) ≤
        ε * (∫ z, ∑ k : Fin 3, ‖fderiv ℝ u z (EuclideanSpace.single k 1)‖ ^ 2) +
        C * (∫ z, ‖u z‖ ^ 2))
    {f : Positions n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, |invDistance (x i) a - invDistance (x i) b| * ‖f x‖ ^ 2) ≤
      ε * (∫ x, ∑ k : Fin 3, ‖fderiv ℝ f x (coordinateDirection i k)‖ ^ 2) +
      C * (∫ x, ‖f x‖ ^ 2) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hweight : HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
      hc.norm.mono fun _ => by simp
    have ha := integrable_weighted_electron_nucleus i a (hf.continuous.norm.pow 2) hweight
    have hb := integrable_weighted_electron_nucleus i b (hf.continuous.norm.pow 2) hweight
    have hpot : Integrable (fun x => |invDistance (x i) a - invDistance (x i) b| * ‖f x‖ ^ 2) :=
      (ha.sub hb).abs.congr (.of_forall fun x => by
        change |invDistance (x i) a * ‖f x‖ ^ 2 - invDistance (x i) b * ‖f x‖ ^ 2| = _
        rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (‖f x‖))])
    exact lift_spatial_estimate i (fun z _ => |invDistance z a - invDistance z b|)
      ε C (fun _ => single) hf hc hpot

end Isomerization
