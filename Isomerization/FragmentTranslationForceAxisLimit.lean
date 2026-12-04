import Isomerization.FragmentTranslationForceDirection
import Isomerization.PhysicalOverlapMassBound

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- The signed finite force difference weighted by the common retained
mass, at the undisplaced geometry. -/
def fragmentTranslationPhysicalForceOverlapLimit (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c h : ι → Spatial) (T : Finset (Positions m.electrons))
    (σ d : Positions m.electrons → ℝ) : ℝ :=
  ∫ x, d x ^ 2 * ∑ s ∈ T, σ s *
    fragmentTranslationPhysicalCoulombForce m Y r c 0 h (x + s)

theorem integrable_fragmentTranslationPhysicalForceOverlapLimit_density
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c h : ι → Spatial)
    (T : Finset (Positions m.electrons)) (σ d : Positions m.electrons → ℝ)
    (u : sobolevGraphClosure m.electrons) (hd : Measurable d)
    (hd₀ : ∀ x, 0 ≤ d x)
    (hdb : ∀ s ∈ T, ∀ x, d (x - s) ≤ spinMassAmplitude (fun s z => u.val (s, none) z) x) :
    Integrable (fun x => d x ^ 2 * ∑ s ∈ T, σ s *
      fragmentTranslationPhysicalCoulombForce m Y r c 0 h (x + s)) := by
  let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
  let b := spinMassAmplitude (fun s z => u.val (s, none) z)
  have hb₀ (x : Positions m.electrons) : 0 ≤ b x := Real.sqrt_nonneg _
  have hbSq (x : Positions m.electrons) :
      b x ^ 2 = spinMassDensity (fun s z => u.val (s, none) z) x :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨C, hC, hInt⟩ := exists_closedFragmentTranslationCoulombSlope_as_force_integral (ι := ι)
  have hSmall : (∑ a, ‖(0 : ι → Spatial) a‖) ≤ r / (2 * C) := by
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  have hFull : Integrable (fun x => K x * b x ^ 2) := by
    simp_rw [hbSq]
    exact (hInt r hr c 0 h hSmall m Y u).1
  have hK : Measurable K := measurable_fragmentTranslationPhysicalCoulombForce m Y r c 0 h
  have hShift (s : Positions m.electrons) (hs : s ∈ T) : Integrable (fun x => d x ^ 2 * K (x + s)) := by
    have hd' := (hd.comp (measurable_id.sub measurable_const : Measurable (fun x => x - s))).pow_const 2
    have hTerm : Integrable (fun x => K x * d (x - s) ^ 2) := by
      refine hFull.norm.mono' (hK.mul hd').aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      simp only [norm_mul, norm_pow, Real.norm_of_nonneg (hb₀ x), Real.norm_of_nonneg (hd₀ (x - s))]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hd₀ _) (hb₀ _)).mpr (hdb s hs x)) (norm_nonneg _)
    refine ((measurePreserving_add_right volume s).integrable_comp_of_integrable hTerm).congr ?_
    exact Eventually.of_forall fun x => by simp only [Function.comp_apply, add_sub_cancel_right, mul_comm]
  have hSum : Integrable (fun x => ∑ s ∈ T, σ s * (d x ^ 2 * K (x + s))) :=
    integrable_finset_sum _ fun s hs => (hShift s hs).const_mul _
  refine hSum.congr ?_
  exact Eventually.of_forall fun x => by
    change (∑ s ∈ T, σ s * (d x ^ 2 * K (x + s))) = d x ^ 2 * ∑ s ∈ T, σ s * K (x + s)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring

/-- A positive signed radial overlap limit yields a quantitative mixed-force
component on one of the actual Cartesian axes of that fragment. -/
theorem exists_cartesian_axis_forceOverlapLimit_ge_abs [DecidableEq ι]
    (m : Molecule) (Y : Configuration m) (r : ℝ) (hr : 0 < r) (c : ι → Spatial)
    (a : ι) (e : Spatial) (he : ‖e‖ = 1)
    (T : Finset (Positions m.electrons)) (σ d : Positions m.electrons → ℝ)
    (u : sobolevGraphClosure m.electrons) (hd : Measurable d)
    (hd₀ : ∀ x, 0 ≤ d x)
    (hdb : ∀ s ∈ T, ∀ x, d (x - s) ≤ spinMassAmplitude (fun s z => u.val (s, none) z) x)
    (β : ℝ) (_hβ : 0 < β)
    (hRadial : β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) T σ d) :
    ∃ k : Fin 3, β / 3 ≤ |fragmentTranslationPhysicalForceOverlapLimit m Y r c
      (fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) T σ d| := by
  let v (k : Fin 3) := fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))
  let F (h : ι → Spatial) (x : Positions m.electrons) :=
    d x ^ 2 * ∑ s ∈ T, σ s * fragmentTranslationPhysicalCoulombForce m Y r c 0 h (x + s)
  let L (h : ι → Spatial) := fragmentTranslationPhysicalForceOverlapLimit m Y r c h T σ d
  have hI (k : Fin 3) : Integrable (fun x => e k * F (v k) x) :=
    (integrable_fragmentTranslationPhysicalForceOverlapLimit_density m Y r hr c (v k) T σ d u hd hd₀ hdb).const_mul _
  have hPoint (x : Positions m.electrons) : F (Pi.single a e) x = ∑ k : Fin 3, e k * F (v k) x := by
    let K (k : Fin 3) (s : Positions m.electrons) := fragmentTranslationPhysicalCoulombForce m Y r c 0 (v k) (x + s)
    have hF (s : Positions m.electrons) :
        fragmentTranslationPhysicalCoulombForce m Y r c 0 (Pi.single a e) (x + s) = ∑ k, e k * K k s :=
      fragmentTranslationPhysicalCoulombForce_radial_eq_sum_axes m Y r c 0 a e (x + s)
    calc
      _ = ∑ s ∈ T, ∑ k : Fin 3, d x ^ 2 * (σ s * (e k * K k s)) := by
        simp only [F, hF, Finset.mul_sum]
      _ = ∑ k : Fin 3, ∑ s ∈ T, d x ^ 2 * (σ s * (e k * K k s)) := Finset.sum_comm
      _ = _ := by
        simp only [F, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_congr rfl fun s _ => by dsimp only [K]; ring
  have hLin : L (Pi.single a e) = ∑ k : Fin 3, e k * L (v k) := by
    have hF : (fun x => F (Pi.single a e) x) = fun x => ∑ k : Fin 3, e k * F (v k) x := funext hPoint
    change (∫ x, F (Pi.single a e) x) = ∑ k : Fin 3, e k * ∫ x, F (v k) x
    rw [hF, integral_finset_sum _ (fun k _ => hI k)]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  by_contra! hNo
  have hCoord (k : Fin 3) : |e k| ≤ 1 := by
    have hN := (PiLp.norm_apply_le e k).trans_eq he
    simpa only [Real.norm_eq_abs] using hN
  have hOne (k : Fin 3) : |e k * L (v k)| < β / 3 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hCoord k)).trans_lt (hNo k)
  have hTotal : (∑ k : Fin 3, |e k * L (v k)|) < β := calc
    _ < ∑ _k : Fin 3, β / 3 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => hOne k
    _ = _ := by norm_num; ring
  have hStart : β ≤ L (Pi.single a e) := hRadial
  rw [hLin] at hStart
  have hUp : (∑ k : Fin 3, e k * L (v k)) ≤ ∑ k : Fin 3, |e k * L (v k)| :=
    (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
  exact (not_lt_of_ge hStart) (hUp.trans_lt hTotal)

end Isomerization
