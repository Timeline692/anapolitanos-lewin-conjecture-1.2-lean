import Isomerization.CoulombFormContinuity
import Isomerization.TranslationQuadraticExit

open Filter Set Metric
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

abbrev FragmentDisplacements (A : Type*) := EuclideanSpace ℝ (A × Fin 3)

/-- The displacement of one fragment in the Euclidean space of all translations. -/
def fragmentBlockDisplacement {A : Type*} (y : FragmentDisplacements A) (a : A) : Spatial :=
  WithLp.toLp 2 fun i => y (a, i)

theorem continuous_fragmentBlockDisplacement {A : Type*} [Fintype A] (a : A) :
    Continuous (fun y : FragmentDisplacements A => fragmentBlockDisplacement y a) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : A × Fin 3 => ℝ) (a, i))

theorem norm_fragmentBlockDisplacement_le {A : Type*} [Fintype A]
    (y : FragmentDisplacements A) (a : A) : ‖fragmentBlockDisplacement y a‖ ≤ ‖y‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum
    (fun b _ => Finset.sum_nonneg fun i _ => sq_nonneg ‖y (b, i)‖) (Finset.mem_univ a)

variable {A : Type*} [Fintype A] {m : Molecule}

private def fragmentTranslatedPositions (Y : Configuration m) (ν : Fin m.nuclei → A)
    (y : FragmentDisplacements A) : Positions m.nuclei :=
  fun j => Y.val j + fragmentBlockDisplacement y (ν j)

private theorem distance_fragmentTranslatedPositions_le (Y : Configuration m)
    (ν : Fin m.nuclei → A) (y : FragmentDisplacements A) (j k : Fin m.nuclei) :
    dist (dist (fragmentTranslatedPositions Y ν y j) (fragmentTranslatedPositions Y ν y k))
      (dist (Y.val j) (Y.val k)) ≤ 2 * ‖y‖ := by
  have h := dist_dist_dist_le (fragmentTranslatedPositions Y ν y j)
    (fragmentTranslatedPositions Y ν y k) (Y.val j) (Y.val k)
  have hEq (a : Fin m.nuclei) :
      dist (fragmentTranslatedPositions Y ν y a) (Y.val a) = ‖fragmentBlockDisplacement y (ν a)‖ := by
    rw [fragmentTranslatedPositions, dist_eq_norm, add_sub_cancel_left]
  rw [hEq, hEq] at h
  rw [two_mul]
  exact h.trans
    (add_le_add (norm_fragmentBlockDisplacement_le y (ν j)) (norm_fragmentBlockDisplacement_le y (ν k)))

private theorem fragmentTranslatedPositions_injective (Y : Configuration m)
    (ν : Fin m.nuclei → A) {R : ℝ}
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    {y : FragmentDisplacements A} (hy : y ∈ ball 0 R) :
    Function.Injective (fragmentTranslatedPositions Y ν y) := by
  intro j k hColl
  by_cases hLabel : ν j = ν k
  · apply Y.property
    have hSame : Y.val j + fragmentBlockDisplacement y (ν k) =
        Y.val k + fragmentBlockDisplacement y (ν k) := by
      simpa only [fragmentTranslatedPositions, hLabel] using hColl
    exact add_right_cancel hSame
  · have hMovement := distance_fragmentTranslatedPositions_le Y ν y j k
    rw [hColl, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at hMovement
    have hSmall : ‖y‖ < R := by simpa only [mem_ball, dist_zero_right] using hy
    linarith only [hMovement, hSep j k hLabel, hSmall]

/-- Real nuclear configurations on the displacement ball. The exterior value
only makes the energy a function on the ambient Euclidean space. -/
def fragmentTranslatedConfiguration (Y : Configuration m) (ν : Fin m.nuclei → A) {R : ℝ}
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    (y : FragmentDisplacements A) : Configuration m := by
  classical
  exact if hy : y ∈ ball 0 R then
    ⟨fragmentTranslatedPositions Y ν y, fragmentTranslatedPositions_injective Y ν hSep hy⟩
  else Y

theorem fragmentTranslatedConfiguration_apply (Y : Configuration m)
    (ν : Fin m.nuclei → A) {R : ℝ}
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k))
    {y : FragmentDisplacements A} (hy : y ∈ ball 0 R) (j : Fin m.nuclei) :
    (fragmentTranslatedConfiguration Y ν hSep y).val j =
      Y.val j + fragmentBlockDisplacement y (ν j) := by
  rw [fragmentTranslatedConfiguration, dif_pos hy]
  rfl

@[simp] theorem fragmentTranslatedConfiguration_zero (Y : Configuration m)
    (ν : Fin m.nuclei → A) {R : ℝ}
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k)) :
    fragmentTranslatedConfiguration Y ν hSep (0 : FragmentDisplacements A) = Y := by
  by_cases h : (0 : FragmentDisplacements A) ∈ ball 0 R
  · apply Subtype.ext
    funext j
    rw [fragmentTranslatedConfiguration_apply Y ν hSep h j]
    have hz : fragmentBlockDisplacement (0 : FragmentDisplacements A) (ν j) = 0 := rfl
    rw [hz, add_zero]
  · simp only [fragmentTranslatedConfiguration, dif_neg h]

theorem continuousOn_fragmentTranslatedConfiguration (Y : Configuration m)
    (ν : Fin m.nuclei → A) {R : ℝ}
    (hSep : ∀ j k, ν j ≠ ν k → 2 * R ≤ dist (Y.val j) (Y.val k)) :
    ContinuousOn (fragmentTranslatedConfiguration Y ν hSep) (ball 0 R) := by
  refine continuousOn_iff_continuous_restrict.mpr ?_
  apply continuous_induced_rng.mpr
  have hPos : Continuous (fragmentTranslatedPositions Y ν) :=
    continuous_pi fun j => continuous_const.add (continuous_fragmentBlockDisplacement (ν j))
  convert hPos.comp (continuous_subtype_val : Continuous ((↑) : (ball (0 : FragmentDisplacements A) R) → _)) using 1
  funext y
  funext j
  exact fragmentTranslatedConfiguration_apply Y ν hSep y.property j

/-- The quantitative exit occurs in the strict sublevel of the original
molecular ground energy, through collision-free translations of whole fragments. -/
theorem exists_groundEnergy_sixthOrder_translation_exit (Y : Configuration m)
    (ν : Fin m.nuclei → A) {r ρ D κ γ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ)
    (hTraceMargin : 2 * κ * (Fintype.card (A × Fin 3) : ℝ) < γ)
    (hSep : ∀ j k, ν j ≠ ν k → 2 * (2 * ρ * r) ≤ dist (Y.val j) (Y.val k))
    (hEntry : groundEnergy m Y < D) :
    let layout := fragmentTranslatedConfiguration Y ν hSep
    let E := groundEnergy m ∘ layout
    (∀ y ∈ ball (0 : FragmentDisplacements A) (2 * ρ * r),
      ∃ g : FragmentDisplacements A → ℝ, ContDiffAt ℝ 2 g y ∧ g y = E y ∧
        (∀ᶠ x in 𝓝 y, E x ≤ g x) ∧
        (∑ i, fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.basisFun (A × Fin 3) ℝ i)
          (EuclideanSpace.basisFun (A × Fin 3) ℝ i)) ≤ -(γ / r ^ (8 : ℕ))) →
    ∃ y, ‖y‖ = ρ * r ∧ groundEnergy m (layout y) < D - κ * ρ ^ 2 / r ^ (6 : ℕ) ∧
      JoinedIn {Z | groundEnergy m Z < D} Y (layout y) := by
  intro layout E hSupport
  have hLayout : ContinuousOn layout (ball 0 (2 * ρ * r)) :=
    continuousOn_fragmentTranslatedConfiguration Y ν hSep
  have hZero : layout 0 = Y := fragmentTranslatedConfiguration_zero Y ν hSep
  have hE : ContinuousOn E (ball 0 (2 * ρ * r)) :=
    (groundEnergy_continuous m).comp_continuousOn hLayout
  have hE0 : E 0 < D := by simpa only [E, Function.comp_apply, hZero] using hEntry
  obtain ⟨y, hy, hMargin, hPath⟩ :=
    exists_sixthOrder_exit_of_upper_trace hr hρ hκ hTraceMargin hE hE0 hSupport
  have hImage := hPath.map_continuousOn (hLayout.mono inter_subset_left)
  rw [hZero] at hImage
  exact ⟨y, hy, hMargin, hImage.mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)⟩

end Isomerization
