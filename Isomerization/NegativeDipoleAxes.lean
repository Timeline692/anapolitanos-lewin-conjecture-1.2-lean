import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Basic

open Set
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit directions of a dipole that interact strictly negatively with the
given nonzero gradient. -/
def negativeDipoleAxes (g : E) : Set E := {u | ‖u‖ = 1 ∧ ⟪g, u⟫_ℝ < 0}

private def radialNormalize (x : E) : E := ‖x‖⁻¹ • x

private theorem norm_radialNormalize {x : E} (hx : x ≠ 0) : ‖radialNormalize x‖ = 1 := by
  rw [radialNormalize, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

private theorem continuousOn_radialNormalize {s : Set E} (hs : ∀ x ∈ s, x ≠ 0) :
    ContinuousOn radialNormalize s :=
  (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr (hs x hx)).smul continuousOn_id

private theorem radialNormalize_mem_negativeDipoleAxes {g x : E} (hx : ⟪g, x⟫_ℝ < 0) :
    radialNormalize x ∈ negativeDipoleAxes g := by
  have hne : x ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hx
    exact lt_irrefl _ hx
  refine ⟨norm_radialNormalize hne, ?_⟩
  change ⟪g, ‖x‖⁻¹ • x⟫_ℝ < 0
  rw [real_inner_smul_right]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hne)) hx

private theorem negativeSelf_inner {g : E} (hg : g ≠ 0) : ⟪g, -g⟫_ℝ < 0 := by
  rw [inner_neg_right, real_inner_self_eq_norm_sq]
  exact neg_lt_zero.mpr (pow_pos (norm_pos_iff.mpr hg) 2)

/-- The open attractive hemisphere is the radial image of a convex open
half-space. -/
theorem isPathConnected_negativeDipoleAxes {g : E} (hg : g ≠ 0) :
    IsPathConnected (negativeDipoleAxes g) := by
  let H : Set E := {x | ⟪g, x⟫_ℝ < 0}
  have hConvex : Convex ℝ H := convex_halfSpace_lt (innerSL ℝ g).toLinearMap.isLinear 0
  have hH : IsPathConnected H := hConvex.isPathConnected ⟨-g, negativeSelf_inner hg⟩
  have hContinuous : ContinuousOn radialNormalize H := continuousOn_radialNormalize fun x hx => by
    intro h
    have hx' : ⟪g, x⟫_ℝ < 0 := hx
    rw [h, inner_zero_right] at hx'
    exact lt_irrefl _ hx'
  have hImage : radialNormalize '' H = negativeDipoleAxes g := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact radialNormalize_mem_negativeDipoleAxes hx
    · intro hy
      refine ⟨y, hy.2, ?_⟩
      simp only [radialNormalize, hy.1, inv_one, one_smul]
  exact hImage ▸ hH.image' hContinuous

/-- A path-connected parameter domain of nonvanishing gradients has a
path-connected family of attractive dipole axes. Each fibre joins the
continuous section given by its negative normalized gradient. -/
theorem isPathConnected_negativeDipoleAxisFamily {B : Type*} [TopologicalSpace B]
    {s : Set B} (hs : IsPathConnected s) {g : B → E} (hCont : ContinuousOn g s)
    (hg : ∀ b ∈ s, g b ≠ 0) :
    IsPathConnected {p : B × E | p.1 ∈ s ∧ p.2 ∈ negativeDipoleAxes (g p.1)} := by
  let A : Set (B × E) := {p | p.1 ∈ s ∧ p.2 ∈ negativeDipoleAxes (g p.1)}
  let sectionAxis : B → B × E := fun b => (b, radialNormalize (-g b))
  have hAxis (b : B) (hb : b ∈ s) : radialNormalize (-g b) ∈ negativeDipoleAxes (g b) :=
    radialNormalize_mem_negativeDipoleAxes (negativeSelf_inner (hg b hb))
  have hSection : ContinuousOn sectionAxis s := by
    have hRay : ContinuousOn (radialNormalize : E → E) ({0}ᶜ : Set E) :=
      continuousOn_radialNormalize fun _ hx => hx
    refine continuousOn_id.prodMk (hRay.comp hCont.neg ?_)
    exact fun b hb => neg_ne_zero.mpr (hg b hb)
  have hSections : IsPathConnected (sectionAxis '' s) := hs.image' hSection
  have hSectionIn : sectionAxis '' s ⊆ A := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨hb, hAxis b hb⟩
  have hFibre (p : B × E) (hp : p ∈ A) : JoinedIn A p (sectionAxis p.1) := by
    let insertAxis : E → B × E := fun u => (p.1, u)
    have hInsert : Continuous insertAxis := continuous_const.prodMk continuous_id
    have hConnected : IsPathConnected (insertAxis '' negativeDipoleAxes (g p.1)) :=
      (isPathConnected_negativeDipoleAxes (hg p.1 hp.1)).image hInsert
    have hJoin := hConnected.joinedIn p ⟨p.2, hp.2, rfl⟩
      (sectionAxis p.1) ⟨_, hAxis p.1 hp.1, rfl⟩
    exact hJoin.mono (fun _ ⟨_, hu, heq⟩ => heq ▸ ⟨hp.1, hu⟩)
  refine isPathConnected_iff.mpr ⟨(isPathConnected_iff.mp hSections).1.mono hSectionIn, ?_⟩
  intro p hp q hq
  have hCenter := hSections.joinedIn (sectionAxis p.1) ⟨_, hp.1, rfl⟩
    (sectionAxis q.1) ⟨_, hq.1, rfl⟩
  exact (hFibre p hp).trans ((hCenter.mono hSectionIn).trans (hFibre q hq).symm)

end Isomerization
