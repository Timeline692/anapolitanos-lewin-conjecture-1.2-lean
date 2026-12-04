import Isomerization.NegativeDipoleAxes
import Mathlib.Topology.Connected.LocPathConnected

open Set
open scoped InnerProductSpace

namespace Isomerization

/-- An open set of axes lifts to a path-connected set of frames under an open
continuous projection with connected nonempty fibres. The source is locally
path connected, as is the case for a manifold of labelled frames. -/
theorem isPathConnected_preimage_of_openProjection
    {X Y : Type*} [TopologicalSpace X] [LocPathConnectedSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (hOpen : IsOpenMap f) {s : Set Y}
    (hsOpen : IsOpen s) (hs : IsPathConnected s)
    (hFibre : ∀ y ∈ s, IsConnected (f ⁻¹' {y})) : IsPathConnected (f ⁻¹' s) := by
  have hPreOpen : IsOpen (f ⁻¹' s) := hsOpen.preimage hf
  apply hPreOpen.isConnected_iff_isPathConnected.mp
  have hPreMem {x : X} {y : Y} (hy : y ∈ s) (hxy : f x = y) : x ∈ f ⁻¹' s :=
    show f x ∈ s from hxy.symm ▸ hy
  obtain ⟨y₀, hy₀⟩ := (isPathConnected_iff.mp hs).1
  obtain ⟨x₀, hx₀⟩ := (hFibre y₀ hy₀).1
  refine ⟨⟨x₀, hPreMem hy₀ hx₀⟩, ?_⟩
  intro U V hU hV hCover hMeetU hMeetV
  let U' := f '' (f ⁻¹' s ∩ U)
  let V' := f '' (f ⁻¹' s ∩ V)
  have hU' : IsOpen U' := hOpen _ (hPreOpen.inter hU)
  have hV' : IsOpen V' := hOpen _ (hPreOpen.inter hV)
  have hCover' : s ⊆ U' ∪ V' := by
    intro y hy
    obtain ⟨x, hx⟩ := (hFibre y hy).1
    have hxy : f x = y := hx
    have hxs : x ∈ f ⁻¹' s := hPreMem hy hxy
    rcases hCover hxs with hxU | hxV
    · exact Or.inl ⟨x, ⟨hxs, hxU⟩, hxy⟩
    · exact Or.inr ⟨x, ⟨hxs, hxV⟩, hxy⟩
  have hMeetU' : (s ∩ U').Nonempty := by
    obtain ⟨x, hx⟩ := hMeetU
    exact ⟨f x, hx.1, x, hx, rfl⟩
  have hMeetV' : (s ∩ V').Nonempty := by
    obtain ⟨x, hx⟩ := hMeetV
    exact ⟨f x, hx.1, x, hx, rfl⟩
  obtain ⟨y, hy, ⟨x, hx, hxy⟩, ⟨x', hx', hx'y⟩⟩ :=
    hs.isConnected.isPreconnected U' V' hU' hV' hCover' hMeetU' hMeetV'
  have hFibreCover : f ⁻¹' {y} ⊆ U ∪ V := fun _ hz => hCover (hPreMem hy hz)
  obtain ⟨z, hz, hzU, hzV⟩ := (hFibre y hy).2 U V hU hV hFibreCover
    ⟨x, hxy, hx.2⟩ ⟨x', hx'y, hx'.2⟩
  exact ⟨z, hPreMem hy hz, hzU, hzV⟩

variable {B E : Type*} [TopologicalSpace B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Attractive dipole axes in the unit sphere, parametrized by the source
fragment configuration. -/
def negativeDipoleDirectionFamily (s : Set B) (g : B → E) : Set (B × Metric.sphere (0 : E) 1) :=
  {p | p.1 ∈ s ∧ ⟪g p.1, p.2.val⟫_ℝ < 0}

theorem isPathConnected_negativeDipoleDirectionFamily {s : Set B} (hs : IsPathConnected s)
    {g : B → E} (hCont : ContinuousOn g s) (hg : ∀ b ∈ s, g b ≠ 0) :
    IsPathConnected (negativeDipoleDirectionFamily s g) := by
  let A : Set (B × E) := {p | p.1 ∈ s ∧ p.2 ∈ negativeDipoleAxes (g p.1)}
  have hA : IsPathConnected A := isPathConnected_negativeDipoleAxisFamily hs hCont hg
  letI : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA
  let pack : A → B × Metric.sphere (0 : E) 1 :=
    fun p => (p.val.1, ⟨p.val.2, by simpa only [Metric.mem_sphere, dist_zero_right] using p.property.2.1⟩)
  have hPack : Continuous pack := continuous_subtype_val.fst.prodMk
    (continuous_subtype_val.snd.subtype_mk _)
  have hImage : pack '' (univ : Set A) = negativeDipoleDirectionFamily s g := by
    ext p
    constructor
    · rintro ⟨q, _, rfl⟩
      exact ⟨q.property.1, q.property.2.2⟩
    · intro hp
      have hNorm : ‖p.2.val‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using p.2.property
      refine ⟨⟨(p.1, p.2.val), hp.1, hNorm, hp.2⟩, mem_univ _, ?_⟩
      exact Prod.ext rfl (Subtype.ext rfl)
  exact hImage ▸ (isPathConnected_univ : IsPathConnected (univ : Set A)).image hPack

theorem isOpen_negativeDipoleDirectionFamily {s : Set B} (hs : IsOpen s)
    {g : B → E} (hCont : Continuous g) : IsOpen (negativeDipoleDirectionFamily s g) := by
  have hInner : Continuous (fun p : B × Metric.sphere (0 : E) 1 => ⟪g p.1, p.2.val⟫_ℝ) :=
    (hCont.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)
  exact (hs.preimage continuous_fst).inter (isOpen_lt hInner continuous_const)

/-- The attractive dipole region in labelled frames, given the open axis
projection and its connected rotation fibres. -/
theorem isPathConnected_negativeDipoleFrames {X : Type*} [TopologicalSpace X] [LocPathConnectedSpace X]
    {f : X → B × Metric.sphere (0 : E) 1} (hf : Continuous f) (hOpen : IsOpenMap f)
    {s : Set B} (hOpenBase : IsOpen s) (hBase : IsPathConnected s)
    {g : B → E} (hCont : Continuous g) (hg : ∀ b ∈ s, g b ≠ 0)
    (hFibre : ∀ p ∈ negativeDipoleDirectionFamily s g, IsConnected (f ⁻¹' {p})) :
    IsPathConnected (f ⁻¹' negativeDipoleDirectionFamily s g) :=
  isPathConnected_preimage_of_openProjection hf hOpen (isOpen_negativeDipoleDirectionFamily hOpenBase hCont)
    (isPathConnected_negativeDipoleDirectionFamily hBase hCont.continuousOn hg) hFibre

end Isomerization
