import Isomerization.Coulomb
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The coincidence sets ignored by the Coulomb quadratic form are null for
the actual product Lebesgue measure on the electron coordinates. -/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace Isomerization

theorem volume_electron_nucleus_collision {n : ℕ} (i : Fin n) (y : Spatial) :
    volume {x : Positions n | x i = y} = 0 := by
  rw [volume_pi]
  exact Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure Spatial)) i y

theorem volume_electron_electron_collision {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {x : Positions n | x i = x j} = 0 := by
  let L : Positions n →ₗ[ℝ] Spatial :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Spatial) i - LinearMap.proj j
  let e : Spatial := EuclideanSpace.single (0 : Fin 3) 1
  have he : e ≠ 0 := by simp [e]
  have hproper : LinearMap.ker L ≠ ⊤ := by
    intro h
    have ht : Pi.single i e ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    have hz : L (Pi.single i e) = 0 := LinearMap.mem_ker.mp ht
    apply he
    simpa [L, LinearMap.sub_apply, LinearMap.proj_apply, hij.symm] using hz
  have hset : {x : Positions n | x i = x j} = ↑(LinearMap.ker L) := by
    ext x
    simp [L, LinearMap.sub_apply, LinearMap.proj_apply, sub_eq_zero]
  rw [hset]
  exact Measure.addHaar_submodule (volume : Measure (Positions n)) (LinearMap.ker L) hproper

/-- All electron coordinates are distinct and avoid every nucleus almost everywhere. -/
theorem ae_collisionFree_electrons {n k : ℕ} (Y : Positions k) :
    ∀ᵐ x : Positions n, Function.Injective x ∧ ∀ i a, x i ≠ Y a := by
  have hp : ∀ i j : Fin n, ∀ᵐ x : Positions n, x i = x j → i = j := by
    intro i j
    by_cases h : i = j
    · exact Filter.Eventually.of_forall (fun _ _ => h)
    · have hnull : ∀ᵐ x : Positions n, x i ≠ x j := by
        simpa only [ae_iff, not_not] using volume_electron_electron_collision h
      exact hnull.mono (fun _ hne heq => (hne heq).elim)
  have hn : ∀ i : Fin n, ∀ a : Fin k, ∀ᵐ x : Positions n, x i ≠ Y a := by
    intro i a
    simpa only [ae_iff, not_not] using volume_electron_nucleus_collision i (Y a)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hp i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hn i))] with x hx hy
  exact ⟨fun _ _ => hx _ _, hy⟩

theorem energyForm_eq_of_agrees_off_electron_collisions (m : Molecule)
    (Y : Configuration m) (ψ : Spinor m.electrons) (V : Positions m.electrons → ℝ)
    (hV : ∀ x, Function.Injective x → (∀ i a, x i ≠ Y.val a) → V x = potential m Y x) :
    energyForm m Y ψ =
      ∑ s, ∫ x, (∑ i, ∑ k, ‖fderiv ℝ (ψ s) x (coordinateDirection i k)‖ ^ 2) +
        V x * ‖ψ s x‖ ^ 2 := by
  refine Finset.sum_congr rfl (fun s _ => integral_congr_ae ?_)
  filter_upwards [ae_collisionFree_electrons (n := m.electrons) Y.val] with x hx
  rw [hV x hx.1 hx.2]

private theorem measurable_invDistance {α : Type*} [MeasurableSpace α]
    {f g : α → Spatial} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => invDistance (f p) (g p)) :=
  (hf.dist hg).inv

private theorem measurable_repulsionSum {α : Type*} [MeasurableSpace α]
    {n : ℕ} (q : Fin n → ℝ) {f : α → Positions n} (h : Measurable f) :
    Measurable (fun p => repulsionSum q (f p)) := by
  unfold repulsionSum
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun j _ => ?_))
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact measurable_const.mul (measurable_invDistance
      ((measurable_pi_apply i).comp h) ((measurable_pi_apply j).comp h))
  · simp only [if_neg hij]
    exact measurable_const

theorem measurable_potential (m : Molecule) :
    Measurable (fun p : Configuration m × Positions m.electrons => potential m p.1 p.2) := by
  have hY : Measurable (fun p : Configuration m × Positions m.electrons => p.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  unfold potential
  refine ((measurable_repulsionSum _ hY).add (measurable_repulsionSum _ measurable_snd)).sub ?_
  refine Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun a _ => ?_))
  exact measurable_const.mul (measurable_invDistance
    ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply a).comp hY))

private theorem continuousAt_invDistance {α : Type*} [TopologicalSpace α]
    {f g : α → Spatial} {p : α} (hf : ContinuousAt f p) (hg : ContinuousAt g p)
    (h : f p ≠ g p) : ContinuousAt (fun z => invDistance (f z) (g z)) p :=
  (hf.dist hg).inv₀ (dist_ne_zero.mpr h)

private theorem continuousAt_repulsionSum {α : Type*} [TopologicalSpace α]
    {n : ℕ} (q : Fin n → ℝ) {f : α → Positions n} {p : α} (hf : ContinuousAt f p)
    (h : Function.Injective (f p)) : ContinuousAt (fun z => repulsionSum q (f z)) p := by
  unfold repulsionSum
  refine tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ => ?_))
  by_cases hij : i < j
  · simp only [if_pos hij]
    exact ContinuousAt.mul continuousAt_const
      (continuousAt_invDistance ((continuous_apply i).continuousAt.comp hf)
        ((continuous_apply j).continuousAt.comp hf) (h.ne hij.ne))
  · simp only [if_neg hij]
    exact continuousAt_const

/-- Joint continuity in the nuclear and electronic coordinates away from every
electron--electron and electron--nucleus coincidence. -/
theorem continuousAt_potential_off_electron_collisions (m : Molecule)
    (Y : Configuration m) (x : Positions m.electrons)
    (hee : Function.Injective x) (hen : ∀ i a, x i ≠ Y.val a) :
    ContinuousAt (fun p : Configuration m × Positions m.electrons => potential m p.1 p.2)
      (Y, x) := by
  have hY : ContinuousAt (fun p : Configuration m × Positions m.electrons => p.1.val) (Y, x) :=
    continuous_subtype_val.continuousAt.comp continuousAt_fst
  unfold potential
  refine ((continuousAt_repulsionSum _ hY Y.property).add
    (continuousAt_repulsionSum _ continuousAt_snd hee)).sub ?_
  refine tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun a _ => ?_))
  exact continuousAt_const.mul (continuousAt_invDistance
    ((continuous_apply i).continuousAt.comp continuousAt_snd)
    ((continuous_apply a).continuousAt.comp hY) (hen i a))

end Isomerization
