import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section
namespace Isomerization

/-- A family of measurable functions with a common finite (L^2) bound. -/
def UniformL2Bound {I X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (f : I → X → E) : Prop :=
  ∃ C : ℝ≥0, ∀ k, AEStronglyMeasurable (f k) μ ∧ eLpNorm (f k) 2 μ ≤ C

namespace UniformL2Bound

variable {I X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  {μ : Measure X} {ν : Measure Y} {f g : I → X → E}

theorem aestronglyMeasurable (h : UniformL2Bound μ f) (k : I) : AEStronglyMeasurable (f k) μ :=
  (h.choose_spec k).1

theorem comp {J : Type*} (h : UniformL2Bound μ f) (r : J → I) :
    UniformL2Bound μ (fun k => f (r k)) :=
  ⟨h.choose, fun k => h.choose_spec (r k)⟩

theorem of_memLp {f₀ : X → E} (hf : MemLp f₀ 2 μ) :
    UniformL2Bound μ (fun _ : I => f₀) :=
  ⟨(eLpNorm f₀ 2 μ).toNNReal, fun _ => ⟨hf.1, (ENNReal.coe_toNNReal hf.2.ne).symm.le⟩⟩

theorem norm (h : UniformL2Bound μ f) : UniformL2Bound μ (fun k x => ‖f k x‖) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun k => ⟨(hC k).1.norm, (eLpNorm_norm _).trans_le (hC k).2⟩⟩

theorem add (hf : UniformL2Bound μ f) (hg : UniformL2Bound μ g) :
    UniformL2Bound μ (fun k x => f k x + g k x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun k => ⟨(hC k).1.add (hD k).1, ?_⟩⟩
  rw [ENNReal.coe_add]
  exact (eLpNorm_add_le (hC k).1 (hD k).1 (by norm_num)).trans (add_le_add (hC k).2 (hD k).2)

theorem mono {g : I → X → F} (hg : UniformL2Bound μ g)
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ ‖g k x‖) : UniformL2Bound μ f :=
  ⟨hg.choose, fun k => ⟨hf k, (eLpNorm_mono_ae (hle k)).trans (hg.choose_spec k).2⟩⟩

theorem mono_real {g : I → X → ℝ} (hg : UniformL2Bound μ g)
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ g k x) : UniformL2Bound μ f :=
  ⟨hg.choose, fun k => ⟨hf k, (eLpNorm_mono_ae_real (hle k)).trans (hg.choose_spec k).2⟩⟩

theorem mono_mul {g : I → X → F} (hg : UniformL2Bound μ g) (C : ℝ)
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ C * ‖g k x‖) : UniformL2Bound μ f := by
  obtain ⟨D, hD⟩ := hg
  use C.toNNReal * D
  intro k
  refine ⟨hf k, ?_⟩
  rw [ENNReal.coe_mul]
  change _ ≤ ENNReal.ofReal C * (D : ℝ≥0∞)
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hle k) _).trans (mul_le_mul_left' (hD k).2 _)

theorem const_mul {f : I → X → ℝ} (hf : UniformL2Bound μ f) (c : ℝ) :
    UniformL2Bound μ (fun k x => c * f k x) := by
  refine hf.mono_mul |c| (fun k => (hf.aestronglyMeasurable k).const_mul c) fun k =>
    Eventually.of_forall fun x => ?_
  rw [norm_mul, Real.norm_eq_abs c]

theorem sum {J : Type*} (S : Finset J) {f : J → I → X → E}
    (h : ∀ j ∈ S, UniformL2Bound μ (f j)) :
    UniformL2Bound μ (fun k x => ∑ j ∈ S, f j k x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (of_memLp (I := I) (f₀ := fun _ : X => (0 : E)) MemLp.zero')
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp_measurePreserving {f : I → Y → E} (h : UniformL2Bound ν f) {r : X → Y}
    (hr : MeasurePreserving r μ ν) : UniformL2Bound μ (fun k x => f k (r x)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun k => ⟨(hC k).1.comp_quasiMeasurePreserving hr.quasiMeasurePreserving,
    (eLpNorm_comp_measurePreserving (hC k).1 hr).trans_le (hC k).2⟩⟩

theorem of_lp {f : I → X → E} (u : I → Lp E 2 μ) {B : ℝ} (hB : ∀ k, ‖u k‖ ≤ B)
    (hf : ∀ k, (u k : X → E) =ᵐ[μ] f k) : UniformL2Bound μ f := by
  refine ⟨B.toNNReal, fun k => ⟨(Lp.aestronglyMeasurable (u k)).congr (hf k), ?_⟩⟩
  rw [← eLpNorm_congr_ae (hf k)]
  have hNorm : ‖u k‖ = (eLpNorm (u k : X → E) 2 μ).toReal := rfl
  calc
    _ = ((eLpNorm (u k : X → E) 2 μ).toNNReal : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal (Lp.memLp (u k)).2.ne).symm
    _ ≤ _ := by
      apply ENNReal.coe_le_coe.2
      simpa only [hNorm, ENNReal.toNNReal_toReal_eq] using Real.toNNReal_mono (hB k)

theorem lp_bound {f : I → X → E} (h : UniformL2Bound μ f) (u : I → Lp E 2 μ)
    (hu : ∀ k, (u k : X → E) =ᵐ[μ] f k) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖u k‖ ≤ B := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, C.coe_nonneg, fun k => ?_⟩
  have hle : eLpNorm (u k : X → E) 2 μ ≤ C := (eLpNorm_congr_ae (hu k)).trans_le (hC k).2
  exact (ENNReal.toReal_le_toReal (Lp.memLp (u k)).2.ne ENNReal.coe_ne_top).2 hle

end UniformL2Bound
end Isomerization
