import Isomerization.FermionDensity
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

noncomputable section

namespace Isomerization

section ZeroExtension

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}

/-- Extend an L² function on a measured subset by zero. -/
def extendLpTwoByZero (hS : MeasurableSet S) (f : Lp ℂ 2 (μ.restrict S)) : Lp ℂ 2 μ :=
  ((memLp_indicator_iff_restrict hS).mpr (Lp.memLp f)).toLp (S.indicator f)

theorem isometry_extendLpTwoByZero (hS : MeasurableSet S) :
    Isometry (extendLpTwoByZero (μ := μ) hS) := by
  intro f g
  unfold extendLpTwoByZero
  rw [Lp.edist_toLp_toLp, Lp.edist_def, ← S.indicator_sub',
    eLpNorm_indicator_eq_eLpNorm_restrict hS]

private theorem norm_toLp_two_sq {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ :=
    integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  norm_num only [ENNReal.toReal_ofNat, one_div, ENNReal.toReal_ofReal, Real.rpow_nonneg hnonneg]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num [Real.rpow_two]

/-- The squared error of zero extension is the exterior L² mass. -/
theorem dist_sq_toLp_extendLpTwoByZero_restrict (hS : MeasurableSet S) {f : X → ℂ}
    (hf : MemLp f 2 μ) :
    dist (hf.toLp f) (extendLpTwoByZero hS ((hf.restrict S).toLp f)) ^ 2 =
      ∫ x in Sᶜ, ‖f x‖ ^ 2 ∂μ := by
  have hext : extendLpTwoByZero hS ((hf.restrict S).toLp f) =
      (hf.indicator hS).toLp (S.indicator f) :=
    MemLp.toLp_congr _ _ ((ae_eq_restrict_iff_indicator_ae_eq hS).mp (hf.restrict S).coeFn_toLp)
  rw [hext, dist_eq_norm, ← MemLp.toLp_sub, norm_toLp_two_sq]
  have hcompl : f - S.indicator f = Sᶜ.indicator f := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hcompl, ← integral_indicator hS.compl]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ Sᶜ <;> simp [hx]

end ZeroExtension

/-- Local total boundedness and tight L² mass give total boundedness in
the global L² norm. No compactness of the metric balls is needed here. -/
theorem totallyBounded_Lp_two_of_local_and_tight {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (c : X) (f : ℕ → X → ℂ)
    (hf : ∀ j, MemLp (f j) 2 μ)
    (hlocal : ∀ R > (0 : ℝ), TotallyBounded (Set.range
      (fun j => ((hf j).restrict (closedBall c R)).toLp (f j))))
    (htight : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ j in atTop,
      (∫ x in (ball c R)ᶜ, ‖f j x‖ ^ 2 ∂μ) ≤ ε) :
    TotallyBounded (Set.range (fun j => (hf j).toLp (f j))) := by
  let G (j : ℕ) := (hf j).toLp (f j)
  change TotallyBounded (Set.range G)
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨R, hR, htail⟩ := htight ((ε / 2) ^ 2) (sq_pos_of_pos hhalf)
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let S := closedBall c R
  have hS : MeasurableSet S := measurableSet_closedBall
  let localLp (j : ℕ) := ((hf j).restrict S).toLp (f j)
  let Q := extendLpTwoByZero hS ∘ localLp
  have hQ : TotallyBounded (Set.range Q) := by
    rw [Set.range_comp]
    exact (hlocal R hR).image (isometry_extendLpTwoByZero hS).uniformContinuous
  have hclose (j : ℕ) (hj : N ≤ j) : dist (G j) (Q j) ≤ ε / 2 := by
    apply (sq_le_sq₀ dist_nonneg hhalf.le).mp
    change dist ((hf j).toLp (f j))
      (extendLpTwoByZero hS (((hf j).restrict S).toLp (f j))) ^ 2 ≤ (ε / 2) ^ 2
    rw [dist_sq_toLp_extendLpTwoByZero_restrict hS (hf j)]
    have hf2 := (memLp_two_iff_integrable_sq_norm (hf j).aestronglyMeasurable).mp (hf j)
    have hSub : Sᶜ ⊆ (ball c R)ᶜ := compl_subset_compl.mpr ball_subset_closedBall
    exact (setIntegral_mono_set hf2.integrableOn
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun x hx => hSub hx)).trans (hN j hj)
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp hQ (ε / 2) hhalf
  refine ⟨G '' Set.Iio N ∪ T, ((Set.finite_Iio N).image G).union hT, ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases hj : j < N
  · exact Set.mem_iUnion.mpr ⟨G j, Set.mem_iUnion.mpr
      ⟨Or.inl ⟨j, hj, rfl⟩, Metric.mem_ball_self hε⟩⟩
  · have hmem := hcover (Set.mem_range_self j)
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨hzT, hzε⟩ := Set.mem_iUnion.mp hz
    have hd := (dist_triangle (G j) (Q j) z).trans_lt
      (add_lt_add_of_le_of_lt (hclose j (le_of_not_gt hj)) (Metric.mem_ball.mp hzε))
    refine Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨Or.inr hzT, Metric.mem_ball.mpr ?_⟩⟩
    linarith only [hd]

/-- Total boundedness in each spin component gives total boundedness of
the spinor in the finite L² product. -/
theorem totallyBounded_spinorL2_of_local_and_tight {n : ℕ} (ψ : ℕ → Spinor n)
    (hψ : ∀ j s, MemLp (ψ j s) 2 volume)
    (hlocal : ∀ (s : Spins n) R, 0 < (R : ℝ) → TotallyBounded (Set.range
      (fun j => ((hψ j s).restrict (closedBall (0 : Positions n) R)).toLp (ψ j s))))
    (htight : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ j in atTop,
      (∑ s, ∫ x in (ball (0 : Positions n) R)ᶜ, ‖ψ j s x‖ ^ 2) ≤ ε) :
    TotallyBounded (Set.range (fun j => (WithLp.toLp 2 (fun s => (hψ j s).toLp (ψ j s)) :
      FermionAmbientL2 n))) := by
  let f (j : ℕ) (s : Spins n) := (hψ j s).toLp (ψ j s)
  have hspin (s : Spins n) : TotallyBounded (Set.range (fun j => f j s)) := by
    refine totallyBounded_Lp_two_of_local_and_tight volume 0 (fun j => ψ j s)
      (fun j => hψ j s) (hlocal s) (fun ε hε => ?_)
    obtain ⟨R, hR, htail⟩ := htight ε hε
    refine ⟨R, hR, htail.mono fun j hj => ?_⟩
    exact (Finset.single_le_sum (fun t _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_univ s)).trans hj
  let C (s : Spins n) := closure (Set.range (fun j => f j s))
  have hC (s : Spins n) : IsCompact (C s) :=
    (hspin s).closure.isCompact_of_isClosed isClosed_closure
  let K : Set (FermionAmbientL2 n) := (WithLp.toLp 2) '' Set.pi Set.univ C
  have hK : IsCompact K :=
    (isCompact_univ_pi hC).image (PiLp.continuous_toLp 2 (fun _ : Spins n => SpinorL2 n))
  refine hK.totallyBounded.subset ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨f j, fun s _ => subset_closure (Set.mem_range_self j), rfl⟩

/-- The same compactness criterion in the physical fermionic L² space. -/
theorem totallyBounded_fermionCoreToL2_of_local_and_tight {n : ℕ}
    (ψ : ℕ → FermionFormCore n) (hψ : ∀ j s, MemLp ((ψ j).val s) 2 volume)
    (hlocal : ∀ (s : Spins n) R, 0 < (R : ℝ) → TotallyBounded (Set.range
      (fun j => ((hψ j s).restrict (closedBall (0 : Positions n) R)).toLp ((ψ j).val s))))
    (htight : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ j in atTop,
      (∑ s, ∫ x in (ball (0 : Positions n) R)ᶜ, ‖(ψ j).val s x‖ ^ 2) ≤ ε) :
    TotallyBounded (Set.range (fun j => fermionCoreToL2 n (ψ j))) := by
  have hAmbient := totallyBounded_spinorL2_of_local_and_tight (fun j => (ψ j).val) hψ hlocal htight
  have heq (j : ℕ) : (WithLp.toLp 2 (fun s => (hψ j s).toLp ((ψ j).val s)) :
      FermionAmbientL2 n) = (fermionCoreToL2 n (ψ j)).val := by
    apply PiLp.ext
    intro s
    apply Lp.ext
    exact (hψ j s).coeFn_toLp.trans (fermionCoreToL2_coe (ψ j) s).symm
  have hIso : Isometry (fun f : FermionHilbertL2 n => f.val) := isometry_subtype_coe
  apply (totallyBounded_image_iff hIso.isUniformInducing).mp
  rw [← Set.range_comp]
  change TotallyBounded (Set.range (fun j => (fermionCoreToL2 n (ψ j)).val))
  simpa only [heq] using hAmbient

end Isomerization
