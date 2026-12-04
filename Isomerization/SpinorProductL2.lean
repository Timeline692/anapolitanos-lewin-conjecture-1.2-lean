import Isomerization.FermionDensity
import Isomerization.ClusterSpinSlice
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

noncomputable section

namespace Isomerization

section FiniteIndex

variable {ι X : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace X] {μ : Measure X} [SFinite μ]

omit [SFinite μ] in
private theorem scalarL2_norm_sq_eq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (.of_forall fun x => inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

omit [SFinite μ] in
private theorem scalarL2_integrable_sq (f : Lp ℂ 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

private theorem integrable_finiteL2_assemble_sq (u : PiLp 2 (fun _ : ι => Lp ℂ 2 μ)) :
    Integrable (fun p : ι × X => ‖u p.1 p.2‖ ^ 2) (Measure.count.prod μ) := by
  have hmeas : Measurable (fun p : ι × X => u p.1 p.2) :=
    measurable_from_prod_countable_right fun s => (Lp.stronglyMeasurable (u s)).measurable
  exact (integrable_prod_iff (hmeas.norm.pow_const 2).aestronglyMeasurable).mpr
    ⟨.of_forall fun s => scalarL2_integrable_sq (u s), Integrable.of_finite⟩

private theorem memLp_finiteL2_assemble (u : PiLp 2 (fun _ : ι => Lp ℂ 2 μ)) :
    MemLp (fun p : ι × X => u p.1 p.2) 2 (Measure.count.prod μ) := by
  have hmeas : Measurable (fun p : ι × X => u p.1 p.2) :=
    measurable_from_prod_countable_right fun s => (Lp.stronglyMeasurable (u s)).measurable
  exact (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr (integrable_finiteL2_assemble_sq u)

private def finiteL2Assemble (u : PiLp 2 (fun _ : ι => Lp ℂ 2 μ)) :
    Lp ℂ 2 ((Measure.count : Measure ι).prod μ) :=
  (memLp_finiteL2_assemble u).toLp (fun p => u p.1 p.2)

private theorem finiteL2Assemble_ae (u : PiLp 2 (fun _ : ι => Lp ℂ 2 μ)) :
    (finiteL2Assemble u : ι × X → ℂ) =ᵐ[(Measure.count : Measure ι).prod μ] fun p => u p.1 p.2 :=
  (memLp_finiteL2_assemble u).coeFn_toLp

/-- Finite Hilbert products of scalar L² spaces as one scalar L² space on
the product of counting measure with the given measure. -/
def finiteL2ToScalarL2 : PiLp 2 (fun _ : ι => Lp ℂ 2 μ) →ₗᵢ[ℂ] Lp ℂ 2 ((Measure.count : Measure ι).prod μ) where
  toFun := finiteL2Assemble
  map_add' u v := by
    apply Lp.ext
    have h : ∀ᵐ x ∂μ, ∀ i : ι, (u + v) i x = u i x + v i x :=
      ae_all_iff.mpr fun i => Lp.coeFn_add (u i) (v i)
    have hP := (Measure.quasiMeasurePreserving_snd (μ := (Measure.count : Measure ι)) (ν := μ)).ae h
    filter_upwards [finiteL2Assemble_ae (u + v), finiteL2Assemble_ae u, finiteL2Assemble_ae v,
      Lp.coeFn_add (finiteL2Assemble u) (finiteL2Assemble v), hP] with p h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄]
    exact (h₅ p.1).trans (congrArg₂ (· + ·) h₂.symm h₃.symm)
  map_smul' c u := by
    apply Lp.ext
    have h : ∀ᵐ x ∂μ, ∀ i : ι, (c • u) i x = c • u i x :=
      ae_all_iff.mpr fun i => Lp.coeFn_smul c (u i)
    have hP := (Measure.quasiMeasurePreserving_snd (μ := (Measure.count : Measure ι)) (ν := μ)).ae h
    filter_upwards [finiteL2Assemble_ae (c • u), finiteL2Assemble_ae u,
      Lp.coeFn_smul c (finiteL2Assemble u), hP] with p h₁ h₂ h₃ h₄
    change finiteL2Assemble (c • u) p = (c • finiteL2Assemble u) p
    rw [h₁, h₃]
    exact (h₄ p.1).trans (congrArg (c • ·) h₂.symm)
  norm_map' u := by
    change ‖finiteL2Assemble u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖finiteL2Assemble u‖ ^ 2 = ∫ p : ι × X, ‖finiteL2Assemble u p‖ ^ 2 ∂(Measure.count.prod μ) :=
        scalarL2_norm_sq_eq_integral (finiteL2Assemble u)
      _ = ∫ p : ι × X, ‖u p.1 p.2‖ ^ 2 ∂(Measure.count.prod μ) := by
        apply integral_congr_ae
        filter_upwards [finiteL2Assemble_ae u] with p hp
        rw [hp]
      _ = ∫ i, ∫ x, ‖u i x‖ ^ 2 ∂μ ∂(Measure.count : Measure ι) :=
        integral_prod _ (integrable_finiteL2_assemble_sq u)
      _ = ∑ i, ∫ x, ‖u i x‖ ^ 2 ∂μ := integral_count _
      _ = ‖u‖ ^ 2 := by simp only [PiLp.norm_sq_eq_of_L2, scalarL2_norm_sq_eq_integral]

theorem finiteL2ToScalarL2_ae (u : PiLp 2 (fun _ : ι => Lp ℂ 2 μ)) :
    (finiteL2ToScalarL2 u : ι × X → ℂ) =ᵐ[(Measure.count : Measure ι).prod μ] fun p => u p.1 p.2 :=
  finiteL2Assemble_ae u

end FiniteIndex

/-- Joint counting and Lebesgue measure for a finite spinor. -/
def spinPositionMeasure (n : ℕ) : Measure (Spins n × Positions n) :=
  (Measure.count : Measure (Spins n)).prod volume

instance spinPositionMeasure_sigmaFinite (n : ℕ) : SigmaFinite (spinPositionMeasure n) := by
  unfold spinPositionMeasure
  infer_instance

abbrev SpinPositionL2 (n : ℕ) := Lp ℂ 2 (spinPositionMeasure n)

/-- Realize the finite spin sum as a joint scalar L² space. -/
def spinorAmbientL2ToL2 (n : ℕ) : FermionAmbientL2 n →ₗᵢ[ℂ] SpinPositionL2 n :=
  finiteL2ToScalarL2

theorem spinorAmbientL2ToL2_ae {n : ℕ} (u : FermionAmbientL2 n) :
    (spinorAmbientL2ToL2 n u : Spins n × Positions n → ℂ) =ᵐ[spinPositionMeasure n] fun p => u p.1 p.2 :=
  finiteL2ToScalarL2_ae u

private theorem spinPosition_ae_of_spinwise_ae {n : ℕ} (u : FermionAmbientL2 n) (ψ : Spinor n)
    (hu : ∀ s, (u s : Positions n → ℂ) =ᵐ[volume] ψ s) :
    (fun p : Spins n × Positions n => u p.1 p.2) =ᵐ[spinPositionMeasure n] fun p => ψ p.1 p.2 := by
  have h : ∀ᵐ x : Positions n ∂volume, ∀ s : Spins n, u s x = ψ s x := ae_all_iff.mpr hu
  have h' := (Measure.quasiMeasurePreserving_snd (μ := (Measure.count : Measure (Spins n)))
    (ν := (volume : Measure (Positions n)))).ae h
  exact h'.mono fun p hp => hp p.1

theorem spinorAmbientL2ToL2_of_ae {n : ℕ} (u : FermionAmbientL2 n) (ψ : Spinor n)
    (hu : ∀ s, (u s : Positions n → ℂ) =ᵐ[volume] ψ s) :
    (spinorAmbientL2ToL2 n u : Spins n × Positions n → ℂ) =ᵐ[spinPositionMeasure n] fun p => ψ p.1 p.2 :=
  (spinorAmbientL2ToL2_ae u).trans (spinPosition_ae_of_spinwise_ae u ψ hu)

theorem spinorAmbientL2ToL2_inner {n : ℕ} (u v : FermionAmbientL2 n) :
    ⟪spinorAmbientL2ToL2 n u, spinorAmbientL2ToL2 n v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (spinorAmbientL2ToL2 n).inner_map_map u v

private theorem count_prod_count {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    (Measure.count : Measure A).prod (Measure.count : Measure B) = Measure.count := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp

private theorem measurePreserving_count_equiv {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (e : A ≃ B) : MeasurePreserving e (Measure.count : Measure A) (Measure.count : Measure B) := by
  have he : Measurable e := measurable_of_finite _
  refine ⟨he, Measure.ext_of_singleton fun b => ?_⟩
  have hpre : e ⁻¹' {b} = {e.symm b} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact e.injective (h.trans (e.apply_symm_apply b).symm)
    · rintro rfl
      exact e.apply_symm_apply b
  rw [Measure.map_apply he (measurableSet_singleton b), hpre, Measure.count_singleton, Measure.count_singleton]

private theorem measurePreserving_regroup_product {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h₁ := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h₂ := (MeasurePreserving.id μA).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μB μC μD))
  have h₃ := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have h₄ := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μA μC (μB.prod μD))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- Combine the joint spin and position coordinates of both fragments. -/
def clusterSpinPositionMerge {n : ℕ} (S : Finset (Fin n))
    (p : (Spins S.card × Positions S.card) × (Spins (n - S.card) × Positions (n - S.card))) :
    Spins n × Positions n :=
  ((electronicClusterSpinSplit S).symm (p.1.1, p.2.1),
    (electronicClusterFinSplit S).symm (p.1.2, p.2.2))

theorem measurePreserving_clusterSpinPositionMerge {n : ℕ} (S : Finset (Fin n)) :
    MeasurePreserving (clusterSpinPositionMerge S)
      ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))) (spinPositionMeasure n) := by
  have hs : MeasurePreserving (electronicClusterSpinSplit S).symm
      ((Measure.count : Measure (Spins S.card)).prod (Measure.count : Measure (Spins (n - S.card))))
      (Measure.count : Measure (Spins n)) := by
    rw [count_prod_count]
    exact measurePreserving_count_equiv (electronicClusterSpinSplit S).symm
  have hx : MeasurePreserving (electronicClusterFinSplit S).symm
      ((volume : Measure (Positions S.card)).prod (volume : Measure (Positions (n - S.card))))
      (volume : Measure (Positions n)) :=
    MeasurePreserving.symm (electronicClusterFinSplit S) (measurePreserving_electronicClusterFinSplit S)
  have hRegroup := measurePreserving_regroup_product
    (Measure.count : Measure (Spins S.card)) (volume : Measure (Positions S.card))
    (Measure.count : Measure (Spins (n - S.card))) (volume : Measure (Positions (n - S.card)))
  letI : SigmaFinite ((volume : Measure (Positions S.card)).prod (volume : Measure (Positions (n - S.card)))) :=
    Measure.prod.instSigmaFinite
  exact (hs.prod (μc := (volume : Measure (Positions S.card)).prod (volume : Measure (Positions (n - S.card)))) hx).comp
    hRegroup

/-- A spinor in scalar L² on the two joint fragment spaces. -/
def spinorL2ClusterSplit {n : ℕ} (S : Finset (Fin n)) : FermionAmbientL2 n →ₗᵢ[ℂ]
    Lp ℂ 2 ((spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))) :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_clusterSpinPositionMerge S)).comp (spinorAmbientL2ToL2 n)

theorem spinorL2ClusterSplit_ae {n : ℕ} (S : Finset (Fin n)) (u : FermionAmbientL2 n) :
    (spinorL2ClusterSplit S u : (Spins S.card × Positions S.card) ×
      (Spins (n - S.card) × Positions (n - S.card)) → ℂ) =ᵐ[
        (spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))]
      fun p => u ((electronicClusterSpinSplit S).symm (p.1.1, p.2.1))
        ((electronicClusterFinSplit S).symm (p.1.2, p.2.2)) := by
  exact (Lp.coeFn_compMeasurePreserving (spinorAmbientL2ToL2 n u) (measurePreserving_clusterSpinPositionMerge S)).trans
    ((measurePreserving_clusterSpinPositionMerge S).quasiMeasurePreserving.ae (spinorAmbientL2ToL2_ae u))

/-- An arbitrary raw representative becomes the corresponding family of
frozen slices after the physical coordinate split. -/
theorem spinorL2ClusterSplit_of_ae {n : ℕ} (S : Finset (Fin n)) (u : FermionAmbientL2 n) (ψ : Spinor n)
    (hu : ∀ s, (u s : Positions n → ℂ) =ᵐ[volume] ψ s) :
    (spinorL2ClusterSplit S u : (Spins S.card × Positions S.card) ×
      (Spins (n - S.card) × Positions (n - S.card)) → ℂ) =ᵐ[
        (spinPositionMeasure S.card).prod (spinPositionMeasure (n - S.card))]
      fun p => sliceClusterSpinor S ψ p.2.1 p.2.2 p.1.1 p.1.2 :=
  (Lp.coeFn_compMeasurePreserving (spinorAmbientL2ToL2 n u) (measurePreserving_clusterSpinPositionMerge S)).trans
    ((measurePreserving_clusterSpinPositionMerge S).quasiMeasurePreserving.ae (spinorAmbientL2ToL2_of_ae u ψ hu))

theorem spinorL2ClusterSplit_inner {n : ℕ} (S : Finset (Fin n)) (u v : FermionAmbientL2 n) :
    ⟪spinorL2ClusterSplit S u, spinorL2ClusterSplit S v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (spinorL2ClusterSplit S).inner_map_map u v

end Isomerization
