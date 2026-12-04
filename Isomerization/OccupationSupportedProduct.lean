import Isomerization.OccupationRepresentativeL2
import Isomerization.SpinorProductTensor

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The joint spin-position representation of a closed fermionic form state. -/
def fermionFormJointL2 (n : ℕ) : sobolevGraphClosure n →L[ℂ] Lp ℂ 2 (spinPositionMeasure n) :=
  (spinorAmbientL2ToL2 n).toContinuousLinearMap.comp
    ((fermionL2Submodule n).subtypeL.comp (formEmbedding n))

theorem fermionFormJointL2_core (ψ : FermionFormCore n) :
    fermionFormJointL2 n (formCoreToClosure n ψ) =
      spinorAmbientL2ToL2 n (fermionCoreToL2 n ψ).val := by
  unfold fermionFormJointL2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, formEmbedding_core]
  rfl

theorem smoothSpinorAmbientL2_eq_of_clusterProduct (S : Finset (Fin n))
    (ψ : FermionFormCore S.card) (φ : FermionFormCore (n - S.card))
    {v : Spinor n} (hv : ∀ s, ContDiff ℝ ∞ (v s) ∧ HasCompactSupport (v s))
    (h : v = clusterProduct S ψ.val φ.val) :
    smoothSpinorAmbientL2 v hv =
      spinorAmbientProduct S (fermionCoreToL2 S.card ψ).val (fermionCoreToL2 (n - S.card) φ).val := by
  subst v
  apply PiLp.ext
  intro s
  apply Lp.ext
  let a := (fermionCoreToL2 S.card ψ).val
  let b := (fermionCoreToL2 (n - S.card) φ).val
  let sp := electronicClusterSpinSplit S s
  let F := electronicClusterFinSplit S
  have hF := (measurePreserving_electronicClusterFinSplit S).quasiMeasurePreserving
  have ha := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Positions S.card)))
    (ν := (volume : Measure (Positions (n - S.card))))).comp hF
  have hb := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Positions S.card)))
    (ν := (volume : Measure (Positions (n - S.card))))).comp hF
  filter_upwards [smoothSpinorAmbientL2_ae _ hv s, spinorAmbientProduct_ae S a b s,
    ha.ae (fermionCoreToL2_coe ψ sp.1), hb.ae (fermionCoreToL2_coe φ sp.2)] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂]
  change ψ.val sp.1 (F x).1 * φ.val sp.2 (F x).2 = a sp.1 (F x).1 * b sp.2 (F x).2
  rw [show a sp.1 (F x).1 = _ from h₃, show b sp.2 (F x).2 = _ from h₄]
  rfl

/-- The normalized representative is injective on the closed occupation domain. -/
theorem occupationRepresentativeProductMap_injOn {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) (S : Finset (Fin n)) :
    Set.InjOn (occupationRepresentativeProductMap R c q σ S)
      (closedDirichletFormDomain (clusterOccupationSector R c q)) := by
  intro u hu v hv heq
  have hsub := (closedDirichletFormDomain (clusterOccupationSector R c q)).sub_mem hu hv
  have hmass := occupationRepresentativeProductMap_norm_sq hR hsep q σ hσ S hsub
  rw [map_sub, heq, sub_self, norm_zero, zero_pow (by decide), closedMass_eq_norm_sq_formEmbedding] at hmass
  have hzero : formEmbedding n (u - v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hmass.symm)
  exact sub_eq_zero.mp (formEmbedding_injective n (hzero.trans (map_zero _).symm))

set_option maxHeartbeats 1400000 in
/-- A supported smooth fragment product has a global antisymmetric lift with
the exact physical representative and the product graph-norm bound. -/
theorem exists_supportedOccupationProduct_core_witness {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (ψ : FermionFormCore S.card) (φ : FermionFormCore (n - S.card))
    (hψ : ∀ s x, ψ.val s x ≠ 0 → ∀ i, x i ∈ ball (c false) R)
    (hφ : ∀ s x, φ.val s x ≠ 0 → ∀ i, x i ∈ ball (c true) R) :
    ∃ z : FermionFormCore n, (∀ s x, z.val s x ≠ 0 → x ∈ clusterOccupationSector R c q) ∧
      occupationAssignmentComponent R c σ z.val = clusterProduct S ψ.val φ.val ∧
      let u := (↑(Real.sqrt (occupationAssignmentCellCount q : ℝ)) : ℂ)⁻¹ • formCoreToClosure n z
      occupationRepresentativeProductMap R c q σ S u =
        l2ProductTensor (fermionFormJointL2 S.card (formCoreToClosure S.card ψ))
          (fermionFormJointL2 (n - S.card) (formCoreToClosure (n - S.card) φ)) ∧
      ‖u‖ ≤ ‖formCoreToClosure S.card ψ‖ * ‖formCoreToClosure (n - S.card) φ‖ := by
  have hσS (i : Fin n) : i ∈ S ↔ σ i = false := by simp [hS]
  let v := clusterProduct S ψ.val φ.val
  have hv := clusterProduct_smooth_compact S ψ.property.2 φ.property.2
  have hSupp (s : Spins n) (x : Positions n) (hx : v s x ≠ 0) : x ∈ clusterAssignmentCell R c σ := by
    intro i
    have hc := clusterProduct_mem_region hψ hφ hx
    by_cases hi : i ∈ S
    · simpa only [(hσS i).mp hi] using mem_ball.mp (hc.1 i hi)
    · have he : σ i = true := by cases h : σ i <;> simp_all
      simpa only [he] using mem_ball.mp (hc.2 i hi)
  have hanti (p : Equiv.Perm (Fin n)) (hp : σ ∘ p = σ) (s : Spins n) (x : Positions n) :
      v (s ∘ p) (x ∘ p) = ((p.sign : ℤ) : ℂ) * v s x := by
    apply clusterProduct_perm S ψ.property.1 φ.property.1 p
    intro i
    have h : σ (p i) = σ i := congrFun hp i
    simp only [hσS, h]
  obtain ⟨w, hw, hwv⟩ := exists_occupationAssignmentComponent_eq hR hsep q σ hσ v hv hSupp hanti
  let j := formCoreToClosure n w
  let N : ℝ := occupationAssignmentCellCount q
  have hN : 0 < N := Nat.cast_pos.mpr (occupationAssignmentCellCount_pos q σ hσ)
  let r := Real.sqrt N
  have hr : 0 < r := Real.sqrt_pos.mpr hN
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let b : ℂ := (r : ℂ)⁻¹
  let u := b • j
  refine ⟨w, hw, hwv, ?_, ?_⟩
  · have hjRep := occupationRepresentativeProductMap_core hR hsep q w hw σ S
    have hraw := smoothSpinorAmbientL2_eq_of_clusterProduct S ψ φ
      (occupationAssignmentComponent_smooth_compact R c σ w) hwv
    rw [smoothSpinorProductL2, hraw, spinorL2ClusterSplit_product] at hjRep
    change occupationRepresentativeProductMap R c q σ S j = (r : ℂ) • _ at hjRep
    change occupationRepresentativeProductMap R c q σ S u = _
    rw [show u = b • j from rfl, map_smul, hjRep, smul_smul]
    dsimp only [b]
    rw [inv_mul_cancel₀ hrc, one_smul, fermionFormJointL2_core, fermionFormJointL2_core]
  · have hjNorm : ‖j‖ ^ 2 = N * (mass ψ.val * mass φ.val +
        (kineticEnergy ψ.val * mass φ.val + mass ψ.val * kineticEnergy φ.val)) := by
      change ‖formCoreGraph n w‖ ^ 2 = _
      rw [formCoreGraph_norm_sq, occupationAssignmentComponent_mass_eq hR hsep q w hw σ hσ,
        occupationAssignmentComponent_kinetic_eq hR hsep q w hw σ hσ, hwv]
      change N * mass (clusterProduct S ψ.val φ.val) + N * kineticEnergy (clusterProduct S ψ.val φ.val) = _
      rw [mass_clusterProduct, kineticEnergy_clusterProduct S ψ.val φ.val
        (fun s => (ψ.property.2 s).1.differentiable (by simp))
        (fun s => (φ.property.2 s).1.differentiable (by simp))]
      simp only [mul_add]
    have hb : ‖b‖ ^ 2 = N⁻¹ := by
      dsimp only [b, r]
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hN.le]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    change ‖b • j‖ ^ 2 ≤ (‖formCoreGraph S.card ψ‖ * ‖formCoreGraph (n - S.card) φ‖) ^ 2
    rw [norm_smul, mul_pow, hb, hjNorm, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul,
      mul_pow, formCoreGraph_norm_sq, formCoreGraph_norm_sq]
    nlinarith only [mul_nonneg (kineticEnergy_nonneg ψ.val) (kineticEnergy_nonneg φ.val)]

theorem exists_supportedOccupationProduct_core {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (ψ : FermionFormCore S.card) (φ : FermionFormCore (n - S.card))
    (hψ : ∀ s x, ψ.val s x ≠ 0 → ∀ i, x i ∈ ball (c false) R)
    (hφ : ∀ s x, φ.val s x ≠ 0 → ∀ i, x i ∈ ball (c true) R) :
    ∃ u ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
      occupationRepresentativeProductMap R c q σ S u =
        l2ProductTensor (fermionFormJointL2 S.card (formCoreToClosure S.card ψ))
          (fermionFormJointL2 (n - S.card) (formCoreToClosure (n - S.card) φ)) ∧
      ‖u‖ ≤ ‖formCoreToClosure S.card ψ‖ * ‖formCoreToClosure (n - S.card) φ‖ := by
  obtain ⟨z, hz, _, hrep, hnorm⟩ :=
    exists_supportedOccupationProduct_core_witness hR hsep q σ hσ S hS ψ φ hψ hφ
  have hz' : formCoreToClosure n z ∈ closedDirichletFormDomain (clusterOccupationSector R c q) :=
    Submodule.le_topologicalClosure _ ⟨z, hz, rfl⟩
  exact ⟨_, (closedDirichletFormDomain _).smul_mem _ hz', hrep, hnorm⟩

private theorem exists_supported_core_sequence {k : ℕ} (A : Set (Positions k))
    (u : sobolevGraphClosure k) (hu : u ∈ closedDirichletFormDomain A) :
    ∃ ψ : ℕ → FermionFormCore k, (∀ j, ψ j ∈ fermionCoreSupportedIn A) ∧
      Tendsto (fun j => formCoreToClosure k (ψ j)) atTop (𝓝 u) := by
  have hmem : u ∈ closure (formCoreToClosure k '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ A}) := by
    rw [← closedDirichletFormDomain_carrier]
    exact hu
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose ψ hψ heq using hv
  exact ⟨ψ, hψ, by simpa only [heq] using hlim⟩

section ProductLimit

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

private theorem l2ProductTensor_sub_split (a a' : Lp ℂ 2 μ) (b b' : Lp ℂ 2 ν) :
    l2ProductTensor a b - l2ProductTensor a' b' =
      l2ProductTensor (a - a') b + l2ProductTensor a' (b - b') := by
  have h₁ := map_sub (l2ProductTensorRight b) a a'
  have h₂ := map_sub (l2ProductTensorLeft a') b b'
  simp only [l2ProductTensorRight_apply] at h₁
  simp only [l2ProductTensorLeft_apply] at h₂
  rw [h₁, h₂]
  abel

theorem l2ProductTensor_tendsto {a : ℕ → Lp ℂ 2 μ} {b : ℕ → Lp ℂ 2 ν}
    {a₀ : Lp ℂ 2 μ} {b₀ : Lp ℂ 2 ν}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    Tendsto (fun j => l2ProductTensor (a j) (b j)) atTop (𝓝 (l2ProductTensor a₀ b₀)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hA := (ha.sub (tendsto_const_nhds (x := a₀))).norm.mul hb.norm
  have hB := (tendsto_const_nhds (x := ‖a₀‖)).mul (hb.sub (tendsto_const_nhds (x := b₀))).norm
  have hlim : Tendsto (fun j => ‖a j - a₀‖ * ‖b j‖ + ‖a₀‖ * ‖b j - b₀‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using hA.add hB
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
  rw [l2ProductTensor_sub_split]
  exact (norm_add_le _ _).trans_eq (by rw [norm_l2ProductTensor, norm_l2ProductTensor])

end ProductLimit

set_option maxHeartbeats 2400000 in
/-- Every product of two closed fragment states supported inside the balls
has a global antisymmetric lift in the associated closed occupation sector. -/
theorem exists_supportedOccupationProduct {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) (S : Finset (Fin n))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (v : sobolevGraphClosure S.card) (w : sobolevGraphClosure (n - S.card))
    (hv : v ∈ closedDirichletFormDomain (ball (fun _ : Fin S.card => c false) R))
    (hw : w ∈ closedDirichletFormDomain (ball (fun _ : Fin (n - S.card) => c true) R)) :
    ∃ u ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
      occupationRepresentativeProductMap R c q σ S u =
        l2ProductTensor (fermionFormJointL2 S.card v) (fermionFormJointL2 (n - S.card) w) ∧
      ‖u‖ ≤ ‖v‖ * ‖w‖ := by
  let A := ball (fun _ : Fin S.card => c false) R
  let B := ball (fun _ : Fin (n - S.card) => c true) R
  let D := closedDirichletFormDomain (clusterOccupationSector R c q)
  let J := occupationRepresentativeProductMap R c q σ S
  let L := fermionFormJointL2 S.card
  let M := fermionFormJointL2 (n - S.card)
  have hLeft {ψ : FermionFormCore S.card} (hψ : ψ ∈ fermionCoreSupportedIn A) :
      ∀ s x, ψ.val s x ≠ 0 → ∀ i, x i ∈ ball (c false) R :=
    fun s x hx => (dist_pi_lt_iff hR).mp (hψ s x hx)
  have hRight {φ : FermionFormCore (n - S.card)} (hφ : φ ∈ fermionCoreSupportedIn B) :
      ∀ s x, φ.val s x ≠ 0 → ∀ i, x i ∈ ball (c true) R :=
    fun s x hx => (dist_pi_lt_iff hR).mp (hφ s x hx)
  obtain ⟨ψ, hψ, hψlim⟩ := exists_supported_core_sequence A v hv
  obtain ⟨φ, hφ, hφlim⟩ := exists_supported_core_sequence B w hw
  let f (j : ℕ) := formCoreToClosure S.card (ψ j)
  let g (j : ℕ) := formCoreToClosure (n - S.card) (φ j)
  have hf : Tendsto f atTop (𝓝 v) := hψlim
  have hg : Tendsto g atTop (𝓝 w) := hφlim
  choose z hz hrep hnorm using fun j => exists_supportedOccupationProduct_core hR hsep q σ hσ S hS
    (ψ j) (φ j) (hLeft (hψ j)) (hRight (hφ j))
  have hDiff (i j : ℕ) : ‖z i - z j‖ ≤ ‖f i - f j‖ * ‖g i‖ + ‖f j‖ * ‖g i - g j‖ := by
    obtain ⟨p, hp, hpRep, hpNorm⟩ := exists_supportedOccupationProduct_core hR hsep q σ hσ S hS
      (ψ i - ψ j) (φ i) (hLeft ((fermionCoreSupportedIn A).sub_mem (hψ i) (hψ j))) (hRight (hφ i))
    obtain ⟨r, hr, hrRep, hrNorm⟩ := exists_supportedOccupationProduct_core hR hsep q σ hσ S hS
      (ψ j) (φ i - φ j) (hLeft (hψ j)) (hRight ((fermionCoreSupportedIn B).sub_mem (hφ i) (hφ j)))
    have heq : z i - z j = p + r := by
      apply occupationRepresentativeProductMap_injOn hR hsep q σ hσ S
        (D.sub_mem (hz i) (hz j)) (D.add_mem hp hr)
      rw [map_sub, map_add, hrep i, hrep j, hpRep, hrRep, map_sub, map_sub, map_sub, map_sub,
        l2ProductTensor_sub_split]
    rw [map_sub] at hpNorm hrNorm
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hpNorm hrNorm)
  obtain ⟨Cf, hCf⟩ := hf.cauchySeq.isBounded_range.exists_norm_le
  obtain ⟨Cg, hCg⟩ := hg.cauchySeq.isBounded_range.exists_norm_le
  let C := max 1 (max Cf Cg)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hfBound (j : ℕ) : ‖f j‖ ≤ C :=
    (hCf (f j) (mem_range_self j)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hgBound (j : ℕ) : ‖g j‖ ≤ C :=
    (hCg (g j) (mem_range_self j)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCauchy : CauchySeq z := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    let δ := ε / (C + C)
    have hδ : 0 < δ := div_pos hε (add_pos hC hC)
    obtain ⟨Nf, hNf⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq δ hδ
    obtain ⟨Ng, hNg⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq δ hδ
    refine ⟨max Nf Ng, fun i hi j hj => ?_⟩
    have hfi : ‖f i - f j‖ < δ := by
      rw [← dist_eq_norm]
      exact hNf i ((le_max_left _ _).trans hi) j ((le_max_left _ _).trans hj)
    have hgi : ‖g i - g j‖ < δ := by
      rw [← dist_eq_norm]
      exact hNg i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
    calc
      dist (z i) (z j) = ‖z i - z j‖ := dist_eq_norm _ _
      _ ≤ ‖f i - f j‖ * ‖g i‖ + ‖f j‖ * ‖g i - g j‖ := hDiff i j
      _ ≤ ‖f i - f j‖ * C + C * ‖g i - g j‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hgBound i) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hfBound j) (norm_nonneg _))
      _ < δ * C + C * δ :=
        add_lt_add (mul_lt_mul_of_pos_right hfi hC) (mul_lt_mul_of_pos_left hgi hC)
      _ = ε := by
        rw [mul_comm C δ, ← mul_add, show δ * (C + C) = ε from div_mul_cancel₀ _ (add_pos hC hC).ne']
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hclosed : IsClosed (D : Set (sobolevGraphClosure n)) := Submodule.isClosed_topologicalClosure _
  refine ⟨u, hclosed.mem_of_tendsto hu (.of_forall hz), ?_, ?_⟩
  · have hJ : Tendsto (fun j => J (z j)) atTop (𝓝 (J u)) := J.continuous.continuousAt.tendsto.comp hu
    have hL : Tendsto (fun j => L (f j)) atTop (𝓝 (L v)) := L.continuous.continuousAt.tendsto.comp hf
    have hM : Tendsto (fun j => M (g j)) atTop (𝓝 (M w)) := M.continuous.continuousAt.tendsto.comp hg
    have hP := l2ProductTensor_tendsto hL hM
    have heq : (fun j => J (z j)) = fun j => l2ProductTensor (L (f j)) (M (g j)) := funext hrep
    rw [heq] at hJ
    exact tendsto_nhds_unique hJ hP
  · exact le_of_tendsto_of_tendsto' hu.norm (hf.norm.mul hg.norm) hnorm

end Isomerization
