import Isomerization.DirichletNearOptimalAllocationExteriorTail
import Isomerization.ClosedCutoffEstimates

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Topology

noncomputable section
namespace Isomerization

variable {n : ℕ}

private theorem scalarMultiplier_mem_closedDirichletFormDomain_of_kept_support
    {Ω Ω' : Set (Positions n)} (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (hSupp : ∀ x ∈ Ω, f x ≠ 0 → x ∈ Ω')
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain Ω) :
    scalarMultiplier f hf hB hD hperm u ∈ closedDirichletFormDomain Ω' := by
  let F := scalarMultiplier f hf hB hD hperm
  change u ∈ F ⁻¹' (closedDirichletFormDomain Ω' : Set (sobolevGraphClosure n))
  change u ∈ (closedDirichletFormDomain Ω : Set (sobolevGraphClosure n)) at hu
  rw [closedDirichletFormDomain_carrier] at hu
  refine closure_minimal ?_ ((Submodule.isClosed_topologicalClosure _).preimage F.continuous) hu
  rintro _ ⟨ψ, hψ, rfl⟩
  change F (formCoreToClosure n ψ) ∈ (closedDirichletFormDomain Ω' : Set (sobolevGraphClosure n))
  rw [closedDirichletFormDomain_carrier, scalarMultiplier_core f hf hB hD hperm]
  apply subset_closure
  refine ⟨_, fun s x hx => hSupp x (hψ s x ?_) ?_, rfl⟩
  · exact fun hzero => hx (show f x • ψ.val s x = 0 by rw [hzero, smul_zero])
  · exact fun hzero => hx (show f x • ψ.val s x = 0 by rw [hzero, zero_smul])

set_option maxHeartbeats 1000000 in
/-- A normalized Dirichlet ground vector can be cut down to a smaller
domain at an energy cost at most twice the exterior mass times the
squared gradient bound. -/
theorem exists_normalized_dirichlet_trial_of_scalar_cutoff
    (m : Molecule) (Y : Configuration m) {Ω Ω' A : Set (Positions n)}
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain Ω) (hm : closedMass u = 1)
    (he : closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y Ω)
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {D C T : ℝ}
    (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (hRange : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hSupp : ∀ x ∈ Ω, f x ≠ 0 → x ∈ Ω')
    (hA : MeasurableSet A) (hOne : ∀ x ∉ A, f x = 1)
    (hFlat : ∀ x ∉ A, fderiv ℝ f x = 0)
    (hC : 0 ≤ C) (hGrad : ∀ x, (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) ≤ C)
    (hT : closedMassOn A u ≤ T) (hT₂ : T ≤ 1 / 2) :
    ∃ v ∈ closedDirichletFormDomain Ω', closedMass v = 1 ∧
      closedFragmentEnergyForm m Y n v ≤ closedDirichletGroundEnergy m Y Ω + 2 * C * T ∧
      ∃ k : ℝ, 0 < k ∧ ∀ s : Spins n,
        (v.val (s, none) : Positions n → ℂ) =ᵐ[volume] fun x => (k : ℂ) • (f x • u.val (s, none) x) := by
  have hB (x : Positions n) : ‖f x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hRange x).1]
    exact (hRange x).2
  let w := scalarMultiplier f hf hB hD hperm u
  have hw : w ∈ closedDirichletFormDomain Ω' :=
    scalarMultiplier_mem_closedDirichletFormDomain_of_kept_support f hf hB hD hperm hSupp hu
  have hMass := closedMass_sub_scalarMultiplier_le_massOn A hA f hf hB hD hperm hRange hOne u
  change closedMass u - closedMass w ≤ _ at hMass
  have hHalf : 1 / 2 ≤ closedMass w := by linarith only [hMass, hm, hT, hT₂]
  have hwPos : 0 < closedMass w := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hHalf
  have hT₀ : 0 ≤ T := (closedMassOn_nonneg A u).trans hT
  have hError : closedFragmentEnergyForm m Y n w - closedDirichletGroundEnergy m Y Ω * closedMass w ≤
      C * closedMassOn A u := by
    change closedFragmentEnergyForm m Y n (scalarMultiplier f hf hB hD hperm u) -
      closedDirichletGroundEnergy m Y Ω * closedMass (scalarMultiplier f hf hB hD hperm u) ≤ _
    rw [closedDirichlet_groundMinimizer_scalarMultiplier_agmon m Y hu hm he f hf hB hD hperm,
      closedMassOn, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← integral_const_mul, ← integral_indicator hA]
    apply integral_mono (integrable_closedWeightedGradientDensity f hf hD u s)
      (((spinorL2_integrable_norm_sq (u.val (s, none))).const_mul C).indicator hA)
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hGrad x) (sq_nonneg _)
    · rw [indicator_of_notMem hx]
      change (∑ i, ∑ j : Fin 3, (fderiv ℝ f x (coordinateDirection i j)) ^ 2) * ‖u.val (s, none) x‖ ^ 2 ≤ 0
      simp [hFlat x hx]
  have hBound : C * T ≤ (2 * C * T) * closedMass w := by
    have h := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 2 * C * T by positivity)
    nlinarith only [h]
  have hRayleigh : closedFragmentEnergyForm m Y n w / closedMass w ≤
      closedDirichletGroundEnergy m Y Ω + 2 * C * T := by
    apply (div_le_iff₀ hwPos).mpr
    nlinarith only [hError, hBound, mul_le_mul_of_nonneg_left hT hC]
  let k := (Real.sqrt (closedMass w))⁻¹
  let v := (k : ℂ) • w
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr hwPos)
  have hksq : k ^ 2 = (closedMass w)⁻¹ := by
    dsimp only [k]
    rw [inv_pow, Real.sq_sqrt hwPos.le]
  refine ⟨v, (closedDirichletFormDomain Ω').smul_mem _ hw, ?_, ?_, k, hk, ?_⟩
  · change closedMass ((k : ℂ) • w) = 1
    rw [closedMass_smul_real, hksq, inv_mul_cancel₀ hwPos.ne']
  · change closedFragmentEnergyForm m Y n ((k : ℂ) • w) ≤ _
    rw [closedFragmentEnergyForm_smul_real, hksq, inv_mul_eq_div]
    exact hRayleigh
  · intro s
    filter_upwards [Lp.coeFn_smul (k : ℂ) (w.val (s, none)),
      scalarMultiplier_mass_ae f hf hB hD hperm u s] with x hx hmul
    change ((k : ℂ) • w.val (s, none) : SpinorL2 n) x = _
    exact hx.trans (congrArg (fun z : ℂ => (k : ℂ) • z) hmul)

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private theorem mem_clusterOccupationSector_of_mem_smaller_interior
    {R s : ℝ} (hR : 0 < R) (hsR : s ≤ R) (c : ι → Spatial)
    (hSep : Pairwise fun j k => 4 * R ≤ dist (c j) (c k))
    (q : ElectronAllocation ι n) {x : Positions n} (hx : x ∈ clusterOccupationSector R c q)
    (hInner : x ∈ multiClusterInteriorRegion s c) : x ∈ clusterOccupationSector s c q := by
  obtain ⟨η, hη, hCell⟩ := (mem_clusterOccupationSector R c q x).mp hx
  refine (mem_clusterOccupationSector s c q x).mpr ⟨η, hη, fun i => ?_⟩
  obtain ⟨j, hj⟩ := (mem_multiClusterInteriorRegion s c x).mp hInner i
  have hjη : j = η i := by
    by_contra hne
    have hTriangle := dist_triangle (c j) (x i) (c (η i))
    rw [dist_comm (c j) (x i)] at hTriangle
    linarith only [hTriangle, hj, hCell i, hSep hne, hsR, hR]
  simpa only [hjη] using hj

set_option maxHeartbeats 1500000 in
/-- The spatial interior cutoff of a fixed-sector minimizer retains the
same occupation in the smaller balls. The exterior jet mass bounds the
normalized energy loss. -/
theorem exists_clusterOccupationSector_normalized_cutoff_trial_of_jetTail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : Molecule) (Y : Configuration m)
      (c : ι → Spatial) (q : ElectronAllocation ι n) {R s : ℝ}, 0 < s → 4 * s ≤ R →
      (Pairwise fun j k => 4 * R ≤ dist (c j) (c k)) →
      2 * (1 + Real.log ((n : ℝ) + 1)) + Real.log (Fintype.card ι : ℝ) ≤ 2 * s →
      ∀ u : sobolevGraphClosure n, u ∈ closedDirichletFormDomain (clusterOccupationSector R c q) →
      closedMass u = 1 →
      closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) →
      ∀ {T : ℝ}, 0 ≤ T → T ≤ 1 / 2 →
      (∑ j : JetIndex n, ∫⁻ x in multiClusterExteriorRegion (s / 2) c,
        ENNReal.ofReal (‖u.val j x‖ ^ 2)) ≤ ENNReal.ofReal T →
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * s) c q), closedMass v = 1 ∧
        closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) ≤ closedFragmentEnergyForm m Y n v ∧
        closedFragmentEnergyForm m Y n v ≤ closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) +
          2 * (C / s ^ 2) * T ∧
        ∃ k : ℝ, 0 < k ∧ ∀ σ : Spins n,
          (v.val (σ, none) : Positions n → ℂ) =ᵐ[volume] fun x =>
            (k : ℂ) • (clusterInteriorCutoff s c x • u.val (σ, none) x) := by
  obtain ⟨C, hC, hGrad⟩ := clusterInteriorCutoff_derivative_sq_sum_le n
  obtain ⟨D, _, hDer⟩ := clusterInteriorCutoff_derivative_le
  refine ⟨C, hC, ?_⟩
  intro m Y c q R s hs hsR hSep hLarge u hu hm he T hT₀ hT₂ hTail
  let f := clusterInteriorCutoff (n := n) s c
  let A := multiClusterExteriorRegion (n := n) (s / 2) c
  have hR : 0 < R := by linarith only [hs, hsR]
  have hNear (x : Positions n) (hx : x ∉ A) : ∀ i, ∃ j, dist (x i) (c j) ≤ s := by
    intro i
    obtain ⟨j, hj⟩ := (mem_multiClusterInteriorRegion s c x).mp hx i
    exact ⟨j, hj.le⟩
  have hD (x : Positions n) (i : Fin n) (j : Fin 3) :
      ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D / s := by
    simpa only [Real.norm_eq_abs] using hDer hs c x i j
  have hSupp (x : Positions n) (hx : x ∈ clusterOccupationSector R c q) (hfx : f x ≠ 0) :
      x ∈ clusterOccupationSector (4 * s) c q := by
    apply mem_clusterOccupationSector_of_mem_smaller_interior hR hsR c hSep q hx
    change x ∉ multiClusterExteriorRegion ((4 * s) / 2) c
    intro hFar
    apply hfx
    apply clusterInteriorCutoff_eq_zero_of_far hs hLarge c x
    simpa only [multiClusterExteriorRegion, mem_setOf_eq, show 2 * (4 * s / 2) = 4 * s by ring] using hFar
  obtain ⟨v, hv, hvm, hvUp, hvPhys⟩ := exists_normalized_dirichlet_trial_of_scalar_cutoff
    m Y hu hm he f (clusterInteriorCutoff_smooth s c) hD (clusterInteriorCutoff_perm s c)
    (clusterInteriorCutoff_mem_Icc s c) hSupp (measurableSet_multiClusterExteriorRegion (s / 2) c)
    (fun x hx => clusterInteriorCutoff_eq_one_of_near hs c x (hNear x hx))
    (fun x hx => clusterInteriorCutoff_fderiv_eq_zero_of_near hs c x (hNear x hx))
    (div_nonneg hC (sq_nonneg s)) (hGrad hs c)
    (closedMassOn_le_of_jetLIntegral_le A u hT₀ hTail) hT₂
  have hSub : clusterOccupationSector (4 * s) c q ⊆ clusterOccupationSector R c q := by
    intro x hx
    obtain ⟨η, hη, hCell⟩ := (mem_clusterOccupationSector (4 * s) c q x).mp hx
    exact (mem_clusterOccupationSector R c q x).mpr ⟨η, hη, fun i => (hCell i).trans_le hsR⟩
  have hvm₀ : 0 < closedMass v := by rw [hvm]; exact zero_lt_one
  have hvLow := (fragmentGroundEnergy_le_and_closedDirichletGroundEnergy_le_rayleigh m Y
    (closedDirichletFormDomain_mono hSub hv) hvm₀).2
  rw [hvm, div_one] at hvLow
  exact ⟨v, hv, hvm, hvLow, hvUp, hvPhys⟩

set_option maxHeartbeats 1800000 in
/-- A normalized minimizer in a near-optimal fixed allocation can be
truncated to smaller balls of that same allocation with exponentially
small energy loss, uniformly on compact internal shapes. -/
theorem uniform_nearOptimalAllocation_dirichlet_cutoff_trial_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ j, Configuration (nuclearFragment m ν j))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a S R₀ s₀ C δ : ℝ, 0 < a ∧ 0 < S ∧ 0 < R₀ ∧ 1 ≤ s₀ ∧ 0 ≤ C ∧ 0 < δ ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun j k => S ≤ dist (c j) (c k)) →
      ∀ R ≥ R₀, (Pairwise fun j k => 4 * R ≤ dist (c j) (c k)) →
      ∀ q : ElectronAllocation ι n,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q n + δ →
      ∀ u : sobolevGraphClosure n, u ∈ closedDirichletFormDomain (clusterOccupationSector R c q) →
      closedMass u = 1 →
      closedFragmentEnergyForm m Y n u = closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) →
      ∀ s ≥ s₀, 4 * s ≤ R →
      ∃ v ∈ closedDirichletFormDomain (clusterOccupationSector (4 * s) c q), closedMass v = 1 ∧
        closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) ≤ closedFragmentEnergyForm m Y n v ∧
        closedFragmentEnergyForm m Y n v ≤ closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) +
          C * Real.exp (-a * s) ∧
        ∃ k : ℝ, 0 < k ∧ ∀ σ : Spins n,
          (v.val (σ, none) : Positions n → ℂ) =ᵐ[volume] fun x =>
            (k : ℂ) • (clusterInteriorCutoff s c x • u.val (σ, none) x) := by
  obtain ⟨a, S, R₀, ρ₀, M, δ, ha, hS, hR₀, _, hM, hδ, hTail⟩ :=
    uniform_nearOptimalAllocation_dirichlet_exterior_jet_tail_on_compact m ν hn hnZ hK hne
  obtain ⟨C, hC, hCut⟩ := exists_clusterOccupationSector_normalized_cutoff_trial_of_jetTail (ι := ι) (n := n)
  let H := 2 * (1 + Real.log ((n : ℝ) + 1)) + Real.log (Fintype.card ι : ℝ)
  let s₀ := max (max 1 (2 * ρ₀)) (max (H / 2) (M / a))
  have hOne : 1 ≤ s₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨2 * a, S, R₀, s₀, 2 * C * M, δ, by positivity, hS, hR₀, hOne, by positivity, hδ, ?_⟩
  intro Q hQ Y c hc hSep R hR hSepR q hq u hu hm he s hs hsR
  have hsOne : 1 ≤ s := hOne.trans hs
  have hsPos : 0 < s := zero_lt_one.trans_le hsOne
  have hsρ₀ : ρ₀ ≤ s / 2 := by
    have h : 2 * ρ₀ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
    linarith only [h]
  have hsH : H ≤ 2 * s := by
    have h : H / 2 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
    linarith only [h]
  let T := Real.exp (-2 * a * s) * M
  have hT₀ : 0 ≤ T := mul_nonneg (Real.exp_nonneg _) hM
  have hT₂ : T ≤ 1 / 2 := by
    have hMa : M / a ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
    have hMs := (div_le_iff₀ ha).mp hMa
    change Real.exp (-2 * a * s) * M ≤ 1 / 2
    rw [show -2 * a * s = -(2 * a * s) by ring, Real.exp_neg, inv_mul_eq_div]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [hMs, Real.add_one_le_exp (2 * a * s)]
  have hJet := (hTail Q hQ Y c hc hSep R hR hSepR q hq).2 u hu hm he (s / 2) hsρ₀
  rw [show -4 * a * (s / 2) = -2 * a * s by ring] at hJet
  obtain ⟨v, hv, hvm, hvLow, hvUp, hvPhys⟩ :=
    hCut m Y c q hsPos hsR hSepR hsH u hu hm he hT₀ hT₂ hJet
  have hsSq : 1 ≤ s ^ 2 := by nlinarith only [sq_nonneg (s - 1), hsOne]
  have hCost : 2 * (C / s ^ 2) * T ≤ 2 * C * M * Real.exp (-(2 * a) * s) := by
    calc
      _ = (2 * C * M * Real.exp (-(2 * a) * s)) / s ^ 2 := by
        dsimp only [T]
        rw [show -(2 * a) * s = -2 * a * s by ring]
        ring
      _ ≤ _ := div_le_self (by positivity) hsSq
  exact ⟨v, hv, hvm, hvLow, hvUp.trans (add_le_add_left hCost _), hvPhys⟩

end Isomerization
