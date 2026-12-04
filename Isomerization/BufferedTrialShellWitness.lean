import Isomerization.CompactShellComponents
import Isomerization.ExteriorSuperharmonicDescent
import Isomerization.PuncturedSpatialSphere

open Set Filter Metric
open scoped Topology Matrix

noncomputable section
namespace Isomerization

private theorem norm_radialDirection {r : ℝ} (hr : 0 ≤ r) (e : UnitSpatialSphere) :
    ‖r • e.val‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    mem_sphere_zero_iff_norm.mp e.property, mul_one]

/-- The descent path gives a margin for the trial itself on the sphere,
as well as a path through the true energy strict sublevel. -/
theorem strictlySuperharmonic_reaches_trialSphere
    {X : Type*} [TopologicalSpace X] (realize : Spatial → X) (E : X → ℝ)
    {s r D β : ℝ} {J : Spatial → ℝ} {a : Spatial} (hβ : 0 < β)
    (hRealize : ContinuousOn realize {y | s < ‖y‖})
    (hUpper : ∀ y, s < ‖y‖ → E (realize y) - D ≤ J y)
    (hF : ContDiffOn ℝ 2 (fun y : Spatial => J y + β / ‖y‖ ^ (6 : ℕ)) {y | s < ‖y‖})
    (hTrace : ∀ y, s < ‖y‖ →
      (spatialHessianMatrix (fun z : Spatial => J z + β / ‖z‖ ^ (6 : ℕ)) y).trace < 0)
    (hOutside : ∀ h < 0, ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → h ≤ J y)
    (hsr : s < r) (hra : r < ‖a‖) (ha : J a + β / ‖a‖ ^ (6 : ℕ) < 0) :
    ∃ y, ‖y‖ = r ∧ J y ≤ -(β / r ^ (6 : ℕ)) ∧
      JoinedIn {z | E z < D} (realize a) (realize y) := by
  let h := (J a + β / ‖a‖ ^ (6 : ℕ)) / 2
  have hh : h < 0 := div_neg_of_neg_of_pos ha two_pos
  have hEntry : J a + β / ‖a‖ ^ (6 : ℕ) < h := by
    dsimp only [h]
    linarith only [ha]
  have hPenalty (y : Spatial) : 0 ≤ β / ‖y‖ ^ (6 : ℕ) :=
    div_nonneg hβ.le (pow_nonneg (norm_nonneg _) _)
  obtain ⟨R, hR⟩ := hOutside h hh
  obtain ⟨y, hy, hPath⟩ := strictlySuperharmonic_exteriorComponent_reaches_sphere hF hTrace
    ⟨R, fun z hz => (hR z hz).trans (le_add_of_nonneg_right (hPenalty z))⟩ hsr hra hEntry
  have hMargin : J y + β / ‖y‖ ^ (6 : ℕ) < h := hPath.mem.2.2
  rw [hy] at hMargin
  refine ⟨y, hy, by linarith only [hMargin, hh], ?_⟩
  refine (hPath.map_continuousOn (hRealize.mono inter_subset_left)).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  have hzF : J z + β / ‖z‖ ^ (6 : ℕ) < h := hz.2
  change E (realize z) < D
  linarith only [hUpper z hz.1, hzF, hPenalty z, hh]

/-- Distant buffered entrances in varying trial parameters select one
physical component and one limiting trial. That trial has a quantitative
witness in the same component on every sphere beyond the fixed shell. -/
theorem exists_frozenTrial_shellWitness_of_distant_entries
    {X K : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocPathConnectedSpace X]
    [TopologicalSpace K] [FirstCountableTopology K] [CompactSpace K]
    (realize : K × Spatial → X) (J : K × Spatial → ℝ) {E : X → ℝ} (hE : Continuous E)
    (s ρ D β : ℝ) (hsρ : s < ρ) (hρ : 0 < ρ) (hβ : 0 < β)
    (hRealize : ContinuousOn realize {q | s < ‖q.2‖})
    (hJ : ContinuousOn J {q | s < ‖q.2‖})
    (hUpper : ∀ q, s < ‖q.2‖ → E (realize q) - D ≤ J q)
    (hF : ∀ p, ContDiffOn ℝ 2 (fun y : Spatial => J (p, y) + β / ‖y‖ ^ (6 : ℕ)) {y | s < ‖y‖})
    (hTrace : ∀ p y, s < ‖y‖ →
      (spatialHessianMatrix (fun z : Spatial => J (p, z) + β / ‖z‖ ^ (6 : ℕ)) y).trace < 0)
    (hOutside : ∀ p h, h < 0 → ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → h ≤ J (p, y))
    (state : ℕ → K) (entrance : ℕ → X) (entry : ℕ → Spatial)
    (hFar : Tendsto (fun n => ‖entry n‖) atTop atTop)
    (hEnter : ∀ n, J (state n, entry n) + β / ‖entry n‖ ^ (6 : ℕ) < 0)
    (hJoin : ∀ n, JoinedIn {z | E z < D} (entrance n) (realize (state n, entry n))) :
    ∃ a : X, E a ≤ D - β / ρ ^ (6 : ℕ) ∧ ∃ p₀ : K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (state ∘ σ) atTop (𝓝 p₀) ∧
      (∀ n, JoinedIn {z | E z < D} a (entrance (σ n))) ∧
      ∀ r > ρ, ∃ e : UnitSpatialSphere, J (p₀, r • e.val) ≤ -(β / r ^ (6 : ℕ)) ∧
        JoinedIn {z | E z < D} a (realize (p₀, r • e.val)) := by
  let lift (r : ℝ) (q : K × UnitSpatialSphere) : K × Spatial := (q.1, r • q.2.val)
  have hLift (r : ℝ) : Continuous (lift r) :=
    continuous_fst.prodMk (continuous_const.smul (continuous_subtype_val.comp continuous_snd))
  have hLiftRange (r : ℝ) (hr : ρ ≤ r) (q : K × UnitSpatialSphere) :
      lift r q ∈ {q : K × Spatial | s < ‖q.2‖} := by
    change s < ‖r • q.2.val‖
    rw [norm_radialDirection (hρ.le.trans hr)]
    exact hsρ.trans_le hr
  have hCross (r : ℝ) (hr : ρ ≤ r) (n : ℕ) (hn : r < ‖entry n‖) :
      ∃ e : UnitSpatialSphere, J (state n, r • e.val) ≤ -(β / r ^ (6 : ℕ)) ∧
        JoinedIn {z | E z < D} (entrance n) (realize (state n, r • e.val)) := by
    let p := state n
    have hCont : ContinuousOn (fun y => realize (p, y)) {y : Spatial | s < ‖y‖} :=
      hRealize.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy)
    obtain ⟨y, hy, hMargin, hPath⟩ := strictlySuperharmonic_reaches_trialSphere
      (fun y => realize (p, y)) E hβ hCont (fun y hy => hUpper (p, y) hy)
      (hF p) (hTrace p) (hOutside p) (hsρ.trans_le hr) hn (hEnter n)
    have hrPos := hρ.trans_le hr
    let e : UnitSpatialSphere := ⟨r⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hrPos, hy, inv_mul_cancel₀ hrPos.ne']⟩
    have hRec : r • e.val = y := smul_inv_smul₀ hrPos.ne' y
    refine ⟨e, ?_, ?_⟩
    · rw [hRec]
      exact hMargin
    · rw [hRec]
      exact (hJoin n).trans hPath
  have hLate (r : ℝ) : ∀ᶠ n in atTop, r < ‖entry n‖ :=
    hFar.eventually (Ioi_mem_atTop r)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLate ρ)
  let shift : ℕ → ℕ := fun n => N + n
  have hShift : StrictMono shift := fun _ _ hn => Nat.add_lt_add_left hn N
  let flat (r : ℝ) (q : K × UnitSpatialSphere) := realize (lift r q)
  have hFlat (r : ℝ) (hr : ρ ≤ r) : Continuous (flat r) :=
    hRealize.comp_continuous (hLift r) (hLiftRange r hr)
  choose e hMargin hJoined using fun n : ℕ =>
    hCross ρ le_rfl (shift n) (hN (shift n) (Nat.le_add_right N n))
  let points (n : ℕ) : X := flat ρ (state (shift n), e n)
  have hGap (n : ℕ) : E (points n) ≤ D - β / ρ ^ (6 : ℕ) := by
    have hU := hUpper (lift ρ (state (shift n), e n))
      (hLiftRange ρ le_rfl (state (shift n), e n))
    change E (points n) - D ≤ J (state (shift n), ρ • (e n).val) at hU
    linarith only [hU, hMargin n]
  obtain ⟨a, _, ha, τ, hτ, _, hComponent⟩ := exists_single_component_of_compact_shell
    (isCompact_range (hFlat ρ le_rfl)) hE (div_pos hβ (pow_pos hρ _))
    (entrance ∘ shift) points (fun n => ⟨(state (shift n), e n), rfl⟩) hGap hJoined
  let σ₁ := shift ∘ τ
  have hσ₁ : StrictMono σ₁ := hShift.comp hτ
  obtain ⟨p₀, _, μ, hμ, hLimit⟩ :=
    (isCompact_univ : IsCompact (univ : Set K)).tendsto_subseq
      (fun n => mem_univ (state (σ₁ n)))
  let σ := σ₁ ∘ μ
  have hσ : StrictMono σ := hσ₁.comp hμ
  have hComp (n : ℕ) : JoinedIn {z | E z < D} a (entrance (σ n)) :=
    hComponent (μ n)
  refine ⟨a, ha, p₀, σ, hσ, hLimit, hComp, ?_⟩
  intro r hr
  have hFarSub : Tendsto (fun n => ‖entry (σ n)‖) atTop atTop := hFar.comp hσ.tendsto_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hFarSub.eventually (Ioi_mem_atTop r))
  let step (n : ℕ) : ℕ := M + n
  have hStep : StrictMono step := fun _ _ hn => Nat.add_lt_add_left hn M
  choose dir hDirMargin hDirJoined using fun n : ℕ =>
    hCross r hr.le (σ (step n)) (hM (step n) (Nat.le_add_right M n))
  have hTrialCont : Continuous (J ∘ lift r) :=
    hJ.comp_continuous (hLift r) (hLiftRange r hr.le)
  obtain ⟨e₀, _, heMargin, heComp⟩ := exists_frozenTrial_in_component_on_compact_shell
    (isCompact_univ : IsCompact (univ : Set UnitSpatialSphere)) hE (flat r) (hFlat r hr.le)
    (J ∘ lift r) hTrialCont (div_pos hβ (pow_pos (hρ.trans hr) _))
    (state ∘ σ ∘ step) (hLimit.comp hStep.tendsto_atTop) dir (fun _ => mem_univ _)
    (fun p e _ => hUpper (lift r (p, e)) (hLiftRange r hr.le (p, e)))
    hDirMargin (fun n => (hComp (step n)).trans (hDirJoined n))
  exact ⟨e₀, heMargin, heComp⟩

/-- A sixth-order true energy margin survives the seventh-order upper-trial
error and the buffer at all sufficiently large separations. -/
theorem bufferedTrial_entry_of_sixthOrder_energy_margin
    {E D J C β κ r : ℝ} (hr : 0 < r)
    (hEnergy : E - D ≤ -(κ / r ^ (6 : ℕ)))
    (hTrial : J ≤ E - D + 2 * C / r ^ (7 : ℕ))
    (hRadius : 2 * C < (κ - β) * r) :
    J + β / r ^ (6 : ℕ) < 0 := by
  have hError : 2 * C / r ^ (7 : ℕ) < (κ - β) / r ^ (6 : ℕ) := by
    rw [pow_succ]
    calc
      2 * C / (r ^ (6 : ℕ) * r) < ((κ - β) * r) / (r ^ (6 : ℕ) * r) :=
        div_lt_div_of_pos_right hRadius (mul_pos (pow_pos hr _) hr)
      _ = (κ - β) / r ^ (6 : ℕ) := by field_simp
  linarith only [hEnergy, hTrial, hError, sub_div κ β (r ^ (6 : ℕ))]

end Isomerization
