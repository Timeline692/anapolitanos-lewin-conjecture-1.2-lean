import Isomerization.ClosePairSpectatorPathLift
import Mathlib.Analysis.NormedSpace.Connected

open Metric Set

noncomputable section
namespace Isomerization

/-- One can move out along the same ray to any greater radius while
keeping the original distance as a lower bound. -/
theorem exists_joinedIn_spatial_exterior_to_sphere (a z : Spatial) {R : ℝ}
    (hpos : 0 < dist z a) (hR : dist z a ≤ R) :
    ∃ w ∈ sphere a R, JoinedIn {x | dist z a ≤ dist x a} z w := by
  let d := dist z a
  let l (t : ℝ) := 1 + (R / d - 1) * t
  let f (t : ℝ) := a + l t • (z - a)
  have hFactor : 1 ≤ R / d := by
    apply (le_div_iff₀ hpos).mpr
    rw [one_mul]
    exact hR
  have hStretch {t : ℝ} (ht : 0 ≤ t) : 1 ≤ l t :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hFactor) ht)
  have hdist {t : ℝ} (ht : 0 ≤ t) : dist (f t) a = l t * d := by
    rw [dist_eq_norm, show f t - a = l t • (z - a) by dsimp only [f]; abel,
      norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hStretch ht)), ← dist_eq_norm]
  have hEnd : dist (f 1) a = R := by
    rw [hdist zero_le_one, show l 1 = R / d by dsimp only [l]; ring]
    exact div_mul_cancel₀ _ hpos.ne'
  have hStart : f 0 = z := by simp [f, l]
  have hContinuous : Continuous f := by fun_prop
  refine ⟨f 1, mem_sphere.mpr hEnd,
    JoinedIn.ofLine hContinuous.continuousOn hStart rfl ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change d ≤ dist (f t) a
  rw [hdist ht.1]
  exact (one_mul d).symm.trans_le (mul_le_mul_of_nonneg_right (hStretch ht.1) hpos.le)

/-- Two locations beyond a positive radius in physical space are joined
outside that radius. The two radial arcs meet a common sphere. -/
theorem joinedIn_spatial_exterior (a : Spatial) {R : ℝ} (hR : 0 < R)
    {x y : Spatial} (hx : R ≤ dist x a) (hy : R ≤ dist y a) :
    JoinedIn {z | R ≤ dist z a} x y := by
  let r := max (dist x a) (dist y a)
  obtain ⟨u, hu, hxu⟩ := exists_joinedIn_spatial_exterior_to_sphere a x
    (hR.trans_le hx) (le_max_left _ _ : dist x a ≤ r)
  obtain ⟨v, hv, hyv⟩ := exists_joinedIn_spatial_exterior_to_sphere a y
    (hR.trans_le hy) (le_max_right _ _ : dist y a ≤ r)
  have hRank : 1 < Module.rank ℝ Spatial := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ Spatial by
      rw [finrank_euclideanSpace_fin]
      decide)
  have hr : R ≤ r := hx.trans (le_max_left _ _)
  have huv := (isPathConnected_sphere hRank a (hR.le.trans hr)).joinedIn u hu v hv
  exact (hxu.mono fun _ h => hx.trans h).trans
    ((huv.mono fun _ h => hr.trans_eq (mem_sphere.mp h).symm).trans
      (hyv.mono fun _ h => hy.trans h).symm)

variable {ι : Type*} [DecidableEq ι]

set_option maxHeartbeats 1000000 in
/-- Keeping a strict isolated pair fixed, two sufficiently remote
placements of the same spectator shape are joined by an actual strict
Coulomb sublevel path in the original nuclear labelling. -/
theorem exists_closePair_strict_spectator_exterior_join
    (m : Molecule) (ν : Fin m.nuclei → ι) {i j k : ι}
    (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    {np ns : ℕ} (hCount : np + ns = m.electrons)
    (W : Configuration (nuclearSubset m ν {i, j})) (Z : Configuration (nuclearFragment m ν k))
    {D : ℝ} (hBelow : fragmentGroundEnergy (nuclearSubset m ν {i, j}) W np < D) :
    ∃ L : ℝ, 0 < L ∧ ∀ (Y₀ Y₁ : Configuration m) (z₀ z₁ : Spatial), L ≤ ‖z₀‖ → L ≤ ‖z₁‖ →
      nuclearSubsetConfiguration m Y₀ ν {i, j} = W →
      nuclearSubsetConfiguration m Y₁ ν {i, j} = W →
      nuclearFragmentConfiguration m Y₀ ν k = translate (nuclearFragment m ν k) z₀ Z →
      nuclearFragmentConfiguration m Y₁ ν k = translate (nuclearFragment m ν k) z₁ Z →
      JoinedIn {Y | groundEnergy m Y < D + fragmentGroundEnergy (nuclearFragment m ν k) Z ns} Y₀ Y₁ := by
  let K : Set (Configuration (nuclearSubset m ν {i, j})) := {W}
  have hW : W ∈ K := mem_singleton W
  have hK : ∀ U ∈ K, fragmentGroundEnergy (nuclearSubset m ν {i, j}) U np < D := by
    intro U hU
    rw [show U = W from mem_singleton_iff.mp hU]
    exact hBelow
  obtain ⟨L, hL, F, hF, hPoint⟩ := exists_closePairSpectator_strict_layout_on_compact
    m ν hik hjk hCover hCount (isCompact_singleton (x := W)) ⟨W, hW⟩ Z D hK
  refine ⟨L, hL, fun Y₀ Y₁ z₀ z₁ h₀ h₁ hP₀ hP₁ hS₀ hS₁ => ?_⟩
  have hExterior := joinedIn_spatial_exterior (0 : Spatial) hL
    (by rwa [dist_zero_right] : L ≤ dist z₀ 0) (by rwa [dist_zero_right] : L ≤ dist z₁ 0)
  obtain ⟨p, hp⟩ := hExterior
  let T (t : unitInterval) : K × {z : Spatial // L ≤ ‖z‖} :=
    (⟨W, hW⟩, ⟨p t, by simpa only [dist_zero_right] using hp t⟩)
  have hT : Continuous T := continuous_const.prodMk (p.continuous.subtype_mk _)
  have hSource : F (T 0) = Y₀ := by
    apply configuration_eq_of_closePairSpectator_projections m ν hik hjk hCover
    · exact (hPoint (T 0)).1.trans hP₀.symm
    · have h := (hPoint (T 0)).2.1
      change nuclearFragmentConfiguration m (F (T 0)) ν k = translate (nuclearFragment m ν k) (p 0) Z at h
      exact (h.trans (congrArg (fun z => translate (nuclearFragment m ν k) z Z) p.source)).trans hS₀.symm
  have hTarget : F (T 1) = Y₁ := by
    apply configuration_eq_of_closePairSpectator_projections m ν hik hjk hCover
    · exact (hPoint (T 1)).1.trans hP₁.symm
    · have h := (hPoint (T 1)).2.1
      change nuclearFragmentConfiguration m (F (T 1)) ν k = translate (nuclearFragment m ν k) (p 1) Z at h
      exact (h.trans (congrArg (fun z => translate (nuclearFragment m ν k) z Z) p.target)).trans hS₁.symm
  let q : Path Y₀ Y₁ :=
    { toFun := F ∘ T
      continuous_toFun := hF.comp hT
      source' := hSource
      target' := hTarget }
  exact ⟨q, fun t => (hPoint (T t)).2.2⟩

end Isomerization
