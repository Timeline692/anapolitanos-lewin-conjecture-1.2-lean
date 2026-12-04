import Isomerization.TwoClusterExteriorShellDescent
import Isomerization.TwoClusterRelativeDescent
import Isomerization.GroundMixedNeutralRayBinding

open Metric Set
open scoped unitInterval

noncomputable section
namespace Isomerization

set_option maxHeartbeats 7000000 in
/-- At fixed two-fragment shape, a closed-sublevel exterior entrance
reaches any prescribed sufficiently distant inner sphere with strict
energy there. Arbitrarily distant subthreshold witnesses are the only
binding input. -/
theorem uniform_twoCluster_groundEnergy_shell_entry_of_binding_on_compact
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hν : Function.Surjective ν) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ Q ∈ K, ∀ {L : ℝ} (F : Spatial → Configuration m),
      ContinuousOn F {y | L < ‖y‖} →
      (∀ y, L < ‖y‖ → ∀ a, nuclearFragmentConfiguration m (F y) ν a =
        translate (nuclearFragment m ν a) (twoClusterRelativeCentre y a) (Q a)) →
      (∀ B : ℝ, ∃ (W : Configuration m) (centres : Bool → Spatial),
        B ≤ dist (centres true) (centres false) ∧
        (∀ a, nuclearFragmentConfiguration m W ν a =
          translate (nuclearFragment m ν a) (centres a) (Q a)) ∧
        groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons) →
      ∀ {s ρ c : ℝ}, R ≤ s → L ≤ s → s < ρ → ∀ x, ρ < ‖x‖ → groundEnergy m (F x) ≤ c →
      ∃ z, ‖z‖ = ρ ∧ groundEnergy m (F z) < c ∧
        JoinedIn ({y | s < ‖y‖} ∩ {y | groundEnergy m (F y) ≤ c}) x z ∧
        JoinedIn {W | groundEnergy m W ≤ c} (F x) (F z) := by
  obtain ⟨R, hR, hDescent⟩ := uniform_twoClusterRelative_groundEnergy_descent_on_compact m ν hν hn hK hne
  refine ⟨R, hR, ?_⟩
  intro Q hQ L F hFCont hF hBinding s ρ c hsR hsL hρ x hx hLevel
  let f (y : Spatial) := groundEnergy m (F y)
  let D := fragmentThreshold (nuclearFragment m ν) Q m.electrons
  let U := {y : Spatial | s < ‖y‖} ∩ {y | f y ≤ c}
  have hs : 0 ≤ s := zero_le_one.trans (hR.trans hsR)
  have hf : ContinuousOn f {y | s < ‖y‖} :=
    (groundEnergy_continuous m).comp_continuousOn (hFCont.mono (fun y hy => hsL.trans_lt hy))
  have hMin (y : Spatial) (hy : s < ‖y‖) : ¬ IsLocalMin f y := by
    intro hLocal
    have hSet : {z : Spatial | f y ≤ f z} ∈ nhds y := hLocal
    obtain ⟨ε, hε, hNear⟩ := Metric.mem_nhds_iff.mp hSet
    obtain ⟨z, p, hp, hDrop⟩ := hDescent Q hQ F hF y (hsR.trans hy.le) (hsL.trans_lt hy) ε hε
    have hZ : z ∈ ball y ε := mem_ball.mpr (by simpa only [p.target] using (hp 1).2)
    have hLower : f y ≤ f z := hNear hZ
    have hUpper : f z < f y := by simpa only [p.target] using hDrop 1 (by norm_num)
    exact (not_lt_of_ge hLower) hUpper
  have hLimit (ε : ℝ) (hε : 0 < ε) : ∃ B, ∀ y, B ≤ ‖y‖ → |f y - D| < ε := by
    obtain ⟨B, _, hB⟩ := dist_fragmentGroundEnergy_fragmentThreshold_le_on_compact m ν m.electrons
      hK (half_pos hε)
    refine ⟨max B (L + 1), ?_⟩
    intro y hy
    have hyL : L < ‖y‖ := (lt_add_one L).trans_le ((le_max_right _ _).trans hy)
    have hSep (a b : Bool) (hab : a ≠ b) :
        B ≤ dist (twoClusterRelativeCentre y a) (twoClusterRelativeCentre y b) :=
      (le_max_left _ _).trans (hy.trans_eq (dist_twoClusterRelativeCentre y hab).symm)
    have hE := hB Q hQ (F y) (twoClusterRelativeCentre y) (hF y hyL) hSep
    exact (by simpa only [Real.dist_eq, fragmentGroundEnergy_neutral] using hE :
      |f y - D| ≤ ε / 2).trans_lt (half_lt_self hε)
  have hBelow (B : ℝ) : ∃ y, B ≤ ‖y‖ ∧ f y < D := by
    obtain ⟨W, centres, hSep, hW, hE⟩ := hBinding (max B (L + 1))
    let y := centres true - centres false
    have hNorm : ‖y‖ = dist (centres true) (centres false) := (dist_eq_norm _ _).symm
    have hyL : L < ‖y‖ :=
      (lt_add_one L).trans_le ((le_max_right _ _).trans (hSep.trans_eq hNorm.symm))
    have hEq := eq_translate_of_twoClusterRelativeLayout m ν Q W (F y) centres rfl hW (hF y hyL)
    refine ⟨y, (le_max_left _ _).trans (hSep.trans_eq hNorm.symm), ?_⟩
    rwa [hEq, groundEnergy_translate] at hE
  have hxL : L < ‖x‖ := hsL.trans_lt (hρ.trans hx)
  let ε := ‖x‖ - ρ
  have hε : 0 < ε := sub_pos.mpr hx
  obtain ⟨w, p, hp, hDrop⟩ := hDescent Q hQ F hF x (hsR.trans (hρ.trans hx).le) hxL ε hε
  have hOut (t : I) : ρ < ‖p t‖ := by
    have hTri := dist_triangle x (p t) 0
    rw [dist_zero_right, dist_zero_right, dist_comm x (p t)] at hTri
    have hNear : dist (p t) x < ‖x‖ - ρ := (hp t).2
    linarith only [hTri, hNear]
  have hwρ : ρ < ‖w‖ := by simpa only [p.target] using hOut 1
  have hDropW : f w < f x := by simpa only [p.target] using hDrop 1 (by norm_num)
  have hwc : f w < c := hDropW.trans_le hLevel
  have hFirst : JoinedIn U x w := by
    refine ⟨p, ?_⟩
    intro t
    change s < ‖p t‖ ∧ f (p t) ≤ c
    refine ⟨hρ.trans (hOut t), ?_⟩
    rcases eq_or_lt_of_le t.property.1 with ht | ht
    · have ht₀ : t = 0 := Subtype.ext ht.symm
      simpa only [ht₀, p.source] using hLevel
    · exact (hDrop t ht).le.trans hLevel
  obtain ⟨z, hz, hSecond⟩ := strict_spatialExterior_reaches_sphere_of_threshold hs hρ hf hMin hLimit hBelow hwρ hwc
  have hJoined : JoinedIn U x z := hFirst.trans (hSecond.mono fun y hy => by
    change s < ‖y‖ ∧ f y ≤ c
    exact ⟨hy.1, (show f y < c from hy.2).le⟩)
  refine ⟨z, hz, hSecond.mem.2.2, hJoined, ?_⟩
  have hFOn : ContinuousOn F U := hFCont.mono fun y hy => hsL.trans_lt hy.1
  exact (hJoined.map_continuousOn hFOn).mono (fun W ⟨y, hy, hEq⟩ => hEq ▸ hy.2)

set_option maxHeartbeats 4200000 in
/-- For a strictly neutral two-fragment optimum, the actual unrotated
attractive ray supplies all arbitrarily distant binding witnesses. -/
theorem exists_twoCluster_shell_binding_witness_of_strictNeutral
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a))
    (B : ℝ) :
    ∃ (W : Configuration m) (centres : Bool → Spatial),
      B ≤ dist (centres true) (centres false) ∧
      (∀ a, nuclearFragmentConfiguration m W ν a =
        translate (nuclearFragment m ν a) (centres a) (Q a)) ∧
      groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  obtain ⟨L, _, F, _, hF⟩ := exists_twoClusterRelativeLayout m ν Q base
  obtain ⟨e, R, hR, hRay⟩ := exists_groundEnergy_lt_neutralFragmentSum_on_unrotated_ray m ν Q hNuc₁ hNuc₂ hStrict
  let r := max (max B R) (L + 1)
  have hrR : R ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hrB : B ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hrL : L < r := (lt_add_one L).trans_le (le_max_right _ _)
  have hrPos : 0 < r := zero_lt_one.trans_le (hR.trans hrR)
  let y := r • e.val
  have hy : ‖y‖ = r := by rw [norm_smul, e.property, mul_one, Real.norm_of_nonneg hrPos.le]
  let centres := twoClusterRelativeCentre y
  have hSep : dist (centres true) (centres false) = r :=
    (dist_twoClusterRelativeCentre y (a := true) (b := false) (by decide)).trans hy
  have hDiff : centres true - centres false = r • e.val := by simp [centres, twoClusterRelativeCentre, y]
  have hLay := hF y (hrL.trans_eq hy.symm)
  have hThresh : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a)
      (nuclearFragment m ν a).electrons) = fragmentThreshold (nuclearFragment m ν) Q m.electrons :=
    dissociationThreshold_eq_of_strict_allocation _ _ (neutralFragmentAllocation m ν) hStrict
  refine ⟨F y, centres, hrB.trans_eq hSep.symm, hLay, ?_⟩
  rw [← hThresh]
  exact hRay (F y) centres r hrR hDiff hLay

end Isomerization
