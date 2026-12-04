import Isomerization.GroundMixedNeutralRayBinding
import Isomerization.OptimalAllocationChargeCases
import Isomerization.TwoClusterIonicBoundary
import Isomerization.TwoClusterRelativeLayout

noncomputable section
namespace Isomerization

/-- An optimal ionic occupation binds at the entire sufficiently distant
two-fragment shell, in every direction at fixed internal shapes. -/
theorem exists_groundEnergy_lt_fragmentThreshold_on_separated_ionic_layouts
    (m : Molecule) (ν : Fin m.nuclei → Bool) (Z : ∀ b, Configuration (nuclearFragment m ν b))
    (q : ElectronAllocation Bool m.electrons)
    (hMin : (∑ b, fragmentGroundEnergy (nuclearFragment m ν b) (Z b) (q.val b)) =
      fragmentThreshold (nuclearFragment m ν) Z m.electrons)
    (hOpposite : ∃ a b : Bool, q.val a < (nuclearFragment m ν a).electrons ∧
      (nuclearFragment m ν b).electrons < q.val b) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (Y : Configuration m) (c : Bool → Spatial),
      R ≤ dist (c true) (c false) →
      (∀ b, nuclearFragmentConfiguration m Y ν b = translate (nuclearFragment m ν b) (c b) (Z b)) →
      groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Z m.electrons := by
  have hOcc := q.property
  rw [Fintype.sum_bool] at hOcc
  let S : Finset (Fin m.electrons) := Finset.univ.map (Fin.castLEEmb (show q.val false ≤ m.electrons by omega))
  have hS₁ : S.card = q.val false := by simp [S]
  have hS₂ : m.electrons - S.card = q.val true := by omega
  have hAttract : (((nuclearFragment m ν false).electrons : ℝ) - q.val false) *
      (((nuclearFragment m ν true).electrons : ℝ) - q.val true) < 0 := by
    obtain ⟨a, b, ha, hb⟩ := hOpposite
    cases a <;> cases b
    · omega
    · exact mul_neg_of_pos_of_neg (sub_pos.mpr (by exact_mod_cast ha)) (sub_neg.mpr (by exact_mod_cast hb))
    · exact mul_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast hb)) (sub_pos.mpr (by exact_mod_cast ha))
    · omega
  have hAttract' : (((nuclearFragment m ν false).electrons : ℝ) - S.card) *
      (((nuclearFragment m ν true).electrons : ℝ) - (m.electrons - S.card : ℕ)) < 0 := by
    rwa [hS₂, hS₁]
  have hTotal : m.electrons ≤ ∑ b, (nuclearFragment m ν b).electrons :=
    (sum_nuclearFragment_electrons m ν).ge
  have hBind₁ : FragmentBindingCondition (nuclearFragment m ν false) (Z false) S.card := by
    rw [hS₁]
    exact fragmentGroundEnergy_occupied_binding_of_optimalAllocation (nuclearFragment m ν) Z hTotal q hMin false
  have hBind₂ : FragmentBindingCondition (nuclearFragment m ν true) (Z true) (m.electrons - S.card) := by
    rw [hS₂]
    exact fragmentGroundEnergy_occupied_binding_of_optimalAllocation (nuclearFragment m ν) Z hTotal q hMin true
  obtain ⟨L, hBind⟩ := exists_fragmentGroundEnergy_lt_ionicFragmentSum_on_separated_layouts
    m ν Z S hAttract' hBind₁ hBind₂
  refine ⟨max L 1, le_max_right _ _, fun Y c hSep hY => ?_⟩
  have h := hBind Y c (dist (c true) (c false)) ((le_max_left _ _).trans hSep) (dist_eq_norm _ _).symm hY
  rw [hS₂, hS₁, fragmentGroundEnergy_neutral] at h
  rw [← hMin, Fintype.sum_bool, add_comm]
  exact h

/-- Every pair of nonempty fixed fragments has an unrotated ray which
eventually lies strictly below the actual dissociation threshold. -/
theorem exists_groundEnergy_lt_fragmentThreshold_on_unrotated_ray
    (m : Molecule) (ν : Fin m.nuclei → Bool) (Z : ∀ b, Configuration (nuclearFragment m ν b))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei) :
    ∃ (e : {x : Spatial // ‖x‖ = 1}) (R : ℝ), 1 ≤ R ∧
      ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ), R ≤ r → c true - c false = r • e.val →
        (∀ b, nuclearFragmentConfiguration m Y ν b = translate (nuclearFragment m ν b) (c b) (Z b)) →
        groundEnergy m Y < fragmentThreshold (nuclearFragment m ν) Z m.electrons := by
  rcases strictNeutral_or_exists_optimalAllocation_oppositeCharges m ν Z with hNeutral | ⟨q, hMin, hOpposite⟩
  · obtain ⟨e, R, hR, hBind⟩ := exists_groundEnergy_lt_neutralFragmentSum_on_unrotated_ray m ν Z hNuc₁ hNuc₂ hNeutral
    have hThreshold : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Z a) (nuclearFragment m ν a).electrons) =
        fragmentThreshold (nuclearFragment m ν) Z m.electrons :=
      dissociationThreshold_eq_of_strict_allocation _ _ (neutralFragmentAllocation m ν) hNeutral
    exact ⟨e, R, hR, fun Y c r hr hSep hY => (hBind Y c r hr hSep hY).trans_eq hThreshold⟩
  · obtain ⟨R, hR, hBind⟩ := exists_groundEnergy_lt_fragmentThreshold_on_separated_ionic_layouts m ν Z q hMin hOpposite
    let e : {x : Spatial // ‖x‖ = 1} := ⟨dipoleDirectionAxis 0, norm_dipoleDirectionAxis 0⟩
    refine ⟨e, R, hR, fun Y c r hr hSep hY => hBind Y c (hr.trans_eq ?_) hY⟩
    have hrPos : 0 < r := zero_lt_one.trans_le (hR.trans hr)
    rw [dist_eq_norm, hSep, norm_smul, e.property, mul_one, Real.norm_eq_abs, abs_of_pos hrPos]

/-- All sufficiently distant shells admit a binding witness with the
given internal fragment shapes. -/
theorem exists_twoCluster_shell_binding_witness
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (base : Configuration m)
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei) (B : ℝ) :
    ∃ (W : Configuration m) (centres : Bool → Spatial),
      B ≤ dist (centres true) (centres false) ∧
      (∀ a, nuclearFragmentConfiguration m W ν a = translate (nuclearFragment m ν a) (centres a) (Q a)) ∧
      groundEnergy m W < fragmentThreshold (nuclearFragment m ν) Q m.electrons := by
  obtain ⟨L, _, F, _, hF⟩ := exists_twoClusterRelativeLayout m ν Q base
  obtain ⟨e, R, hR, hRay⟩ := exists_groundEnergy_lt_fragmentThreshold_on_unrotated_ray m ν Q hNuc₁ hNuc₂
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
  exact ⟨F y, centres, hrB.trans_eq hSep.symm, hLay, hRay (F y) centres r hrR hDiff hLay⟩

end Isomerization
