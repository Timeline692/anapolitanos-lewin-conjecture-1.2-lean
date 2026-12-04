import Isomerization.GroundFragmentTranslationOccupiedAxisFamily
import Isomerization.FragmentTranslationAxisSupportSelection
import Isomerization.PhysicalGroundLabelledForceOverlap
import Isomerization.PhysicalOccupiedRadialLimit

open Filter Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

private structure OccupiedRadialTrialData (m : Molecule) (ι : Type*) (G : ℝ) where
  centres : ι → Spatial
  labels : Fin m.electrons → ι
  shifts : Finset (Positions m.electrons)
  shifts_nonempty : shifts.Nonempty
  shifts_card_le : shifts.card ≤ 4
  signs : Positions m.electrons → ℝ
  signs_bound : ∀ x, |signs x| ≤ 1
  ground : sobolevGraphClosure m.electrons
  ground_bound : ‖ground‖ ≤ G

/-- At a closest occupied pair, the actual ground-state jet provides the
finite differences and uniformly bounded graph witnesses required for
a contacting negative unit line. The inner radius can be chosen above
an arbitrary prescribed floor. -/
theorem uniform_ground_fragmentTranslation_negative_unit_support_of_large_occupation
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    (Lmin : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L R γ : ℝ, 1 ≤ L ∧ Lmin ≤ L ∧ 2 * L < R ∧ 1 ≤ R ∧ 0 < γ ∧
      ∀ r ≥ R, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ {a b : ι}, a ≠ b → dist (c a) (c b) = r → (∃ i, ν i = a) → (∃ j, ν j = b) →
      ∀ (u : sobolevGraphClosure m.electrons), IsClosedFragmentGroundMinimizer m Y m.electrons u →
      δ ≤ closedMassOn (labelledOccupiedRegion L c a b) u →
      ∃ (v : FragmentDisplacements ι) (g : ℝ → ℝ), ‖v‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧
        g 0 = groundEnergy m Y ∧ iteratedDeriv 2 g 0 ≤ -(γ / r ^ 8) ∧
        ∀ᶠ t : ℝ in 𝓝 0, ∃ Z : Configuration m, groundEnergy m Z ≤ g t ∧
          ∀ i, Z.val i = Y.val i + fragmentBlockDisplacement (t • v) (ν i) := by
  obtain ⟨L, R₀, ℓ, G, hL, hLmin, hR₀, hℓ, hℓ₁, hG, hOverlap⟩ :=
    uniform_ground_occupied_physical_force_overlap_on_compact_of_radius_lower_bound m ν hn le_rfl hK hne Lmin hδ
  obtain ⟨H, hH, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let N := (Fintype.card (ι × Fin 3) : ℝ)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := ι × Fin 3)
  let p := δ / (2 * (Fintype.card ι : ℝ) ^ m.electrons)
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hp : 0 < p := by dsimp [p]; positivity
  let β := p / 2 * ℓ ^ 2
  have hβ : 0 < β := by dsimp [β]; positivity
  let I := OccupiedRadialTrialData m ι G
  let Ω (j : I) := labelledForceRigidSupport (n := m.electrons) L j.centres
  let ce (j : I) := j.centres ∘ j.labels
  have hSupp (j : I) (q : Equiv.Perm (Fin m.electrons)) (x : Positions m.electrons)
      (hx : labelledPhysicalOverlapCutoff L (ce j) (x ∘ q) ≠ 0) : x ∈ Ω j :=
    labelledPhysicalOverlapCutoff_permuted_support hL₀ j.centres j.labels q x hx
  obtain ⟨C, R₁, γ, hC, hR₁, hγ, hAxes⟩ :=
    exists_ground_negative_axis_supports_of_labelled_radial_overlap_family (I := I)
      m ν hn hK hne hL₀ hG hβ Ω (fun j => j.shifts) (fun j => j.shifts_nonempty)
      4 (fun j => j.shifts_card_le) (fun j => j.signs) (fun j => j.signs_bound)
      ce hSupp (fun j => j.ground) (fun j => j.ground_bound)
  let R := max R₁ (max R₀ (100 * (H + 4 * L + 3 * ℓ + 1)))
  have hR₁' : R₁ ≤ R := le_max_left _ _
  have hR₀' : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR : 1 ≤ R := hR₁.trans hR₁'
  have hLR : 2 * L < R := lt_of_lt_of_le (by linarith only [hL, hR₀]) hR₀'
  have hScale : 100 * (H + 4 * L + 3 * ℓ + 1) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L, R, γ / N, hL, hLmin, hLR, hR, by positivity, ?_⟩
  intro r hr Q hQ Y c hShape hSep a b hab hClosest ha hb u hu hOcc
  have hr₁ : 1 ≤ r := hR.trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hGeo := hScale.trans hr
  have hSm : 4 * L + 3 * ℓ ≤ r / 100 := by linarith only [hGeo, hH]
  have hSe : H + 2 * L + 2 * ℓ ≤ r / 100 := by linarith only [hGeo, hL, hℓ]
  have hNuc (i : Fin m.nuclei) : dist (Y.val i) (c (ν i)) ≤ H :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hRadius Q hQ) hShape i)
  let e := r⁻¹ • (c a - c b)
  have he : ‖e‖ = 1 := by
    have hnrm := (dist_eq_norm (c a) (c b)).symm.trans hClosest
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀, hnrm, inv_mul_cancel₀ hr₀.ne']
  have hce : c a - c b = r • e := (smul_inv_smul₀ hr₀.ne' _).symm
  obtain ⟨huG, hData⟩ := hOverlap Q hQ Y c hShape
    (fun j k hjk => (hR₀'.trans hr).trans (hSep j k hjk)) u a b hu
  obtain ⟨η, hOccLabel, hs, hmixed⟩ := hData hOcc
  obtain ⟨q, v, T, hT, σ, hv, hCard, hSigns, hCancel, hRadial⟩ :=
    exists_physical_occupied_radial_limit m Y ν η hr₁ hL₀ hℓ hℓ₁ hH hp c a b hab e he hce
      hSep hSm hSe ha hb hNuc hOccLabel u hs hmixed
  let j : I := ⟨c, η, T, hT, hCard, σ, hSigns, u, huG⟩
  have hRigid (x : Positions m.electrons) (hx : x ∈ Ω j) (i : Fin m.electrons) :
      ∃ k, dist (x i) (c k) < r / 8 := by
    obtain ⟨k, hNear⟩ := hx i
    exact ⟨k, hNear.trans_lt (by linarith only [hGeo, hH, hL, hℓ])⟩
  obtain ⟨F, hF, hSum⟩ := hAxes r (hR₁'.trans hr) Q hQ Y c hShape hSep j q v hv
    (isClosed_labelledForceRigidSupport L c) hu hRigid hCancel hRadial
  exact exists_unit_fragmentTranslation_support_of_axis_sum m Y ν hr₀ hC F hF hSum

end Isomerization
