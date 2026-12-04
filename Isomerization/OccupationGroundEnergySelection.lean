import Isomerization.LowBlockSixthOrder
import Isomerization.MoleculeGroundEnergyBridge
import Isomerization.OptimalOccupationRigidInverse
import Isomerization.RigidOccupationEnergy

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The canonical allocation gives each fragment its own nuclear charge in
electrons. -/
def neutralFragmentAllocation (m : Molecule) (ν : Fin m.nuclei → ι) :
    ElectronAllocation ι m.electrons :=
  ⟨fun a => (nuclearFragment m ν a).electrons, sum_nuclearFragment_electrons m ν⟩

/-- A strict minimum in the finite allocation landscape attains the
dissociation threshold. -/
theorem dissociationThreshold_eq_of_strict_allocation (e : ι → ℕ → ℝ) (n : ℕ)
    (q : ElectronAllocation ι n)
    (hStrict : ∀ p : ElectronAllocation ι n, p ≠ q →
      (∑ a, e a (q.val a)) < ∑ a, e a (p.val a)) :
    (∑ a, e a (q.val a)) = dissociationThreshold e n := by
  obtain ⟨p, hp⟩ := dissociationThreshold_attained e n
  by_cases h : p = q
  · exact h ▸ hp
  · exact ((not_lt_of_ge (dissociationThreshold_le_allocation e n q)) (hp ▸ hStrict p h)).elim

omit [Nonempty ι] in
/-- The isolated allocation energies are unchanged by independent rigid motions. -/
theorem clusterOccupationThreshold_rigid
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (U : ι → Spatial ≃ₗᵢ[ℝ] Spatial) (c : ι → Spatial)
    (hY : ∀ a, nuclearFragmentConfiguration m Y ν a =
      translate (nuclearFragment m ν a) (c a) (rotateConfiguration (nuclearFragment m ν a) (U a) (Q a)))
    {n : ℕ} (q : ElectronAllocation ι n) :
    clusterOccupationThreshold m Y ν q =
      ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a) := by
  rw [clusterOccupationThreshold_translate m Y ν _ c hY q]
  simp only [fragmentGroundEnergy_rotate]

/-- A strictly minimizing isolated allocation is the unique minimizing
Dirichlet sector once the fragments are far enough apart. The separation and
the positive energy margin are uniform over rigid motions of the fragments. -/
theorem exists_rigid_clusterOccupation_selection
    (m : Molecule) (ν : Fin m.nuclei → ι) {n : ℕ} (q : ElectronAllocation ι n)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hStrict : ∀ p : ElectronAllocation ι n, p ≠ q →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ g R₀ : ℝ, 0 < g ∧ 0 < R₀ ∧
      ∀ (Y : Configuration m) (U : ι → Spatial ≃ₗᵢ[ℝ] Spatial) (c : ι → Spatial),
        (∀ a, nuclearFragmentConfiguration m Y ν a =
          translate (nuclearFragment m ν a) (c a) (rotateConfiguration (nuclearFragment m ν a) (U a) (Q a))) →
        ∀ R ≥ R₀, (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
        closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) =
          closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) R c) ∧
        (∃ w ∈ closedDirichletFormDomain (clusterOccupationSector R c q),
          closedMass w = 1 ∧ closedFragmentEnergyForm m Y n w =
            closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) R c)) ∧
        ∀ p : ElectronAllocation ι n, p ≠ q →
          closedDirichletGroundEnergy m Y (clusterOccupationSector R c q) + g ≤
            closedDirichletGroundEnergy m Y (clusterOccupationSector R c p) := by
  let e (a : ι) (k : ℕ) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) k
  let E (p : ElectronAllocation ι n) := ∑ a, e a (p.val a)
  let T := dissociationThreshold e n
  have hmin : E q = T := by
    exact dissociationThreshold_eq_of_strict_allocation e n q hStrict
  obtain ⟨g, hg, hGap⟩ := exists_positive_allocation_gap e n
  obtain ⟨R₀, hR₀, hNear⟩ := clusterOccupation_dirichlet_energy_near_isolated_rigid_uniform
    m ν n Q (show 0 < g / 3 by positivity)
  refine ⟨g / 3, R₀, by positivity, hR₀, fun Y U c hY R hR hSep => ?_⟩
  have hBounds (p : ElectronAllocation ι n) :=
    (hNear Y U c hY R hR hSep p).2
  simp only [clusterOccupationThreshold_rigid m Y ν Q U c hY] at hBounds
  let D (p : ElectronAllocation ι n) := closedDirichletGroundEnergy m Y (clusterOccupationSector R c p)
  have hMargin (p : ElectronAllocation ι n) (hp : p ≠ q) : D q + g / 3 ≤ D p := by
    have hGood : D q - E q ≤ g / 3 := (abs_le.mp (hBounds q)).2
    have hOther : -(g / 3) ≤ D p - E p := (abs_le.mp (hBounds p)).1
    have hStrict' : T < E p := hmin ▸ hStrict p hp
    have hLarge : E q + g ≤ E p := hmin.symm ▸ hGap p hStrict'
    linarith only [hGood, hOther, hLarge]
  have hSub : clusterOccupationSector R c q ⊆ multiClusterInteriorRegion (n := n) R c := by
    rw [← iUnion_clusterOccupationSector R c]
    exact subset_iUnion (clusterOccupationSector R c) q
  have hActive := (hNear Y U c hY R hR hSep q).1
  have hTrials : (dirichletTrialEnergies m Y (multiClusterInteriorRegion (n := n) R c)).Nonempty := by
    obtain ⟨_, u, ⟨hu, hm⟩, rfl⟩ := hActive
    exact ⟨_, u, ⟨closedDirichletFormDomain_mono hSub hu, hm⟩, rfl⟩
  have hSepTwo : Pairwise fun a b => 2 * R < dist (c a) (c b) := by
    intro a b hab
    have hPos := hR₀.trans_le hR
    linarith only [hPos, hSep hab]
  obtain ⟨p, w, hw, hm, he, heq⟩ := exists_clusterOccupation_groundMinimizer m Y R c hSepTwo hTrials
  have hpq : p = q := by
    by_contra hpq
    have hOrder : D p ≤ D q :=
      heq.le.trans (closedDirichletGroundEnergy_le_of_subset m Y hSub hActive)
    linarith only [hg, hOrder, hMargin p hpq]
  subst p
  exact ⟨heq, ⟨w, hw, hm, he⟩, hMargin⟩

/-- At center separation at least `r`, the actual neutral molecule's spectral
bottom agrees exponentially well with the strictly preferred Dirichlet
occupation bottom at radius `r / 10`. -/
theorem groundEnergy_sub_rigid_clusterOccupation_le_exp
    (m : Molecule) (ν : Fin m.nuclei → ι) (hZ : 0 < m.electrons)
    (q : ElectronAllocation ι m.electrons) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hStrict : ∀ p : ElectronAllocation ι m.electrons, p ≠ q →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ a C r₀ : ℝ, 0 < a ∧ 0 ≤ C ∧ 1 ≤ r₀ ∧
      ∀ (Y : Configuration m) (U : ι → Spatial ≃ₗᵢ[ℝ] Spatial) (c : ι → Spatial),
        (∀ i, nuclearFragmentConfiguration m Y ν i =
          translate (nuclearFragment m ν i) (c i) (rotateConfiguration (nuclearFragment m ν i) (U i) (Q i))) →
        ∀ r ≥ r₀, (Pairwise fun i j => r ≤ dist (c i) (c j)) →
        |groundEnergy m Y - closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c q)| ≤
          C * Real.exp (-(a * r)) / r ^ 2 := by
  obtain ⟨_, R₁, _, _, hSelect⟩ := exists_rigid_clusterOccupation_selection m ν q Q hStrict
  obtain ⟨K, hK, hQ, hRot⟩ := exists_compact_rigidFragmentShapeFamily (nuclearFragment m ν) Q
  obtain ⟨a, L, R₂, C, ha, _, _, hC, hExp⟩ :=
    groundEnergy_sub_closedDirichlet_le_exp m ν hZ hK ⟨Q, hQ⟩
  let r₀ := max 1 (max L (max (10 * R₁) (40 * R₂)))
  refine ⟨a / 20, 1600 * C, r₀, by positivity, by positivity, le_max_left _ _,
    fun Y U c hY r hr hSep => ?_⟩
  have hrOne : 1 ≤ r := (le_max_left 1 _).trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le hrOne
  have hRest : max L (max (10 * R₁) (40 * R₂)) ≤ r := (le_max_right 1 _).trans hr
  have hL : L ≤ r := (le_max_left _ _).trans hRest
  have hRad : max (10 * R₁) (40 * R₂) ≤ r := (le_max_right _ _).trans hRest
  have hR₁ : R₁ ≤ r / 10 := by linarith only [(le_max_left (10 * R₁) _).trans hRad]
  have hR₂ : R₂ ≤ r / 40 := by linarith only [(le_max_right _ (40 * R₂)).trans hRad]
  have hFour : Pairwise fun i j => 4 * (r / 10) ≤ dist (c i) (c j) :=
    fun _ _ hij => (show 4 * (r / 10) ≤ r by linarith only [hrPos]).trans (hSep hij)
  rw [(hSelect Y U c hY (r / 10) hR₁ hFour).1]
  have h := hExp _ (hRot U) Y c hY (fun _ _ hij => hL.trans (hSep hij)) (r / 40) hR₂
  have hRadius : 4 * (r / 40) = r / 10 := by ring
  have hExponent : -2 * a * (r / 40) = -(a / 20 * r) := by ring
  rw [hRadius, hExponent] at h
  refine h.trans_eq ?_
  rw [div_pow]
  ring

/-- The passage from the selected Dirichlet sector to the full ground energy
preserves a sixth-order expansion with an inverse-seventh-order remainder. -/
theorem groundEnergy_sub_rigid_clusterOccupation_le_inv_seventh
    (m : Molecule) (ν : Fin m.nuclei → ι) (hZ : 0 < m.electrons)
    (q : ElectronAllocation ι m.electrons) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hStrict : ∀ p : ElectronAllocation ι m.electrons, p ≠ q →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ C r₀ : ℝ, 0 ≤ C ∧ 1 ≤ r₀ ∧
      ∀ (Y : Configuration m) (U : ι → Spatial ≃ₗᵢ[ℝ] Spatial) (c : ι → Spatial),
        (∀ i, nuclearFragmentConfiguration m Y ν i =
          translate (nuclearFragment m ν i) (c i) (rotateConfiguration (nuclearFragment m ν i) (U i) (Q i))) →
        ∀ r ≥ r₀, (Pairwise fun i j => r ≤ dist (c i) (c j)) →
        |groundEnergy m Y - closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c q)| ≤
          C * r⁻¹ ^ 7 := by
  obtain ⟨a, C, r₀, ha, hC, hr₀, hExp⟩ := groundEnergy_sub_rigid_clusterOccupation_le_exp m ν hZ q Q hStrict
  refine ⟨C * 5040 / a ^ 7, r₀, by positivity, hr₀, fun Y U c hY r hr hSep => ?_⟩
  have hrOne : 1 ≤ r := hr₀.trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le hrOne
  calc
    _ ≤ C * Real.exp (-(a * r)) / r ^ 2 := hExp Y U c hY r hr hSep
    _ ≤ C * Real.exp (-(a * r)) := by
      apply div_le_self (by positivity)
      exact one_le_pow₀ hrOne
    _ ≤ C * (5040 / (a * r) ^ 7) := mul_le_mul_of_nonneg_left (exp_neg_le_inv_seventh ha hrPos) hC
    _ = _ := by rw [mul_pow, inv_pow]; ring

set_option maxHeartbeats 1200000 in
/-- For a strictly neutral dissociation, the same positive product gap controls
all independent rigid motions of the two fixed fragments. Their neutral
Dirichlet sector realizes the entire localized bottom, which approximates
the actual molecular ground energy to inverse seventh order. -/
theorem exists_strictNeutralOccupation_rigid_groundEnergy_control
    (m : Molecule) (ν : Fin m.nuclei → Bool) (hZ : 0 < m.electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (σ : Fin m.electrons → Bool) (S : Finset (Fin m.electrons))
    (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hNeutral : ∀ a, (clusterAssignmentAllocation σ).val a = (nuclearFragment m ν a).electrons)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ g C r₀ : ℝ, 0 < g ∧ 0 ≤ C ∧ 1 ≤ r₀ ∧
      ∀ (Y : Configuration m) (U : Bool → Spatial ≃ₗᵢ[ℝ] Spatial) (c : Bool → Spatial),
        (∀ a, nuclearFragmentConfiguration m Y ν a =
          translate (nuclearFragment m ν a) (c a) (rotateConfiguration (nuclearFragment m ν a) (U a) (Q a))) →
        (∃ (hb₁Y : FragmentBindingCondition (nuclearFragment m ν false)
            (nuclearFragmentConfiguration m Y ν false) S.card)
          (hb₂Y : FragmentBindingCondition (nuclearFragment m ν true)
            (nuclearFragmentConfiguration m Y ν true) (m.electrons - S.card)),
          ClosedBoundOccupationProductGapAt m Y ν σ S hb₁Y hb₂Y g) ∧
        ∀ r ≥ r₀, (Pairwise fun i j => r ≤ dist (c i) (c j)) →
          let sector := clusterOccupationSector (r / 10) c (clusterAssignmentAllocation σ)
          closedDirichletGroundEnergy m Y sector =
            closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := m.electrons) (r / 10) c) ∧
          |groundEnergy m Y - closedDirichletGroundEnergy m Y sector| ≤ C * r⁻¹ ^ 7 := by
  let q := neutralFragmentAllocation m ν
  have hσ : clusterAssignmentAllocation σ = q := Subtype.ext (funext hNeutral)
  have hmin : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons :=
    dissociationThreshold_eq_of_strict_allocation _ _ q hStrict
  obtain ⟨hb₁, hb₂⟩ := fragmentBindingCondition_twoFragment_optimalAllocation m ν Q le_rfl q hmin σ hσ S hS
  obtain ⟨g, hg, hGap⟩ := exists_closedBoundOccupationProductGap_rigid_uniform m ν σ S hS Q hb₁ hb₂
  obtain ⟨_, R, _, _, hSelect⟩ := exists_rigid_clusterOccupation_selection m ν q Q hStrict
  obtain ⟨C, r₁, hC, hr₁, hApprox⟩ :=
    groundEnergy_sub_rigid_clusterOccupation_le_inv_seventh m ν hZ q Q hStrict
  refine ⟨g, C, max r₁ (10 * R), hg, hC, hr₁.trans (le_max_left _ _), fun Y U c hY => ?_⟩
  refine ⟨hGap Y U c hY, fun r hr hSep => ?_⟩
  have hr' : r₁ ≤ r := (le_max_left _ _).trans hr
  have hrPos : 0 < r := zero_lt_one.trans_le (hr₁.trans hr')
  have hR : R ≤ r / 10 := by linarith only [(le_max_right r₁ (10 * R)).trans hr]
  have hFour : Pairwise fun i j => 4 * (r / 10) ≤ dist (c i) (c j) :=
    fun _ _ hij => (show 4 * (r / 10) ≤ r by linarith only [hrPos]).trans (hSep hij)
  simpa only [hσ] using
    ⟨(hSelect Y U c hY (r / 10) hR hFour).1, hApprox Y U c hY r hr' hSep⟩

end Isomerization
