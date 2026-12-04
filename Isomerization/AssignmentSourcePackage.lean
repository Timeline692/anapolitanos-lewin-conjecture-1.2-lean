/-
  A single, separation-independent constant package for the *physical* dipole source
  of a fixed assignment of the electrons to two fixed nuclear fragments.

  The four inputs are the real objects of the library:

  * `exists_assignmentGroundProductSum_kineticResidual`
      (`Isomerization/AssignmentReferenceKinetic.lean:119`) — the graph-space lift `p` of the
      true translated reference vector `U = assignmentGroundProductSum σ c univ z u v` together
      with the true kinetic weak residual `b`, `‖b‖ ≤ (K * ‖U‖) * r⁻¹ ^ 4`.
  * `exists_assignmentPhysicalSixthMoment_productSum_uniform`
      (`Isomerization/AssignmentGroundMomentTranslation.lean:91`) — the uniform physical sixth
      moment bound `N`.
  * `norm_assignmentGroundProductSum_cutoff_cross_sub_sameDipole_le`
      (`Isomerization/AssignmentDipoleSourceBridge.lean:42`) — the real Coulomb cross interaction
      `V (T U)` of `ambientAssignmentCrossOperator` against the cutoff dipole source `T w`.
  * `exists_translatedDipoleCalibration`
      (`Isomerization/DipoleTranslationCalibration.lean:46`) — the translated dipole calibration
      that produces `w` on the unit coefficient sphere with `‖w‖ ≤ M`.

  The new content is that all of them are instantiated at *one* set of objects: the same `w`
  (the calibration source, which is the same `ae` representative as the one the cross estimate
  asks for, via `fragmentNuclearDipoleAt_eq_reference_of_translate` and
  `assignmentSplitCenters_eq`), and the same cutoff `T` (radius `8 * (r / 10) = 4r/5`, which is
  `R = 8 * ρ` for `ρ = r/10`, and also the `R` of the kinetic residual because `4r/5 ≥ (4/5) r`).

  The sixth-moment scale is the fixed shape radius
  `sourceScale = max (shapeRadius m ν Z₁ Z₂) (1/2)`, never `r / 10`: a scale proportional to `r`
  would make `N` grow like `r ^ 3` and destroy the constant `B` of the dipole error.
-/
import Isomerization.AssignmentReferenceKinetic
import Isomerization.AssignmentGroundMomentTranslation
import Isomerization.AssignmentDipoleSourceBridge
import Isomerization.DipoleTranslationCalibration
import Isomerization.FragmentShapeRadius
import Isomerization.SixthOrderAux

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-! ### Fixed dipole data and the fixed sixth-moment scale -/

/-- The nuclear dipole of a fixed fragment shape, measured in the fragment's own frame. -/
def fragmentShapeDipole (m : Molecule) (ν : Fin m.nuclei → Bool) (a : Bool)
    (Z : Configuration (nuclearFragment m ν a)) : Spatial :=
  ∑ j : Fin (nuclearFragment m ν a).nuclei, ((nuclearFragment m ν a).charge j : ℝ) • Z.val j

/-- The sixth-moment scale attached to the fixed shapes. It is `≥ 1 / 2`, so that the mass term
`B ^ 6 * ‖U‖ ^ 2` of `assignmentPhysicalSixthMoment` controls `‖U‖`, and it dominates the shape
radius, so that `dist_le_shapeRadius` supplies the nucleus bound. It does not see the centres or
the separation. -/
def sourceScale (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) : ℝ :=
  max (shapeRadius m ν Z₁ Z₂) (1 / 2)

theorem shapeRadius_le_sourceScale (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) :
    shapeRadius m ν Z₁ Z₂ ≤ sourceScale m ν Z₁ Z₂ :=
  le_max_left _ _

theorem half_le_sourceScale (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) :
    (1 / 2 : ℝ) ≤ sourceScale m ν Z₁ Z₂ :=
  le_max_right _ _

theorem sourceScale_pos (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) :
    0 < sourceScale m ν Z₁ Z₂ :=
  lt_of_lt_of_le (by norm_num) (half_le_sourceScale m ν Z₁ Z₂)

/-- Once the separation dominates the fixed shape scale, the scale is at most `r / 10`. -/
theorem sourceScale_le_tenth (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) {r : ℝ}
    (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) :
    sourceScale m ν Z₁ Z₂ ≤ r / 10 := by
  linarith

/-- Every nucleus of a translated fragment lies within the fixed shape scale of its own centre. -/
theorem dist_le_sourceScale (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (c : Bool → Spatial)
    (h₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁)
    (h₂ : nuclearFragmentConfiguration m Y ν true =
      translate (nuclearFragment m ν true) (c true) Z₂) :
    ∀ j, dist (Y.val j) (c (ν j)) ≤ sourceScale m ν Z₁ Z₂ :=
  fun j => (dist_le_shapeRadius m Y ν Z₁ Z₂ c h₁ h₂ j).trans
    (shapeRadius_le_sourceScale m ν Z₁ Z₂)

/-- The cutoff radius `4r / 5` of the milestone geometry is positive. -/
theorem cutoffRadius_pos (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) {r : ℝ}
    (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) :
    (0 : ℝ) < 8 * (r / 10) := by
  have hhalf : (1 / 2 : ℝ) ≤ sourceScale m ν Z₁ Z₂ := half_le_sourceScale m ν Z₁ Z₂
  linarith

/-! ### The cross operator only depends on its data -/

/-- The physical Coulomb cross operator does not depend on the three proof arguments that
witness its boundedness: all of them are propositions, and the operator is the multiplication
by `clusterSectorCrossPotential` in every case. -/
theorem ambientAssignmentCrossOperator_irrel (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    {R d : ℝ} (hd₁ hd₂ : 0 < d)
    (hsep₁ hsep₂ : Pairwise fun a b : Bool => 2 * R + d ≤ dist (c a) (c b))
    (hY₁ hY₂ : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) :
    ambientAssignmentCrossOperator m Y ν hd₁ c q hsep₁ hY₁ =
      ambientAssignmentCrossOperator m Y ν hd₂ c q hsep₂ hY₂ := by
  ext u s
  filter_upwards [ambientAssignmentCrossOperator_ae m Y ν hd₁ c q hsep₁ hY₁ u s,
    ambientAssignmentCrossOperator_ae m Y ν hd₂ c q hsep₂ hY₂ u s] with x h₁ h₂
  exact h₁.trans h₂.symm

/-! ### The constant package -/

set_option maxHeartbeats 1600000 in
/-- For one fixed assignment of the electron labels to the two fragments, fixed nuclear shapes
`Z₁, Z₂` and a fixed finite family `u, v` of fragment ground minimizers, there are constants
`A, B, N, M`, independent of the two centres `c` and of the separation `r`, such that for every
admissible geometry and every unit coefficient vector `z` one finds a single graph-space lift
`p` of the true reference vector `U`, a single kinetic weak residual `b`, and a single dipole
source `w` with

* `fullProductAmbientEmbedding S p = U` (so `p` lifts the true reference vector `U`),
* the *defining* weak identity of the real kinetic residual
  `fullDecoupledAtEnergyPair … w' (fullProductScaledGroundBallFormCutoff … p) = ⟪embedding w', b⟫`,
* `‖b‖ ≤ A * r⁻¹ ^ 4`,
* `‖V (T U) - ((r⁻¹ ^ 3) : ℂ) • T w‖ ≤ B * r⁻¹ ^ 4` for the real cross operator `V`,
* `‖T w‖ ≤ N` and `‖w‖ ≤ M`. -/
theorem exists_assignmentSourcePackage
    {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hocc₁ : (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν false).electrons)
    (hocc₂ : n - (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁
      (electronicRegionIndices (some ∘ σ) false).card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂
      (n - (electronicRegionIndices (some ∘ σ) false).card) (v i)) :
    ∃ A B N M : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ N ∧ 0 ≤ M ∧
      ∀ (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) {r d : ℝ},
        (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) → (hd : 0 < d) →
        (hsepD : Pairwise fun a b : Bool => 2 * (r / 10) + d ≤ dist (c a) (c b)) →
        ‖e‖ = 1 → c true - c false = r • e →
        (hY₁ : nuclearFragmentConfiguration m Y ν false =
          translate (nuclearFragment m ν false) (c false) Z₁) →
        (hY₂ : nuclearFragmentConfiguration m Y ν true =
          translate (nuclearFragment m ν true) (c true) Z₂) →
        ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
        let S := electronicRegionIndices (some ∘ σ) false
        let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
        let T := ambientScaledProductBallCutoff (fun i => c (σ i)) (8 * (r / 10))
        let E := fullProductGroundEnergy (nuclearFragment m ν false)
          (translate (nuclearFragment m ν false) (c false) Z₁)
          (nuclearFragment m ν true) (translate (nuclearFragment m ν true) (c true) Z₂) S
        let V := ambientAssignmentCrossOperator m Y ν hd c (clusterAssignmentAllocation σ)
          hsepD (fun j => (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans
            (sourceScale_le_tenth m ν Z₁ Z₂ hr))
        ∃ p : fullProductFormDomain S, ∃ b w : FermionAmbientL2 n,
          fullProductAmbientEmbedding S p = U ∧
          (∀ w' : fullProductFormDomain S,
            fullDecoupledAtEnergyPair (nuclearFragment m ν false)
                (translate (nuclearFragment m ν false) (c false) Z₁)
                (nuclearFragment m ν true)
                (translate (nuclearFragment m ν true) (c true) Z₂) S E w'
                ((fullProductScaledGroundBallFormCutoff S (c false) (c true)
                  (cutoffRadius_pos m ν Z₁ Z₂ hr)) p) =
              ⟪fullProductAmbientEmbedding S w', b⟫_ℂ) ∧
          ‖b‖ ≤ A * r⁻¹ ^ 4 ∧
          ‖V (T U) - (((r⁻¹ ^ 3 : ℝ)) : ℂ) • T w‖ ≤ B * r⁻¹ ^ 4 ∧
          ‖T w‖ ≤ N ∧ ‖w‖ ≤ M := by
  classical
  have hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤
      (nuclearFragment m ν false).electrons := hocc₁.le
  have hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤
      (nuclearFragment m ν true).electrons := hocc₂.le
  have hn : 0 < n := by
    have h := Finset.card_le_univ (electronicRegionIndices (some ∘ σ) false)
    simp only [Fintype.card_fin] at h
    omega
  -- The kinetic weak residual of the true reference vector.
  obtain ⟨K, hK, hKin⟩ := exists_assignmentGroundProductSum_kineticResidual σ Finset.univ
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ u v hn₁ hZ₁ hn₂ hZ₂
    (fun i _ => hu i) (fun i _ => hv i)
  -- The uniform sixth moment at the fixed shape scale, and at the unit scale.
  obtain ⟨N₀, hN₀, hMom⟩ := exists_assignmentPhysicalSixthMoment_productSum_uniform
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ (sourceScale m ν Z₁ Z₂)
    u v hn hn₁ hn₂ hZ₁ hZ₂ hu hv
  obtain ⟨N₁, hN₁, hMomOne⟩ := exists_assignmentPhysicalSixthMoment_productSum_uniform
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ 1
    u v hn hn₁ hn₂ hZ₁ hZ₂ hu hv
  -- The translated dipole calibration at the two fixed shape dipoles.
  obtain ⟨Acal, Mcal, gcal, Bcal, Dcal, Lcal, hcal⟩ := exists_translatedDipoleCalibration
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂
    (electronicRegionIndices (some ∘ σ) false) hn₁ hn₂ hZ₁ hZ₂
    (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v hu hv
  refine ⟨K * N₁,
    128 * ((nuclearFragment m ν false).electrons : ℝ) *
      ((nuclearFragment m ν true).electrons : ℝ) * N₀,
    Mcal, Mcal, by positivity, by positivity, hcal.M_nonneg, hcal.M_nonneg, ?_⟩
  intro c Y e r d hr hd hsepD he hsep hY₁ hY₂ z hz
  dsimp only
  let U : FermionAmbientL2 n := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
  have hsr : 0 < sourceScale m ν Z₁ Z₂ := sourceScale_pos m ν Z₁ Z₂
  have hhalf : (1 / 2 : ℝ) ≤ sourceScale m ν Z₁ Z₂ := half_le_sourceScale m ν Z₁ Z₂
  have hr5 : (5 : ℝ) ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hρ : 0 < r / 10 := by linarith
  have hnear : r / 10 ≤ r / 10 := le_rfl
  have hBρ : sourceScale m ν Z₁ Z₂ ≤ r / 10 := sourceScale_le_tenth m ν Z₁ Z₂ hr
  -- The ambient norm of the true reference vector, uniformly in the centres.
  have hUle : ‖U‖ ≤ N₁ :=
    norm_le_of_sqrt_assignmentPhysicalSixthMoment_le hn c U (hMomOne c z hz.le)
  -- The kinetic weak residual of `U`.
  have hRpos : (0 : ℝ) < 8 * (r / 10) := by linarith
  have hR4 : (4 : ℝ) ≤ 8 * (r / 10) := by linarith
  -- The milestone identity `8 * (r / 10) = 4r / 5`: the same radius is used by the
  -- kinetic residual (`R`) and by the cutoff of the dipole bridge (`8 * ρ`, `ρ = r / 10`).
  have hR_eq : 8 * (r / 10) = (4 / 5 : ℝ) * r := by ring
  have hR45 : (4 / 5 : ℝ) * r ≤ 8 * (r / 10) := hR_eq.symm.le
  obtain ⟨p, b, hp, hb, hweak⟩ := hKin c (fun i => z i) hr0 hRpos hR4 hR45
  have hb' : ‖b‖ ≤ (K * ‖U‖) * r⁻¹ ^ 4 := hb
  -- The one dipole source: the calibration source at the two fixed shape dipoles.
  have hdip₁ : fragmentNuclearDipoleAt m Y ν false (c false) =
      fragmentShapeDipole m ν false Z₁ :=
    fragmentNuclearDipoleAt_eq_reference_of_translate m Y ν false Z₁ (c false) hY₁
  have hdip₂ : fragmentNuclearDipoleAt m Y ν true (c true) =
      fragmentShapeDipole m ν true Z₂ :=
    fragmentNuclearDipoleAt_eq_reference_of_translate m Y ν true Z₂ (c true) hY₂
  obtain ⟨w, hw, hwM, -⟩ := hcal.source
    (fun i => if i ∈ electronicRegionIndices (some ∘ σ) false then c false else c true)
    e he.le z hz
  have hw' : ∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
      groundDipoleSourceSpinor (electronicRegionIndices (some ∘ σ) false)
        (fun i => if i ∈ electronicRegionIndices (some ∘ σ) false then c false else c true) e
        (fragmentNuclearDipoleAt m Y ν false (c false))
        (fragmentNuclearDipoleAt m Y ν true (c true)) Finset.univ (fun i => z i) u v s := by
    intro s
    simpa only [hdip₁, hdip₂] using hw s
  have hneutral : ∀ a : Bool,
      (clusterAssignmentAllocation σ).val a = (nuclearFragment m ν a).electrons := by
    intro a
    cases a with
    | false => exact (electronicRegionIndices_some_comp_card σ false).symm.trans hocc₁
    | true =>
        have hc : (electronicRegionIndices (some ∘ σ) true).card =
            n - (electronicRegionIndices (some ∘ σ) false).card := by
          rw [electronicRegionIndices_bool_true_eq_compl, clusterComplementCard]
        exact (electronicRegionIndices_some_comp_card σ true).symm.trans (hc.trans hocc₂)
  -- The uniform Coulomb-versus-dipole bound on the real cross interaction.
  obtain ⟨hTw, hcross⟩ :=
    norm_assignmentGroundProductSum_cutoff_cross_sub_sameDipole_le (B := sourceScale m ν Z₁ Z₂)
      (ρ := r / 10) (M := Mcal) (N := N₀)
      m Y ν Z₁ Z₂ hn c (clusterAssignmentAllocation σ) hneutral
      hρ hr0 hnear hBρ hd e he hsep hsepD
      (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂) σ rfl Finset.univ (fun i => z i) u v
      hn₁ hn₂ (fun i _ => hu i) (fun i _ => hv i) w hwM hw'
      (hMom c z hz.le)
  refine ⟨p, b, w, hp, hweak, ?_, hcross, hTw, hwM⟩
  calc ‖b‖ ≤ (K * ‖U‖) * r⁻¹ ^ 4 := hb'
    _ ≤ (K * N₁) * r⁻¹ ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUle hK) (by positivity)

/-! ### Discharging the two geometric side conditions of the milestone geometry

The two remaining hypotheses of `exists_assignmentSourcePackage` are the positivity of the
cutoff half-separation `d` and the pairwise separation `2ρ + d ≤ dist`. In the milestone
geometry `ρ = r / 10` and `d = r / 2` both follow from the single hypothesis
`10 * sourceScale ≤ r`, the unit separation direction and `c true - c false = r • e`.
They are stated as named functions so that the statement and the proof of the clean version
below mention literally the same terms. -/

theorem half_pos_of_sourceScale_le (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) {r : ℝ}
    (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) :
    (0 : ℝ) < r / 2 := by
  have hhalf : (1 / 2 : ℝ) ≤ sourceScale m ν Z₁ Z₂ := half_le_sourceScale m ν Z₁ Z₂
  linarith

theorem pairwise_separation_of_sourceScale_le (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true)) (c : Bool → Spatial) (e : Spatial) {r : ℝ}
    (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) (he : ‖e‖ = 1)
    (hsep : c true - c false = r • e) :
    Pairwise fun a b : Bool => 2 * (r / 10) + r / 2 ≤ dist (c a) (c b) := by
  have hhalf : (1 / 2 : ℝ) ≤ sourceScale m ν Z₁ Z₂ := half_le_sourceScale m ν Z₁ Z₂
  have hr5 : (5 : ℝ) ≤ r := by linarith
  have hdsep : dist (c true) (c false) = r := by
    rw [dist_eq_norm, hsep, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), he,
      mul_one]
  have hrev : dist (c false) (c true) = r := by rw [dist_comm]; exact hdsep
  intro a b hab
  cases a with
  | false =>
      cases b with
      | false => exact absurd rfl hab
      | true => rw [hrev]; linarith
  | true =>
      cases b with
      | false => rw [hdsep]; linarith
      | true => exact absurd rfl hab

set_option maxHeartbeats 1600000 in
/-- The same constant package with **no** proof-bearing side conditions left: for fixed shapes,
fixed assignment and fixed family of fragment ground minimizers the constants already control
every admissible milestone geometry `ρ = r / 10`, `d = r / 2` and every unit coefficient vector,
with one single dipole source `w` and one single cutoff `T` of radius `4r / 5`. -/
theorem exists_assignmentSourcePackage_geometric
    {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hocc₁ : (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν false).electrons)
    (hocc₂ : n - (electronicRegionIndices (some ∘ σ) false).card =
      (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁
      (electronicRegionIndices (some ∘ σ) false).card (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂
      (n - (electronicRegionIndices (some ∘ σ) false).card) (v i)) :
    ∃ A B N M : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ N ∧ 0 ≤ M ∧
      ∀ (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ),
        (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) →
        (he : ‖e‖ = 1) → (hsep : c true - c false = r • e) →
        (hY₁ : nuclearFragmentConfiguration m Y ν false =
          translate (nuclearFragment m ν false) (c false) Z₁) →
        (hY₂ : nuclearFragmentConfiguration m Y ν true =
          translate (nuclearFragment m ν true) (c true) Z₂) →
        ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
        let S := electronicRegionIndices (some ∘ σ) false
        let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
        let T := ambientScaledProductBallCutoff (fun i => c (σ i)) (8 * (r / 10))
        let E := fullProductGroundEnergy (nuclearFragment m ν false)
          (translate (nuclearFragment m ν false) (c false) Z₁)
          (nuclearFragment m ν true) (translate (nuclearFragment m ν true) (c true) Z₂) S
        let V := ambientAssignmentCrossOperator m Y ν
          (half_pos_of_sourceScale_le m ν Z₁ Z₂ hr) c (clusterAssignmentAllocation σ)
          (pairwise_separation_of_sourceScale_le m ν Z₁ Z₂ c e hr he hsep)
          (fun j => (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans
            (sourceScale_le_tenth m ν Z₁ Z₂ hr))
        ∃ p : fullProductFormDomain S, ∃ b w : FermionAmbientL2 n,
          fullProductAmbientEmbedding S p = U ∧
          (∀ w' : fullProductFormDomain S,
            fullDecoupledAtEnergyPair (nuclearFragment m ν false)
                (translate (nuclearFragment m ν false) (c false) Z₁)
                (nuclearFragment m ν true)
                (translate (nuclearFragment m ν true) (c true) Z₂) S E w'
                ((fullProductScaledGroundBallFormCutoff S (c false) (c true)
                  (cutoffRadius_pos m ν Z₁ Z₂ hr)) p) =
              ⟪fullProductAmbientEmbedding S w', b⟫_ℂ) ∧
          ‖b‖ ≤ A * r⁻¹ ^ 4 ∧
          ‖V (T U) - (((r⁻¹ ^ 3 : ℝ)) : ℂ) • T w‖ ≤ B * r⁻¹ ^ 4 ∧
          ‖T w‖ ≤ N ∧ ‖w‖ ≤ M := by
  obtain ⟨A, B, N, M, hA, hB, hN, hM, hfun⟩ :=
    exists_assignmentSourcePackage m ν Z₁ Z₂ σ hn₁ hn₂ hocc₁ hocc₂ u v hu hv
  exact ⟨A, B, N, M, hA, hB, hN, hM, fun c Y e r hr he hsep hY₁ hY₂ z hz =>
    hfun c Y e (d := r / 2) hr (half_pos_of_sourceScale_le m ν Z₁ Z₂ hr)
      (pairwise_separation_of_sourceScale_le m ν Z₁ Z₂ c e hr he hsep) he hsep hY₁ hY₂ z hz⟩

end Isomerization
