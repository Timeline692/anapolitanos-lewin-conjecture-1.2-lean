import Isomerization.AssignmentSourcePackage

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-! ### The assignment source package at a *given* dipole source

`exists_assignmentSourcePackage_geometric` produces its dipole source `w` itself.
The high block (`HighBlockBundleC`) produces a `w` of its own: the calibration
source, whose almost-everywhere identity with the physical dipole spinor is part
of the bundle's conclusion.

This file removes the need to identify the two witnesses afterwards. It states
the source package **at an externally supplied `w`**, requiring only

* the almost-everywhere identity of `w` with the physical dipole spinor, and
* `‖w‖ ≤ M`,

and it keeps both identities of the package visible in the conclusion:

* `b` is the *kinetic weak residual* of the reference vector, i.e. it satisfies
  the weak equation `fullDecoupledAtEnergyPair … w' (cutoff p) = ⟪embedding w', b⟫`
  for every test vector — not merely a norm bound;
* the dipole error is measured against the **real** cross operator
  `ambientAssignmentCrossOperator`, so the `r⁻¹ ^ 4` estimate is attached to the
  physical Coulomb interaction and not to a model.

With this lemma the composite Schur argument can use the bundle's `w` directly:
the source package no longer quantifies its own source. -/

set_option maxHeartbeats 1600000 in
/-- The assignment source package at a prescribed dipole source. -/
theorem exists_assignmentSourcePackage_of_witness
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
        let cpos : Positions n := fun i => if i ∈ S then c false else c true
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
        ∀ (w : FermionAmbientL2 n),
          (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
            groundDipoleSourceSpinor S cpos e
              (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂)
              Finset.univ (fun i => z i) u v s) →
          ‖w‖ ≤ M →
          ∃ p : fullProductFormDomain S, ∃ b : FermionAmbientL2 n,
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
            ‖T w‖ ≤ N := by
  classical
  have hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤
      (nuclearFragment m ν false).electrons := hocc₁.le
  have hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤
      (nuclearFragment m ν true).electrons := hocc₂.le
  have hn : 0 < n := by
    have h := Finset.card_le_univ (electronicRegionIndices (some ∘ σ) false)
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨K, hK, hKin⟩ := exists_assignmentGroundProductSum_kineticResidual σ Finset.univ
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ u v hn₁ hZ₁ hn₂ hZ₂
    (fun i _ => hu i) (fun i _ => hv i)
  obtain ⟨N₀, hN₀, hMom⟩ := exists_assignmentPhysicalSixthMoment_productSum_uniform
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ (sourceScale m ν Z₁ Z₂)
    u v hn hn₁ hn₂ hZ₁ hZ₂ hu hv
  obtain ⟨N₁, hN₁, hMomOne⟩ := exists_assignmentPhysicalSixthMoment_productSum_uniform
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ 1
    u v hn hn₁ hn₂ hZ₁ hZ₂ hu hv
  obtain ⟨Acal, Mcal, gcal, Bcal, Dcal, Lcal, hcal⟩ := exists_translatedDipoleCalibration
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂
    (electronicRegionIndices (some ∘ σ) false) hn₁ hn₂ hZ₁ hZ₂
    (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v hu hv
  refine ⟨K * N₁,
    128 * ((nuclearFragment m ν false).electrons : ℝ) *
      ((nuclearFragment m ν true).electrons : ℝ) * N₀,
    Mcal, Mcal, by positivity, by positivity, hcal.M_nonneg, hcal.M_nonneg, ?_⟩
  intro c Y e r hr he hsep hY₁ hY₂ z hz
  dsimp only
  intro w hw hwM
  let U : FermionAmbientL2 n := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
  have hsr : 0 < sourceScale m ν Z₁ Z₂ := sourceScale_pos m ν Z₁ Z₂
  have hhalf : (1 / 2 : ℝ) ≤ sourceScale m ν Z₁ Z₂ := half_le_sourceScale m ν Z₁ Z₂
  have hr5 : (5 : ℝ) ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hρ : 0 < r / 10 := by linarith
  have hnear : r / 10 ≤ r / 10 := le_rfl
  have hBρ : sourceScale m ν Z₁ Z₂ ≤ r / 10 := sourceScale_le_tenth m ν Z₁ Z₂ hr
  have hUle : ‖U‖ ≤ N₁ :=
    norm_le_of_sqrt_assignmentPhysicalSixthMoment_le hn c U (hMomOne c z hz.le)
  have hRpos : (0 : ℝ) < 8 * (r / 10) := by linarith
  have hR4 : (4 : ℝ) ≤ 8 * (r / 10) := by linarith
  have hR_eq : 8 * (r / 10) = (4 / 5 : ℝ) * r := by ring
  have hR45 : (4 / 5 : ℝ) * r ≤ 8 * (r / 10) := hR_eq.symm.le
  obtain ⟨p, b, hp, hb, hweak⟩ := hKin c (fun i => z i) hr0 hRpos hR4 hR45
  have hdip₁ : fragmentNuclearDipoleAt m Y ν false (c false) =
      fragmentShapeDipole m ν false Z₁ :=
    fragmentNuclearDipoleAt_eq_reference_of_translate m Y ν false Z₁ (c false) hY₁
  have hdip₂ : fragmentNuclearDipoleAt m Y ν true (c true) =
      fragmentShapeDipole m ν true Z₂ :=
    fragmentNuclearDipoleAt_eq_reference_of_translate m Y ν true Z₂ (c true) hY₂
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
  obtain ⟨hTw, hcross⟩ :=
    norm_assignmentGroundProductSum_cutoff_cross_sub_sameDipole_le
      (B := sourceScale m ν Z₁ Z₂) (ρ := r / 10) (M := Mcal) (N := N₀)
      m Y ν Z₁ Z₂ hn c (clusterAssignmentAllocation σ) hneutral
      hρ hr0 hnear hBρ (half_pos_of_sourceScale_le m ν Z₁ Z₂ hr) e he hsep
      (pairwise_separation_of_sourceScale_le m ν Z₁ Z₂ c e hr he hsep)
      (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂) σ rfl Finset.univ (fun i => z i) u v
      hn₁ hn₂ (fun i _ => hu i) (fun i _ => hv i) w hwM hw' (hMom c z hz.le)
  refine ⟨p, b, hp, hweak, ?_, hcross, hTw⟩
  calc ‖b‖ ≤ (K * ‖U‖) * r⁻¹ ^ 4 := hb
    _ ≤ (K * N₁) * r⁻¹ ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUle hK) (by positivity)

/-- Physical kinetic and cross-Coulomb source estimates at a supplied source. -/
def AssignmentSourcePackageAt {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (M A B : ℝ) : Prop :=
  ∀ (c : Bool → Spatial) (Y : Configuration m) (e : Spatial) (r : ℝ),
    (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) →
    (he : ‖e‖ = 1) → (hsep : c true - c false = r • e) →
    (hY₁ : nuclearFragmentConfiguration m Y ν false =
      translate (nuclearFragment m ν false) (c false) Z₁) →
    (hY₂ : nuclearFragmentConfiguration m Y ν true =
      translate (nuclearFragment m ν true) (c true) Z₂) →
    ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
    let S := electronicRegionIndices (some ∘ σ) false
    let cpos : Positions n := fun i => if i ∈ S then c false else c true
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
    ∀ (w : FermionAmbientL2 n),
      (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
        groundDipoleSourceSpinor S cpos e
          (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂)
          Finset.univ (fun i => z i) u v s) →
      ‖w‖ ≤ M →
      ∃ p : fullProductFormDomain S, ∃ b : FermionAmbientL2 n,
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
        ‖T w‖ ≤ M

set_option maxHeartbeats 1600000 in
/-- **The source package with the dipole-source norm supplied by the caller.**

This is `exists_assignmentSourcePackage_of_witness` with the calibration constant
`M` removed: the bound `‖w‖ ≤ M` is now an input, so the caller (the high block)
fixes the very `M` that its own source clause produces, and the source package
does not choose a second calibration constant of its own. The conclusion returns
`N = M` for the cutoff source norm, obtained from `‖w‖ ≤ M` by contractivity of
the physical cutoff instead of from a fresh calibration.

Both identities of the package are kept in the conclusion: `b` satisfies the
kinetic weak-residual equation against every test vector, and the `r⁻¹ ^ 4`
dipole error is measured against the real cross Coulomb operator. -/
theorem exists_assignmentSourcePackage_at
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
      (n - (electronicRegionIndices (some ∘ σ) false).card) (v i))
    (M : ℝ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      AssignmentSourcePackageAt m ν Z₁ Z₂ σ u v M A B := by
  classical
  have hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤
      (nuclearFragment m ν false).electrons := hocc₁.le
  have hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤
      (nuclearFragment m ν true).electrons := hocc₂.le
  have hn : 0 < n := by
    have h := Finset.card_le_univ (electronicRegionIndices (some ∘ σ) false)
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨K, hK, hKin⟩ := exists_assignmentGroundProductSum_kineticResidual σ Finset.univ
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ u v hn₁ hZ₁ hn₂ hZ₂
    (fun i _ => hu i) (fun i _ => hv i)
  obtain ⟨N₀, hN₀, hMom⟩ := exists_assignmentPhysicalSixthMoment_productSum_uniform
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ (sourceScale m ν Z₁ Z₂)
    u v hn hn₁ hn₂ hZ₁ hZ₂ hu hv
  obtain ⟨N₁, hN₁, hMomOne⟩ := exists_assignmentPhysicalSixthMoment_productSum_uniform
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ 1
    u v hn hn₁ hn₂ hZ₁ hZ₂ hu hv
  refine ⟨K * N₁,
    128 * ((nuclearFragment m ν false).electrons : ℝ) *
      ((nuclearFragment m ν true).electrons : ℝ) * N₀,
    by positivity, by positivity, ?_⟩
  intro c Y e r hr he hsep hY₁ hY₂ z hz
  dsimp only
  intro w hw hwM
  let U : FermionAmbientL2 n := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
  have hsr : 0 < sourceScale m ν Z₁ Z₂ := sourceScale_pos m ν Z₁ Z₂
  have hhalf : (1 / 2 : ℝ) ≤ sourceScale m ν Z₁ Z₂ := half_le_sourceScale m ν Z₁ Z₂
  have hr5 : (5 : ℝ) ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hρ : 0 < r / 10 := by linarith
  have hnear : r / 10 ≤ r / 10 := le_rfl
  have hBρ : sourceScale m ν Z₁ Z₂ ≤ r / 10 := sourceScale_le_tenth m ν Z₁ Z₂ hr
  have hUle : ‖U‖ ≤ N₁ :=
    norm_le_of_sqrt_assignmentPhysicalSixthMoment_le hn c U (hMomOne c z hz.le)
  have hRpos : (0 : ℝ) < 8 * (r / 10) := by linarith
  have hR4 : (4 : ℝ) ≤ 8 * (r / 10) := by linarith
  have hR_eq : 8 * (r / 10) = (4 / 5 : ℝ) * r := by ring
  have hR45 : (4 / 5 : ℝ) * r ≤ 8 * (r / 10) := hR_eq.symm.le
  obtain ⟨p, b, hp, hb, hweak⟩ := hKin c (fun i => z i) hr0 hRpos hR4 hR45
  have hdip₁ : fragmentNuclearDipoleAt m Y ν false (c false) =
      fragmentShapeDipole m ν false Z₁ :=
    fragmentNuclearDipoleAt_eq_reference_of_translate m Y ν false Z₁ (c false) hY₁
  have hdip₂ : fragmentNuclearDipoleAt m Y ν true (c true) =
      fragmentShapeDipole m ν true Z₂ :=
    fragmentNuclearDipoleAt_eq_reference_of_translate m Y ν true Z₂ (c true) hY₂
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
  obtain ⟨hTw, hcross⟩ :=
    norm_assignmentGroundProductSum_cutoff_cross_sub_sameDipole_le
      (B := sourceScale m ν Z₁ Z₂) (ρ := r / 10) (M := M) (N := N₀)
      m Y ν Z₁ Z₂ hn c (clusterAssignmentAllocation σ) hneutral
      hρ hr0 hnear hBρ (half_pos_of_sourceScale_le m ν Z₁ Z₂ hr) e he hsep
      (pairwise_separation_of_sourceScale_le m ν Z₁ Z₂ c e hr he hsep)
      (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂) σ rfl Finset.univ (fun i => z i) u v
      hn₁ hn₂ (fun i _ => hu i) (fun i _ => hv i) w hwM hw' (hMom c z hz.le)
  refine ⟨p, b, hp, hweak, ?_, hcross, hTw⟩
  calc ‖b‖ ≤ (K * ‖U‖) * r⁻¹ ^ 4 := hb
    _ ≤ (K * N₁) * r⁻¹ ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUle hK) (by positivity)

end Isomerization