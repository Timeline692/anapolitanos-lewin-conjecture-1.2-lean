import Isomerization.AssignmentSourceWitness
import Isomerization.RigidGroundLowCross
import Isomerization.RigidProductGroundKinetic

open Filter MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 2200000 in
private theorem assignmentSourcePackageAt_of_kinetic_moments {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (ZA : Configuration (nuclearFragment m ν false))
    (ZB : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) (hn : 0 < n)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hocc₁ : (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν false).electrons)
    (hocc₂ : n - (electronicRegionIndices (some ∘ σ) false).card = (nuclearFragment m ν true).electrons)
    (uA : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (vB : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (huA : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) ZA _ (uA i))
    (hvB : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) ZB _ (vB i))
    (M K N₀ N₁ : ℝ) (hK : 0 ≤ K)
    (hMoments : ∀ (c : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ = 1 →
      let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) uA vB
      ‖U‖ ≤ N₁ ∧ Real.sqrt (assignmentPhysicalSixthMoment hn c (sourceScale m ν ZA ZB) U) ≤ N₀)
    (hKin : let S := electronicRegionIndices (some ∘ σ) false
      let m₁ := nuclearFragment m ν false
      let m₂ := nuclearFragment m ν true
      ∀ (c : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ)) {r R : ℝ}, 0 < r → ∀ (hR : 0 < R),
        4 ≤ R → (4 / 5 : ℝ) * r ≤ R →
        let Y₁ := translate m₁ (c false) ZA
        let Y₂ := translate m₂ (c true) ZB
        let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
        let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) uA vB
        ∃ p : fullProductFormDomain S, ∃ b : FermionAmbientL2 n,
          fullProductAmbientEmbedding S p = U ∧ ‖b‖ ≤ (K * ‖U‖) * r⁻¹ ^ 4 ∧
          ∀ w, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w
            (fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p) =
              inner ℂ (fullProductAmbientEmbedding S w) b) :
    AssignmentSourcePackageAt m ν ZA ZB σ uA vB M (K * N₁)
      (128 * ((nuclearFragment m ν false).electrons : ℝ) * (nuclearFragment m ν true).electrons * N₀) := by
  dsimp only [AssignmentSourcePackageAt]
  intro c Y e r hr he hsep hY₁ hY₂ z hz w hw hwM
  let U : FermionAmbientL2 n := assignmentGroundProductSum σ c Finset.univ (fun i => z i) uA vB
  have hhalf : (1 / 2 : ℝ) ≤ sourceScale m ν ZA ZB := half_le_sourceScale m ν ZA ZB
  have hr5 : (5 : ℝ) ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hρ : 0 < r / 10 := by linarith
  have hnear : r / 10 ≤ r / 10 := le_rfl
  have hBρ : sourceScale m ν ZA ZB ≤ r / 10 := sourceScale_le_tenth m ν ZA ZB hr
  have hUle : ‖U‖ ≤ N₁ := (hMoments c z hz).1
  have hRpos : (0 : ℝ) < 8 * (r / 10) := by linarith
  have hR4 : (4 : ℝ) ≤ 8 * (r / 10) := by linarith
  have hR_eq : 8 * (r / 10) = (4 / 5 : ℝ) * r := by ring
  have hR45 : (4 / 5 : ℝ) * r ≤ 8 * (r / 10) := hR_eq.symm.le
  obtain ⟨p, bw, hp, hb, hweak⟩ := hKin c z hr0 hRpos hR4 hR45
  have hdip₁ : fragmentNuclearDipoleAt m Y ν false (c false) =
      fragmentShapeDipole m ν false ZA :=
    fragmentNuclearDipoleAt_eq_reference_of_translate m Y ν false ZA (c false) hY₁
  have hdip₂ : fragmentNuclearDipoleAt m Y ν true (c true) =
      fragmentShapeDipole m ν true ZB :=
    fragmentNuclearDipoleAt_eq_reference_of_translate m Y ν true ZB (c true) hY₂
  have hw' : ∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
      groundDipoleSourceSpinor (electronicRegionIndices (some ∘ σ) false)
        (fun i => if i ∈ electronicRegionIndices (some ∘ σ) false then c false else c true) e
        (fragmentNuclearDipoleAt m Y ν false (c false))
        (fragmentNuclearDipoleAt m Y ν true (c true)) Finset.univ (fun i => z i) uA vB s := by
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
      (B := sourceScale m ν ZA ZB) (ρ := r / 10) (M := M) (N := N₀)
      m Y ν ZA ZB hn c (clusterAssignmentAllocation σ) hneutral
      hρ hr0 hnear hBρ (half_pos_of_sourceScale_le m ν ZA ZB hr) e he hsep
      (pairwise_separation_of_sourceScale_le m ν ZA ZB c e hr he hsep)
      (dist_le_sourceScale m Y ν ZA ZB c hY₁ hY₂) σ rfl Finset.univ (fun i => z i) uA vB
      hn₁ hn₂ (fun i _ => huA i) (fun i _ => hvB i) w hwM hw' (hMoments c z hz).2
  refine ⟨p, bw, hp, hweak, ?_, hcross, hTw⟩
  calc
    ‖bw‖ ≤ (K * ‖U‖) * r⁻¹ ^ 4 := hb
    _ ≤ (K * N₁) * r⁻¹ ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUle hK) (by positivity)


set_option maxHeartbeats 2600000 in
/-- With independently rotated fragments the true weak kinetic source and
dipole replacement have common inverse-fourth-order errors. -/
theorem exists_assignmentSourcePackageAt_rigid_uniform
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
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∃ As Bs : ℝ, 0 ≤ As ∧ 0 ≤ Bs ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
      AssignmentSourcePackageAt m ν (rotateConfiguration m₁ A Z₁) (rotateConfiguration m₂ B Z₂) σ
        (fun i => rotateClosedForm S.card A (u i)) (fun i => rotateClosedForm (n - S.card) B (v i)) M As Bs := by
  classical
  dsimp only
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  have hn : 0 < n := by omega
  let b := sourceScale m ν Z₁ Z₂
  obtain ⟨τ, H, hτ, _, hExp⟩ := exists_assignmentGroundProductSum_splitExponentialMoment
    m₁ Z₁ m₂ Z₂ σ S rfl u v hn₁ hn₂ hocc₁.le hocc₂.le hu hv
  obtain ⟨K, hK, hKin⟩ := exists_assignmentGroundProductSum_kineticResidual_rigid_uniform
    σ (Finset.univ : Finset ι) m₁ Z₁ m₂ Z₂ hn₁ hocc₁.le hn₂ hocc₂.le
  let N (B : ℝ) := Real.sqrt ((B ^ 6 + (Nat.factorial 6 : ℝ) / τ ^ 6) * H)
  let N₀ := N b
  let N₁ := N 1
  refine ⟨K * N₁, 128 * (m₁.electrons : ℝ) * m₂.electrons * N₀,
    mul_nonneg hK (Real.sqrt_nonneg _), by positivity, ?_⟩
  intro A B
  let ZA := rotateConfiguration m₁ A Z₁
  let ZB := rotateConfiguration m₂ B Z₂
  let uA (i : ι) := rotateClosedForm S.card A (u i)
  let vB (i : ι) := rotateClosedForm (n - S.card) B (v i)
  have huA (i : ι) : IsClosedFragmentGroundMinimizer m₁ ZA S.card (uA i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ Z₁ A (u i) (hu i)
  have hvB (i : ι) : IsClosedFragmentGroundMinimizer m₂ ZB (n - S.card) (vB i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ Z₂ B (v i) (hv i)
  have hScale : sourceScale m ν ZA ZB = b := sourceScale_rotate m ν Z₁ Z₂ A B
  have hExp' (c : Bool → Spatial) (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ ≤ 1) :
      AssignmentSplitExponentialMomentLE S c τ H (assignmentGroundProductSum σ c Finset.univ (fun i => z i) uA vB) :=
    (assignmentSplitExponentialMomentLE_rotate_iff σ c A B τ H u v (fun i => z i)).mpr (hExp (fun _ => 0) z hz)
  refine assignmentSourcePackageAt_of_kinetic_moments m ν ZA ZB σ hn hn₁ hn₂ hocc₁ hocc₂ uA vB
    huA hvB M K N₀ N₁ hK ?_ ?_
  · intro c z hz
    let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) uA vB
    change ‖U‖ ≤ N₁ ∧ Real.sqrt (assignmentPhysicalSixthMoment hn c (sourceScale m ν ZA ZB) U) ≤ N₀
    refine ⟨norm_le_of_sqrt_assignmentPhysicalSixthMoment_le hn c U
      (Real.sqrt_le_sqrt ((hExp' c z hz.le).sixthMoment σ c hn U 1 hτ).2), ?_⟩
    rw [hScale]
    exact Real.sqrt_le_sqrt ((hExp' c z hz.le).sixthMoment σ c hn U b hτ).2
  · intro _S _m₁ _m₂ c z r R hr hR hR₄ hR45
    exact hKin A B c (fun i => z i) hr hR hR₄ hR45 uA vB (fun i _ => huA i) (fun i _ => hvB i)

end Isomerization
