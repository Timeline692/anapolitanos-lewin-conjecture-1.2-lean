import Isomerization.AssignmentGroundDipoleSource

open Filter MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-- The cutoff center indexed by the product split is the actual assignment center. -/
theorem assignmentSplitCenters_eq (σ : Fin n → Bool) (c : Bool → Spatial) :
    (fun i => if i ∈ electronicRegionIndices (some ∘ σ) false then c false else c true) =
      (fun i => c (σ i)) := by
  funext i
  cases h : σ i <;> simp [electronicRegionIndices, h]

set_option maxHeartbeats 700000 in
/-- The dipole spinor in the translated inverse comparison represents
the same physical source as the one in the Coulomb cross remainder. -/
theorem assignmentGroundProductSum_dipoleSource_of_spinor_ae {ι : Type*}
    (σ : Fin n → Bool) (c : Bool → Spatial) (e d₁ d₂ : Spatial) (I : Finset ι) (z : ι → ℂ)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (w : FermionAmbientL2 n) :
    let S := electronicRegionIndices (some ∘ σ) false
    (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
      groundDipoleSourceSpinor S (fun i => if i ∈ S then c false else c true) e d₁ d₂ I z u v s) →
    ∀ s, (w s : Positions n → ℂ) =ᵐ[volume] fun x =>
      electronicDipoleInteraction e d₁ d₂ (electronicClusterFinSplit S (x - fun i => c (σ i))) •
        assignmentGroundProductSum σ c I z u v s x := by
  dsimp only
  intro hw s
  have hc := assignmentSplitCenters_eq σ c
  filter_upwards [hw s, assignmentGroundProductSum_ae σ c I z u v s] with x h₁ h₂
  rw [h₁, h₂]
  simp only [groundDipoleSourceSpinor, hc]

set_option maxHeartbeats 1350000 in
/-- On the existing physical representative of the dipole source, the
Coulomb remainder has the uniform scalar bound supplied by a sixth moment. -/
theorem norm_assignmentGroundProductSum_cutoff_cross_sub_sameDipole_le {ι : Type*}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (hn : 0 < n) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B ρ r d M N : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hNear : ρ ≤ r / 10) (hBρ : B ≤ ρ) (hd : 0 < d)
    (e : Spatial) (he : ‖e‖ = 1) (hsep : c true - c false = r • e)
    (hsepD : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (σ : Fin n → Bool)
    (hσ : clusterAssignmentAllocation σ = q) (I : Finset ι) (z : ι → ℂ)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (h₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (h₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i ∈ I, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i ∈ I, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (w : FermionAmbientL2 n) (hM : ‖w‖ ≤ M) :
    let S := electronicRegionIndices (some ∘ σ) false
    let U := assignmentGroundProductSum σ c I z u v
    let T := ambientScaledProductBallCutoff (fun i => c (σ i)) (8 * ρ)
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsepD (fun j => (hY j).trans hBρ)
    (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
      groundDipoleSourceSpinor S (fun i => if i ∈ S then c false else c true) e
        (fragmentNuclearDipoleAt m Y ν false (c false))
        (fragmentNuclearDipoleAt m Y ν true (c true)) I z u v s) →
    Real.sqrt (assignmentPhysicalSixthMoment hn c B U) ≤ N →
    ‖T w‖ ≤ M ∧
    ‖V (T U) - ((r⁻¹ ^ 3 : ℝ) : ℂ) • T w‖ ≤
      (128 * ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons * N) * r⁻¹ ^ 4 := by
  dsimp only
  intro hw hN
  have hLeft : (electronicRegionIndices (some ∘ σ) false).card ≤
      (nuclearFragment m ν false).electrons :=
    ((electronicRegionIndices_some_comp_card σ false).trans
      ((congrArg (fun q' => q'.val false) hσ).trans (hneutral false))).le
  have hRight : n - (electronicRegionIndices (some ∘ σ) false).card ≤
      (nuclearFragment m ν true).electrons := by
    rw [← clusterComplementCard (electronicRegionIndices (some ∘ σ) false),
      ← electronicRegionIndices_bool_true_eq_compl]
    exact ((electronicRegionIndices_some_comp_card σ true).trans
      ((congrArg (fun q' => q'.val true) hσ).trans (hneutral true))).le
  have hPhysical := assignmentGroundProductSum_dipoleSource_of_spinor_ae σ c e
    (fragmentNuclearDipoleAt m Y ν false (c false)) (fragmentNuclearDipoleAt m Y ν true (c true))
    I z u v w hw
  have hMoment := integrable_assignmentGroundProductSum_sixthMoment
    (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ σ c I z u v
    hn h₁ h₂ hLeft hRight hu hv
  have h := norm_ambientAssignmentCross_cutoff_sub_dipole_le m Y ν hn c q hneutral
    hρ hr hNear hBρ hd e he hsep hsepD hY σ hσ _ w hPhysical hMoment
  refine ⟨(norm_ambientScaledProductBallCutoff_apply_le _ _ w).trans hM, ?_⟩
  simp only [inv_pow] at ⊢
  refine h.trans ?_
  calc
    _ ≤ (128 * ((nuclearFragment m ν false).electrons : ℝ) *
        (nuclearFragment m ν true).electrons / r ^ 4) * N :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- For translated fixed nuclear shapes the centered nuclear dipole
is computed in the original shape frame. -/
theorem fragmentNuclearDipoleAt_eq_reference_of_translate
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (a : Bool) (Z : Configuration (nuclearFragment m ν a)) (c : Spatial)
    (hY : nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) c Z) :
    fragmentNuclearDipoleAt m Y ν a c =
      ∑ j : Fin (nuclearFragment m ν a).nuclei, ((nuclearFragment m ν a).charge j : ℝ) • Z.val j := by
  unfold fragmentNuclearDipoleAt
  rw [hY]
  apply Finset.sum_congr rfl
  intro i _
  change ((nuclearFragment m ν a).charge i : ℝ) • (Z.val i + c - c) = _
  rw [add_sub_cancel_right]

end Isomerization

