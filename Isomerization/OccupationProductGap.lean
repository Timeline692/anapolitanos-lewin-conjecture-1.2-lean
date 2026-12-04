import Isomerization.OccupationProductEnergy
import Isomerization.TranslatedCoulombGap

open Set
open scoped BigOperators

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The decoupled closed occupation form controls the mass of its normalized
representative orthogonal to the actual product of isolated ground spaces. -/
def ClosedBoundOccupationProductGapAt
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true)
      (n - S.card)) (g : ℝ) : Prop :=
      ∀ {R d : ℝ} (_hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial)
      (q : ElectronAllocation Bool n), clusterAssignmentAllocation σ = q →
      ∀ (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)),
        (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      ∀ (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (u : sobolevGraphClosure n),
        u ∈ closedDirichletFormDomain (clusterOccupationSector R c q) →
      let m₁ := nuclearFragment m ν false
      let Y₁ := nuclearFragmentConfiguration m Y ν false
      let m₂ := nuclearFragment m ν true
      let Y₂ := nuclearFragmentConfiguration m Y ν true
      let E := fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)
      g * (closedMass u - twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
          (occupationRepresentativeProductMap R c q σ S u)) ≤
        (closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1) u u).re -
          E * closedMass u

def ClosedOccupationProductGapAt
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n))
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) (g : ℝ) : Prop :=
  ClosedBoundOccupationProductGapAt m Y ν σ S
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁) (fragmentBindingCondition_of_le_charge _ _ hnZ₂) g

set_option maxHeartbeats 1500000 in
theorem closedBoundOccupationProductGap_of_decoupledProductGap
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true)
      (n - S.card)) (g : ℝ)
    (hGap : BoundDecoupledFragmentProductGap (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S hb₁ hb₂ g) :
    ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g := by
  subst S
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let m₂ := nuclearFragment m ν true
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  let E := fragmentGroundEnergy m₁ Y₁ S.card + fragmentGroundEnergy m₂ Y₂ (n - S.card)
  let W := twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  intro R d hR hd c q hσ hsep hFour hY u hu
  let U := occupationRepresentativeProductMap R c q σ S
  let B := closedOccupationDecoupledPair m Y ν hd c q hsep hY (nuclearRepulsion m Y - 1)
  change g * (closedMass u - W (U u)) ≤ (B u u).re - E * closedMass u
  have hLeft : Continuous (fun w => g * (closedMass w - W (U w))) :=
    continuous_const.mul ((continuous_closedMass n).sub
      ((continuous_twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂).comp U.continuous))
  have hRight : Continuous (fun w => (B w w).re - E * closedMass w) :=
    (Complex.continuous_re.comp (B.continuous.clm_apply continuous_id)).sub
      (continuous_const.mul (continuous_closedMass n))
  have hClosed : IsClosed {v | g * (closedMass v - W (U v)) ≤ (B v v).re - E * closedMass v} :=
    isClosed_le hLeft hRight
  have hu' : u ∈ closure (formCoreToClosure n '' {ψ : FermionFormCore n |
      ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector R c q}) :=
    (closedDirichletFormDomain_carrier (clusterOccupationSector R c q)).le hu
  refine closure_minimal ?_ hClosed hu'
  rintro _ ⟨ψ, hψ, rfl⟩
  let v := occupationAssignmentComponent R c σ ψ.val
  let N : ℝ := occupationAssignmentCellCount q
  have hSmooth := occupationAssignmentComponent_smooth_compact R c σ ψ
  have hAnti₁ : ∀ t y, antisymmetric (sliceClusterSpinor S v t y) := fun t y =>
    (occupationAssignmentComponent_slice_mem_core R c σ ψ false t y).1
  have hAnti₂ : ∀ t y, antisymmetric (sliceClusterSpinor Sᶜ v t y) := by
    change ∀ t y, antisymmetric (sliceClusterSpinor (electronicRegionIndices (some ∘ σ) false)ᶜ v t y)
    rw [← electronicRegionIndices_bool_true_eq_compl]
    exact fun t y => (occupationAssignmentComponent_slice_mem_core R c σ ψ true t y).1
  have hMul := mul_le_mul_of_nonneg_left (hGap v hSmooth hAnti₁ hAnti₂) (show 0 ≤ N from Nat.cast_nonneg _)
  let w := formCoreToClosure n ψ
  change g * (closedMass w - W (U w)) ≤ (B w w).re - E * closedMass w
  have hMap : U w = (Real.sqrt N : ℂ) • smoothSpinorProductL2 S v hSmooth :=
    occupationRepresentativeProductMap_core hR hFour q ψ hψ σ S
  have hMass : closedMass w = N * mass v :=
    (closedMass_core ψ).trans (occupationAssignmentComponent_mass_eq hR hFour q ψ hψ σ hσ)
  have hEnergy : (B w w).re = N * decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S v :=
    closedOccupationDecoupledPair_core_diag_eq_assignmentEnergy m Y ν hR hd c q hsep hFour hY σ hσ ψ hψ
  have hWeight : W (U w) = N * W (smoothSpinorProductL2 S v hSmooth) := by
    rw [hMap]
    change twoFragmentGroundWeightOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
      ((Real.sqrt N : ℂ) • smoothSpinorProductL2 S v hSmooth) = N * W (smoothSpinorProductL2 S v hSmooth)
    rw [twoFragmentGroundWeightOfBinding_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (show 0 ≤ N from Nat.cast_nonneg _)]
  rw [hMass, hWeight, hEnergy]
  convert hMul using 1 <;> ring

theorem closedOccupationProductGap_of_decoupledProductGap
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) (g : ℝ)
    (hGap : DecoupledFragmentProductGap (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
      (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S hnZ₁ hnZ₂ g) :
    ClosedOccupationProductGapAt m Y ν σ S hnZ₁ hnZ₂ g := by
  intro R d
  exact closedBoundOccupationProductGap_of_decoupledProductGap m Y ν σ S hS
    (fragmentBindingCondition_of_le_charge _ _ hnZ₁) (fragmentBindingCondition_of_le_charge _ _ hnZ₂) g hGap
    (R := R) (d := d)

theorem exists_closedBoundOccupationDecoupledPair_gap_of_productDefect
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hb₁ : FragmentBindingCondition (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card)
    (hb₂ : FragmentBindingCondition (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true)
      (n - S.card)) :
    ∃ g > 0, ClosedBoundOccupationProductGapAt m Y ν σ S hb₁ hb₂ g := by
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect
    (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
    (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S hb₁ hb₂
  exact ⟨g, hg, closedBoundOccupationProductGap_of_decoupledProductGap m Y ν σ S hS hb₁ hb₂ g hGap⟩

theorem exists_closedOccupationDecoupledPair_gap_of_productDefect
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons) :
    ∃ g > 0, ClosedOccupationProductGapAt m Y ν σ S hnZ₁ hnZ₂ g := by
  obtain ⟨g, hg, hGap⟩ := exists_decoupledTwoFragmentEnergy_ge_productGroundDefect
    (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false)
    (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) S hnZ₁ hnZ₂
  exact ⟨g, hg, closedOccupationProductGap_of_decoupledProductGap m Y ν σ S hS hnZ₁ hnZ₂ g hGap⟩

/-- At fixed fragment configurations the closed product defect has a positive
gap independent of their translations and radii of separated localization. -/
theorem exists_closedOccupationProductGap_translation_uniform
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    ∃ g > 0, ∀ (Y : Configuration m) (c₀ : Bool → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c₀ a) (Q a)) →
      ClosedOccupationProductGapAt m Y ν σ S hnZ₁ hnZ₂ g := by
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  obtain ⟨g₁, hg₁, hLeft⟩ := exists_coulombGroundProjectionGap_translation_uniform m₁ (Q false) hnZ₁
  obtain ⟨g₂, hg₂, hRight⟩ := exists_coulombGroundProjectionGap_translation_uniform m₂ (Q true) hnZ₂
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun Y c₀ hY => ?_⟩
  have h₁ : FragmentGroundBasisGap m₁ (nuclearFragmentConfiguration m Y ν false) hnZ₁ g₁ := by
    rw [hY false]
    exact fragmentGroundBasisGap_of_projectionGap m₁ (translate m₁ (c₀ false) (Q false)) hnZ₁ g₁ (hLeft (c₀ false))
  have h₂ : FragmentGroundBasisGap m₂ (nuclearFragmentConfiguration m Y ν true) hnZ₂ g₂ := by
    rw [hY true]
    exact fragmentGroundBasisGap_of_projectionGap m₂ (translate m₂ (c₀ true) (Q true)) hnZ₂ g₂ (hRight (c₀ true))
  intro R d
  exact closedOccupationProductGap_of_decoupledProductGap m Y ν σ S hS hnZ₁ hnZ₂ _
    (decoupledFragmentProductGap_of_fragment_gaps m₁ (nuclearFragmentConfiguration m Y ν false)
      m₂ (nuclearFragmentConfiguration m Y ν true) S hnZ₁ hnZ₂ hg₁.le hg₂.le h₁ h₂) (R := R) (d := d)

end Isomerization
