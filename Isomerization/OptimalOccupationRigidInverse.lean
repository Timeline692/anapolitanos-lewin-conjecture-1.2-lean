import Isomerization.BoundOccupationRigidGap
import Isomerization.OccupationProductComplement
import Isomerization.OptimalAllocationGroundBasis

open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1500000 in
/-- Every minimizing two-fragment allocation below or at total neutrality has
a uniform physical weak inverse near its threshold, under independent rigid motions. -/
theorem exists_optimalOccupationProductComplement_weakInverse_rigid_uniform {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) (hnZ : n ≤ m.electrons)
    (q : ElectronAllocation Bool n)
    (hmin : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (q.val a)) =
      fragmentThreshold (nuclearFragment m ν) Q n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false) :
    ∃ g > 0, ∀ (Y : Configuration m) (U : Bool → Spatial ≃ₗᵢ[ℝ] Spatial) (c₀ : Bool → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a =
        translate (nuclearFragment m ν a) (c₀ a) (rotateConfiguration (nuclearFragment m ν a) (U a) (Q a))) →
      ∃ (hb₁Y : FragmentBindingCondition (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) S.card)
        (hb₂Y : FragmentBindingCondition (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) (n - S.card)),
        ∀ {R d : ℝ} (_hR : 0 < R) (_hd : 0 < d) (c : Bool → Spatial),
          (Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)) →
          (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
          (∀ j, dist (Y.val j) (c (ν j)) ≤ R) → ∀ shift : ℝ,
          let γ := g - clusterCrossNormBound m n d - shift
          let E := clusterOccupationThreshold m Y ν q + shift
          let D := closedBoundOccupationProductComplementFormDomain m Y ν R c q σ S hb₁Y hb₂Y
          0 < γ → ∃ T : FermionHilbertL2 n →L[ℂ] D,
            (∀ f (v : D), occupationInteractingAtEnergyPair m Y n E v.val (T f).val =
              inner ℂ (formEmbedding n v.val) f) ∧
            ‖((formEmbedding n).comp (Submodule.subtypeL D)).comp T‖ ≤ γ⁻¹ := by
  obtain ⟨hb₁, hb₂⟩ := fragmentBindingCondition_twoFragment_optimalAllocation m ν Q hnZ q hmin σ hσ S hS
  obtain ⟨g, hg, hUniform⟩ := exists_closedBoundOccupationProductGap_rigid_uniform m ν σ S hS Q hb₁ hb₂
  refine ⟨g, hg, fun Y U c₀ hRigid => ?_⟩
  obtain ⟨hb₁Y, hb₂Y, hGap⟩ := hUniform Y U c₀ hRigid
  refine ⟨hb₁Y, hb₂Y, ?_⟩
  intro R d hR hd c hsep hFour hY shift
  dsimp only
  intro hγ
  exact boundOccupationProductComplement_weakInverse_of_gapAt m Y ν σ S hS hb₁Y hb₂Y hGap
    hR hd c q hσ hsep hFour hY shift hγ

end Isomerization
