import Isomerization.OccupationProductComplement

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- The interacting weak inverse near the isolated allocation energy exists
on the product-orthogonal complement, with one gap constant for all
independent translations of fixed fragment configurations. -/
theorem exists_occupationProductComplement_weakInverse_translation_uniform
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hnZ₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (hnZ₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) :
    ∃ g > 0, ∀ (Y : Configuration m) (c₀ : Bool → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c₀ a) (Q a)) →
      ∀ {R d : ℝ} (_hR : 0 < R) (_hd : 0 < d) (c : Bool → Spatial)
        (q : ElectronAllocation Bool n), clusterAssignmentAllocation σ = q →
        ∀ (_hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)),
          (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
        ∀ (_hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R) (shift : ℝ),
        let γ := g - clusterCrossNormBound m n d - shift
        let E := clusterOccupationThreshold m Y ν q + shift
        let D := closedOccupationProductComplementFormDomain m Y ν R c q σ S hnZ₁ hnZ₂
        0 < γ → ∃ U : FermionHilbertL2 n →L[ℂ] D,
          (∀ f (v : D), occupationInteractingAtEnergyPair m Y n E v.val (U f).val =
            inner ℂ (formEmbedding n v.val) f) ∧
          ‖(occupationProductComplementEmbedding m Y ν R c q σ S hnZ₁ hnZ₂).comp U‖ ≤ γ⁻¹ := by
  obtain ⟨g, hg, hUniform⟩ := exists_closedOccupationProductGap_translation_uniform m ν σ S hS hnZ₁ hnZ₂ Q
  refine ⟨g, hg, ?_⟩
  intro Y c₀ hTrans R d hR hd c q hσ hsep hFour hY shift
  dsimp only
  intro hγ
  exact occupationProductComplement_weakInverse_of_gapAt m Y ν σ S hS hnZ₁ hnZ₂ (@hUniform Y c₀ hTrans)
    hR hd c q hσ hsep hFour hY shift hγ

end Isomerization
