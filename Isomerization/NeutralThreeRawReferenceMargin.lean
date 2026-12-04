import Isomerization.NeutralThreeFragmentRawReference
import Isomerization.NeutralThreeContactMarginSwitch

open Set
open scoped BigOperators

noncomputable section
set_option warningAsError true
namespace Isomerization

/-- The quantitative estimate on the raw reference trial, with the
electronic splitting fixed before the choice of a contact geometry. -/
def HasNeutralThreeRawReferenceMargin
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (i j k : ι) : Prop :=
  let M₀ := nuclearSubset m ν {i, j}
  let N := nuclearFragment m ν k
  let F (a : ι) := fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons
  ∀ (S : Finset (Fin m.electrons)) (τ : Fin S.card → Bool),
    S.card = M₀.electrons → m.electrons - S.card = N.electrons →
    (∀ a, (clusterAssignmentAllocation τ).val a =
      (neutralFragmentAllocation m ν).val (closePairFragmentLabel i j a)) →
    ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ δ R : ℝ, 0 < δ ∧ 1 ≤ R ∧ ∀ z ≥ R, ∀ (b : ι) (W : Configuration m) (d : ι → Spatial),
        NeutralThreeRawReferenceAt m ν Q i j k S τ δ₀ z b W d →
        let M := nuclearSubset m ν {b, k}
        let σ := nuclearSubsetInsertLabel m ν b {k}
        closedDirichletGroundEnergy M (nuclearSubsetConfiguration m W ν {b, k})
          (clusterOccupationSector (z / 10) (d ∘ closePairFragmentLabel b k)
            (neutralFragmentAllocation M σ)) ≤ F b + F k - 2 * δ / z ^ (6 : ℕ)

set_option maxRecDepth 13000 in
set_option maxHeartbeats 10000000 in
/-- The same-point bound for the normalized raw reference trial gives
the uniform physical three-fragment contact margin. -/
theorem hasNeutralThreeContactMargin_of_rawReferenceMargin
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : Molecule) (ν : Fin m.nuclei → ι) (hν : Function.Surjective ν)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hCover : ∀ a : ι, a = i ∨ a = j ∨ a = k)
    (hOpt : (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) =
      fragmentThreshold (nuclearFragment m ν) Q m.electrons)
    (hRaw : HasNeutralThreeRawReferenceMargin m ν Q i j k) :
    HasNeutralThreeContactMargin m ν Q i j k := by
  letI : Nontrivial ι := ⟨⟨i, j, hij⟩⟩
  obtain ⟨S, τ, δ₀, Z, L, hS, hN, hτ, hδ₀, hZ, hL, hRay⟩ :=
    exists_neutralThreeFragment_reference_raw_first_contact m ν hν hij hik hjk hCover Q hOpt
  obtain ⟨δ, R, hδ, hR, hBound⟩ := hRaw S τ hS hN hτ δ₀ hδ₀
  refine ⟨δ, max Z R, hδ, hZ.trans (le_max_left _ _), fun z hz => ?_⟩
  have hzZ : Z ≤ z := (le_max_left _ _).trans hz
  have hzR : R ≤ z := (le_max_right _ _).trans hz
  obtain ⟨e, hDir⟩ := hRay z hzZ
  refine ⟨e, L * z ^ (96 : ℕ), fun Y c hY hSep hIK hJK => ?_⟩
  obtain ⟨hOld, b, W, d, hPath, hAt⟩ := hDir Y c hY hSep hIK hJK
  have hDirichlet := hBound z hzR b W d hAt
  obtain ⟨hb, hW, hOldDist, hNewDist, _, hNuc, _, _, _⟩ := hAt
  have hz₀ : 0 < z := zero_lt_one.trans_le (hZ.trans hzZ)
  have hPath' : JoinedIn {X | groundEnergy m X < fragmentThreshold (nuclearFragment m ν) Q m.electrons} Y W :=
    hPath.mono (fun _ h => h.trans_le (sub_le_self _ (div_nonneg hδ₀.le (pow_nonneg hz₀.le _))))
  refine ⟨hOld, b, ?_⟩
  rcases hb with hb | hb
  · exact ⟨j, W, d, Or.inl ⟨hb, rfl⟩, hW, hOldDist, hNewDist, hNuc, hPath', hDirichlet⟩
  · exact ⟨i, W, d, Or.inr ⟨hb, rfl⟩, hW, hOldDist, hNewDist, hNuc, hPath', hDirichlet⟩

end Isomerization
