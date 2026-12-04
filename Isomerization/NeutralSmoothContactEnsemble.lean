import Isomerization.NeutralSmoothPairEnsemble

open MeasureTheory
open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

/-- The physical ambient state under an equality of electron counts. -/
def castFermionAmbientL2 {k l : ℕ} (h : k = l) (u : FermionAmbientL2 k) : FermionAmbientL2 l := h ▸ u

@[simp]
theorem norm_castFermionAmbientL2 {k l : ℕ} (h : k = l) (u : FermionAmbientL2 k) :
    ‖castFermionAmbientL2 h u‖ = ‖u‖ := by cases h; rfl

private theorem clippedTwoFragmentCoulomb_integral_cast
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (c : Bool → Spatial) (R K : ℝ)
    {k l k' l' : ℕ} (h₁ : k = k') (h₂ : l = l') (u : FermionAmbientL2 k) (v : FermionAmbientL2 l) :
    let a := spinorAmbientL2ToL2 k (ambientScaledProductBallCutoff (fun _ => c false) K u)
    let b := spinorAmbientL2ToL2 l (ambientScaledProductBallCutoff (fun _ => c true) K v)
    let a' := spinorAmbientL2ToL2 k' (ambientScaledProductBallCutoff (fun _ => c false) K (castFermionAmbientL2 h₁ u))
    let b' := spinorAmbientL2ToL2 l' (ambientScaledProductBallCutoff (fun _ => c true) K (castFermionAmbientL2 h₂ v))
    (∫ p, clippedTwoFragmentCoulomb m Y ν R c p.1.2 p.2.2 * ‖l2ProductTensor a b p‖ ^ 2
      ∂(spinPositionMeasure k).prod (spinPositionMeasure l)) =
      ∫ p, clippedTwoFragmentCoulomb m Y ν R c p.1.2 p.2.2 * ‖l2ProductTensor a' b' p‖ ^ 2
        ∂(spinPositionMeasure k').prod (spinPositionMeasure l') := by
  cases h₁
  cases h₂
  rfl

set_option maxRecDepth 13000 in
set_option maxHeartbeats 14000000 in
/-- From the original normalized correlated representative, extract a normalized
ground ensemble for its actual contact pair. The full smooth Coulomb expectation
has the same permanent expansion with the contact-scale remainder. -/
theorem exists_smoothAssignedPairCross_contact_ensemble
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n n' : ℕ}
    {I J β : Type*} [Fintype I] [Fintype J] [Fintype β] [Nonempty I]
    (m : Molecule) (ν : Fin m.nuclei → ι) {a b : ι} (hab : a ≠ b)
    (σ' : Fin n' → Bool) :
    let M := nuclearSubset m ν {a, b}
    let ν' := nuclearSubsetInsertLabel m ν a {b}
    let R₀ := electronicRegionIndices (some ∘ σ') false
    ∀ (Z₁ : Configuration (nuclearFragment M ν' false)) (Z₂ : Configuration (nuclearFragment M ν' true))
      (u : I → sobolevGraphClosure R₀.card) (v : J → sobolevGraphClosure (n' - R₀.card)),
      0 < R₀.card → 0 < n' - R₀.card →
      R₀.card = (nuclearFragment M ν' false).electrons → n' - R₀.card = (nuclearFragment M ν' true).electrons →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment M ν' false) Z₁ R₀.card (u i)) →
      (∀ j, IsClosedFragmentGroundMinimizer (nuclearFragment M ν' true) Z₂ (n' - R₀.card) (v j)) →
      ∃ C ≥ 0, ∀ (Y : Configuration m) (c : ι → Spatial) (e : Spatial) (r : ℝ),
        let W := nuclearSubsetConfiguration m Y ν {a, b}
        10 * sourceScale M ν' Z₁ Z₂ ≤ r → ‖e‖ = 1 → c b - c a = r • e →
        nuclearFragmentConfiguration M W ν' false = translate (nuclearFragment M ν' false) (c a) Z₁ →
        nuclearFragmentConfiguration M W ν' true = translate (nuclearFragment M ν' true) (c b) Z₂ →
        (∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10) →
        let U := fun i => (translateFermionL2 _ (c a) (formEmbedding _ (u i))).val
        let V := fun j => (translateFermionL2 _ (c b) (formEmbedding _ (v j))).val
        Orthonormal ℂ U → Orthonormal ℂ V →
        ∀ (σ : Fin n → ι) (S : Finset (Fin n)) (T : Finset (Fin S.card)),
          (∀ j : T, σ ((clusterInsideIndex S).symm j.val).val = a) →
          (∀ j : {j : Fin S.card // j ∉ T},
            σ ((clusterInsideIndex S).symm j.val).val ≠ a ∧ σ ((clusterInsideIndex S).symm j.val).val ≠ b) →
          (∀ i : {i : Fin n // i ∉ S}, σ i.val = b) →
          ∀ (hL : T.card = R₀.card) (hR : n - S.card = n' - R₀.card)
            (A : β → FermionAmbientL2 T.card) (B : β → FermionAmbientL2 (S.card - T.card))
            (D : FermionAmbientL2 (n - S.card)),
            (∀ j, castFermionAmbientL2 hL (A j) ∈ Submodule.span ℂ (Set.range U)) →
            castFermionAmbientL2 hR D ∈ Submodule.span ℂ (Set.range V) →
            Orthonormal ℂ B → (∑ j, ‖A j‖ ^ 2) = 1 → ‖D‖ = 1 →
            let G := smoothAssignedPairCross m Y ν c σ a b S T (r / 10) (8 * (r / 10))
            let z := spinorAmbientProduct S (∑ j, spinorAmbientProduct T (A j) (B j)) D
            ∃ q : β → EuclideanSpace ℂ (I × J), (∀ j, ‖q j‖ = 1) ∧
              |(∑ s : Spins n, ∫ x, G x * ‖z s x‖ ^ 2) -
                ∑ j, ‖A j‖ ^ 2 * bodyFrameGroundExteriorPermanent M ν' Z₁ Z₂ R₀ 1 1
                  (fun i => u i.1) (fun i => v i.2) (q j) (r • e)| ≤ C * r⁻¹ ^ 7 := by
  intro M ν' R₀ Z₁ Z₂ u v hn₁ hn₂ h₁ h₂ hu hv
  obtain ⟨C, hC, hEnsemble⟩ := exists_neutralSmoothPair_ensemble_close_exteriorPermanent
    (β := β) M ν' Z₁ Z₂ σ' u v hn₁ hn₂ h₁ h₂ hu hv
  refine ⟨C, hC, ?_⟩
  intro Y c e r W hr he hSep hY₁ hY₂ hNuc U V hU hV σ S T hAct hPart hThird hL hR A B D hA hD hB hSum hDnorm G z
  let cd (i : Bool) := c (closePairFragmentLabel a b i)
  have hrPos : 0 < r := (mul_pos (by norm_num) (sourceScale_pos M ν' Z₁ Z₂)).trans_le hr
  have hDist : r ≤ dist (c a) (c b) := by
    rw [dist_comm, dist_eq_norm, hSep, norm_smul, Real.norm_eq_abs, abs_of_pos hrPos, he, mul_one]
  let A' := fun j => castFermionAmbientL2 hL (A j)
  let D' := castFermionAmbientL2 hR D
  have hSum' : (∑ j, ‖A' j‖ ^ 2) = 1 := by simpa only [A', norm_castFermionAmbientL2] using hSum
  have hDnorm' : ‖D'‖ = 1 := by simpa only [D', norm_castFermionAmbientL2] using hDnorm
  obtain ⟨q, hq, hBound⟩ := hEnsemble W cd e r hr he hSep hY₁ hY₂ hU hV A' D' hA hD hSum' hDnorm'
  refine ⟨q, hq, ?_⟩
  have hCoulomb := integral_smoothAssignedPairCross_spectatorContraction m Y ν c σ hab
    (R := r / 10) (F := r) (by positivity) hrPos (by linarith only [hrPos]) hDist hNuc S T
    (8 * (r / 10)) hAct hPart hThird A B D hB
  dsimp only at hCoulomb
  change (∑ s : Spins n, ∫ x, G x * ‖z s x‖ ^ 2) = _ at hCoulomb
  rw [hCoulomb]
  have hExact := Finset.sum_congr (s₁ := (Finset.univ : Finset β)) rfl (fun j _ =>
    clippedTwoFragmentCoulomb_integral_cast M W ν' cd (r / 10) (8 * (r / 10)) hL hR (A j) D)
  dsimp only [M, W, ν', cd] at hExact
  simp only [show closePairFragmentLabel a b false = a from rfl,
    show closePairFragmentLabel a b true = b from rfl] at hExact
  rw [hExact]
  simpa only [M, W, ν', cd, A', D', norm_castFermionAmbientL2,
    show closePairFragmentLabel a b false = a from rfl,
    show closePairFragmentLabel a b true = b from rfl] using hBound

end Isomerization
