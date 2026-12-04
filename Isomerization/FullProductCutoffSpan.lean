import Isomerization.AmbientProductBallCutoff
import Isomerization.FullDecoupledAmbientInverse
import Isomerization.FullDecoupledDirichletInverse
import Isomerization.FullProductOccupationIso

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Applying the physical cutoff to a tensor span gives the span of the
products of the individually cutoff factors. -/
theorem ambientTensorSpan_map_scaledProductBallCutoff {I J : Type*} (S : Finset (Fin n))
    (c₁ c₂ : Spatial) (r : ℝ) (a : I → FermionAmbientL2 S.card)
    (b : J → FermionAmbientL2 (n - S.card)) :
    let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) r
    (ambientTensorSpan S a b).map T.toLinearMap =
      ambientTensorSpan S (fun i => ambientScaledProductBallCutoff (fun _ => c₁) r (a i))
        (fun j => ambientScaledProductBallCutoff (fun _ => c₂) r (b j)) := by
  dsimp only
  unfold ambientTensorSpan
  rw [Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨ij, rfl⟩, rfl⟩
    exact ⟨ij, (ambientScaledProductBallCutoff_spinorAmbientProduct S c₁ c₂ r (a ij.1) (b ij.2)).symm⟩
  · rintro ⟨ij, rfl⟩
    exact ⟨spinorAmbientProduct S (a ij.1) (b ij.2), ⟨ij, rfl⟩,
      ambientScaledProductBallCutoff_spinorAmbientProduct S c₁ c₂ r (a ij.1) (b ij.2)⟩

/-- The ambient low space used with the global product cutoff is exactly the
span built from the separately cutoff isolated fragment ground bases. -/
theorem fullProductAmbientGroundSpan_cutoffRange_eq
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) (c₁ c₂ : Spatial) (r : ℝ) :
    let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) r
    LinearMap.range (T.comp K.subtypeL).toLinearMap =
      ambientTensorSpan S
        (fun i => ambientScaledProductBallCutoff (fun _ => c₁) r (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val)
        (fun j => ambientScaledProductBallCutoff (fun _ => c₂) r (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val) := by
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c₁ else c₂) r
  have hRange : LinearMap.range (T.comp K.subtypeL).toLinearMap = K.map T.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  dsimp only
  rw [hRange]
  exact ambientTensorSpan_map_scaledProductBallCutoff S c₁ c₂ r _ _

section Complement

private theorem linearIsometry_mem_orthogonal_map_iff {X Z : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    (e : X →ₗᵢ[ℂ] Z) (P : Submodule ℂ X) (x : X) :
    e x ∈ (P.map e.toLinearMap)ᗮ ↔ x ∈ Pᗮ := by
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro hz y hy
    exact (e.inner_map_map y x).symm ▸ hz (e y) ⟨y, hy, rfl⟩
  · intro hz z hzmem
    obtain ⟨y, hy, rfl⟩ := hzmem
    exact (e.inner_map_map y x) ▸ hz y hy

variable {I K : Type*}
  {R : ℝ} (hR : 0 < R) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
  (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b))
  (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
  (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
  (a : I → FermionAmbientL2 S.card) (b : K → FermionAmbientL2 (n - S.card))

set_option maxHeartbeats 1700000 in
/-- The graph isometry matches the orthogonal complements of the same tensor
span in the ambient assignment cell and in the occupation graph. -/
theorem occupationAssignmentGraphEquiv_mem_truncatedComplement_iff
    (P : Submodule ℂ (FermionAmbientL2 n)) [P.HasOrthogonalProjection]
    (hP : P = ambientTensorSpan S a b)
    (u : closedDirichletFormDomain (clusterOccupationSector R c q)) :
    let A := fun i => spinorAmbientL2ToL2 S.card (a i)
    let B := fun j => spinorAmbientL2ToL2 (n - S.card) (b j)
    let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
    let JD := fullProductDirichletEmbedding S (clusterAssignmentCell R c σ)
    u.val ∈ closedTruncatedOccupationProductComplementFormDomain σ S A B R c q ↔
      L u ∈ localizedHighDomain JD P.starProjection := by
  let A := fun i => spinorAmbientL2ToL2 S.card (a i)
  let B := fun j => spinorAmbientL2ToL2 (n - S.card) (b j)
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let JD := fullProductDirichletEmbedding S (clusterAssignmentCell R c σ)
  let e := spinorL2ClusterSplit S
  let T := l2ProductTensorSpan A B
  have hMap : P.map e.toLinearMap = T := hP.symm ▸ ambientTensorSpan_map_clusterSplit S a b
  have hRep : e (JD (L u)) = occupationRepresentativeProductMap R c q σ S u.val :=
    occupationAssignmentGraphEquiv_representative hR hFour q σ hσ S hS u
  have hOrth : e (JD (L u)) ∈ (P.map e.toLinearMap)ᗮ ↔ JD (L u) ∈ Pᗮ :=
    linearIsometry_mem_orthogonal_map_iff e P (JD (L u))
  rw [hMap, hRep] at hOrth
  change (u.val ∈ closedDirichletFormDomain (clusterOccupationSector R c q) ∧
    occupationRepresentativeProductMap R c q σ S u.val ∈ Tᗮ) ↔ P.starProjection (JD (L u)) = 0
  exact (and_iff_right u.property).trans (hOrth.trans P.starProjection_apply_eq_zero_iff.symm)

set_option maxHeartbeats 1700000 in
/-- Normalized restriction is an isometry between the two actual high graph
spaces defined by the same cutoff products. -/
def occupationAssignmentTruncatedGraphEquiv
    (P : Submodule ℂ (FermionAmbientL2 n)) [P.HasOrthogonalProjection]
    (hP : P = ambientTensorSpan S a b) :
    let A := fun i => spinorAmbientL2ToL2 S.card (a i)
    let B := fun j => spinorAmbientL2ToL2 (n - S.card) (b j)
    let JD := fullProductDirichletEmbedding S (clusterAssignmentCell R c σ)
    closedTruncatedOccupationProductComplementFormDomain σ S A B R c q ≃ₗᵢ[ℂ]
      localizedHighDomain JD P.starProjection := by
  let A := fun i => spinorAmbientL2ToL2 S.card (a i)
  let B := fun j => spinorAmbientL2ToL2 (n - S.card) (b j)
  let JD := fullProductDirichletEmbedding S (clusterAssignmentCell R c σ)
  let L := occupationAssignmentGraphEquiv hR hFour q σ hσ S hS
  let O := closedTruncatedOccupationProductComplementFormDomain σ S A B R c q
  let Q := localizedHighDomain JD P.starProjection
  let j : O →ₗ[ℂ] closedDirichletFormDomain (clusterOccupationSector R c q) :=
    O.subtype.codRestrict _ (fun u => u.property.1)
  have hmem (u : O) : L (j u) ∈ Q :=
    (occupationAssignmentGraphEquiv_mem_truncatedComplement_iff hR c q hFour σ hσ S hS a b P hP
      (j u)).mp u.property
  let L' : O →ₗᵢ[ℂ] Q :=
    ⟨(L.toLinearMap.comp j).codRestrict Q hmem, fun u => L.norm_map (j u)⟩
  refine LinearIsometryEquiv.ofSurjective L' ?_
  intro p
  let v := L.symm p.val
  have hp : L v ∈ Q := by rw [L.apply_symm_apply]; exact p.property
  have hv : v.val ∈ O := (occupationAssignmentGraphEquiv_mem_truncatedComplement_iff
    hR c q hFour σ hσ S hS a b P hP v).mpr hp
  refine ⟨⟨v.val, hv⟩, Subtype.ext ?_⟩
  exact L.apply_symm_apply p.val

theorem occupationAssignmentTruncatedGraphEquiv_val
    (P : Submodule ℂ (FermionAmbientL2 n)) [P.HasOrthogonalProjection]
    (hP : P = ambientTensorSpan S a b)
    (u : closedTruncatedOccupationProductComplementFormDomain σ S
      (fun i => spinorAmbientL2ToL2 S.card (a i)) (fun j => spinorAmbientL2ToL2 (n - S.card) (b j)) R c q) :
    (occupationAssignmentTruncatedGraphEquiv hR c q hFour σ hσ S hS a b P hP u).val =
      occupationAssignmentGraphEquiv hR hFour q σ hσ S hS ⟨u.val, u.property.1⟩ := rfl

end Complement

end Isomerization
