import Isomerization.OccupationSupportedProduct
import Isomerization.TruncatedOccupationProductComplement

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- The normalized assignment representative preserves the physical inner
product on the closed occupation sector. -/
theorem occupationRepresentativeProductMap_inner {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q) (S : Finset (Fin n))
    {u v : sobolevGraphClosure n}
    (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector R c q))
    (hv : v ∈ closedDirichletFormDomain (clusterOccupationSector R c q)) :
    inner ℂ (occupationRepresentativeProductMap R c q σ S u)
      (occupationRepresentativeProductMap R c q σ S v) = inner ℂ (formEmbedding n u) (formEmbedding n v) := by
  let D := closedDirichletFormDomain (clusterOccupationSector R c q)
  let A := (occupationRepresentativeProductMap R c q σ S).comp (Submodule.subtypeL D)
  let J := (formEmbedding n).comp (Submodule.subtypeL D)
  have hNorm (x : D) : ‖A x‖ = ‖J x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hx := occupationRepresentativeProductMap_norm_sq hR hsep q σ hσ S x.property
    rw [closedMass_eq_norm_sq_formEmbedding] at hx
    exact hx
  let u' : D := ⟨u, hu⟩
  let v' : D := ⟨v, hv⟩
  change inner ℂ (A u') (A v') = inner ℂ (J u') (J v')
  rw [inner_eq_sum_norm_sq_div_four (A u') (A v'), inner_eq_sum_norm_sq_div_four (J u') (J v')]
  simp only [← map_add, ← map_sub, ← map_smul, hNorm]

set_option maxHeartbeats 3000000 in
/-- The truncated fragment products give an actual finite-dimensional physical
low space in the occupation sector, with a continuous lift and the same
complement used in the product gap estimate. -/
theorem exists_supportedOccupationProduct_lowSpace {I K : Type*} [Finite I] [Finite K]
    {R : ℝ} (hR : 0 < R) {c : Bool → Spatial}
    (hsep : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (q : ElectronAllocation Bool n)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (v : I → sobolevGraphClosure S.card) (w : K → sobolevGraphClosure (n - S.card))
    (hv : ∀ i, v i ∈ closedDirichletFormDomain (Metric.ball (fun _ : Fin S.card => c false) R))
    (hw : ∀ j, w j ∈ closedDirichletFormDomain (Metric.ball (fun _ : Fin (n - S.card) => c true) R)) :
    let D := closedDirichletFormDomain (clusterOccupationSector R c q)
    let Q := closedTruncatedOccupationProductComplementFormDomain σ S
      (fun i => fermionFormJointL2 S.card (v i))
      (fun j => fermionFormJointL2 (n - S.card) (w j)) R c q
    ∃ P : Submodule ℂ (FermionHilbertL2 n), FiniteDimensional ℂ P ∧
      ∃ L : P →L[ℂ] D,
        (∀ p : P, formEmbedding n (L p).val = p.val) ∧
        ∀ u : D, u.val ∈ Q ↔ formEmbedding n u.val ∈ Pᗮ := by
  classical
  let D := closedDirichletFormDomain (clusterOccupationSector R c q)
  let Q := closedTruncatedOccupationProductComplementFormDomain σ S
    (fun i => fermionFormJointL2 S.card (v i))
    (fun j => fermionFormJointL2 (n - S.card) (w j)) R c q
  let J := (formEmbedding n).comp (Submodule.subtypeL D)
  let A := (occupationRepresentativeProductMap R c q σ S).comp (Submodule.subtypeL D)
  let T := l2ProductTensorSpan (fun i => fermionFormJointL2 S.card (v i))
    (fun j => fermionFormJointL2 (n - S.card) (w j))
  have he (ij : I × K) : ∃ z : D, A z =
      l2ProductTensor (fermionFormJointL2 S.card (v ij.1)) (fermionFormJointL2 (n - S.card) (w ij.2)) := by
    obtain ⟨z, hz, hRep, _⟩ := exists_supportedOccupationProduct hR hsep q σ hσ S hS
      (v ij.1) (w ij.2) (hv ij.1) (hw ij.2)
    exact ⟨⟨z, hz⟩, hRep⟩
  choose z hz using he
  let F : Submodule ℂ D := Submodule.span ℂ (Set.range z)
  letI : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range z)
  let JF : F →ₗ[ℂ] FermionHilbertL2 n := J.toLinearMap.comp F.subtype
  let P := LinearMap.range JF
  have hInj : Function.Injective JF := fun x y h => Subtype.ext (Subtype.ext (formEmbedding_injective n h))
  let e : F ≃ₗ[ℂ] P := LinearEquiv.ofInjective JF hInj
  letI : FiniteDimensional ℂ P := Module.Finite.range JF
  let LinvLin : P →ₗ[ℂ] F := e.symm.toLinearMap
  have hCont : Continuous LinvLin :=
    LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ) (E := P) (F' := F) LinvLin
  let Linv : P →L[ℂ] F := ⟨LinvLin, hCont⟩
  let L : P →L[ℂ] D := F.subtypeL.comp Linv
  have hMap : F.map A.toLinearMap = T := by
    unfold F T l2ProductTensorSpan
    rw [Submodule.map_span]
    congr 1
    ext p
    constructor
    · rintro ⟨_, ⟨ij, rfl⟩, rfl⟩
      exact ⟨ij, (hz ij).symm⟩
    · rintro ⟨ij, rfl⟩
      exact ⟨z ij, ⟨ij, rfl⟩, hz ij⟩
  have hInner (x y : D) : inner ℂ (A x) (A y) = inner ℂ (J x) (J y) :=
    occupationRepresentativeProductMap_inner hR hsep q σ hσ S x.property y.property
  refine ⟨P, inferInstance, L, ?_, ?_⟩
  · intro p
    exact congrArg Subtype.val (e.apply_symm_apply p)
  intro u
  change ((u.val ∈ D) ∧ A u ∈ Tᗮ) ↔ J u ∈ Pᗮ
  have huD : u.val ∈ D := u.property
  rw [and_iff_right huD, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro hu p hp
    obtain ⟨x, hx⟩ := hp
    change J x.val = p at hx
    rw [← hx, ← hInner]
    apply hu
    rw [← hMap]
    exact ⟨x.val, x.property, rfl⟩
  · intro hu p hp
    rw [← hMap] at hp
    obtain ⟨x, hx, hxp⟩ := hp
    change A x = p at hxp
    rw [← hxp, hInner]
    exact hu (J x) ⟨⟨x, hx⟩, rfl⟩

end Isomerization
