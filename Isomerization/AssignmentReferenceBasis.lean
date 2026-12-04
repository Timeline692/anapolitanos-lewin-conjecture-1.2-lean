import Isomerization.AssignmentReferenceKinetic
import Isomerization.BoundFragmentRotationTransport

open Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

set_option maxHeartbeats 1200000 in
private theorem finrank_groundEigenspace_translate {k : ℕ} (m : Molecule)
    (Z : Configuration m) (d : Spatial) :
    Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Z k) =
      Module.finrank ℂ (coulombHamiltonianGroundEigenspace m (translate m d Z) k) := by
  let P := coulombHamiltonianGroundEigenspace m Z k
  let t := translateFermionL2 k d
  have hMap : P.map t.toLinearMap = coulombHamiltonianGroundEigenspace m (translate m d Z) k := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (mem_coulombHamiltonianGroundEigenspace_translate_iff m Z d u).mpr hu
    · intro hx
      let u := translateFermionL2 k (-d) x
      have hInv : t u = x := by
        simpa only [neg_neg] using translateFermionL2_neg_translate k (-d) x
      have hu := (mem_coulombHamiltonianGroundEigenspace_translate_iff m Z d u).mp (hInv ▸ hx)
      exact ⟨u, hu, hInv⟩
  let e := LinearIsometryEquiv.ofSurjective (t.submoduleMap P)
    (t.toLinearMap.submoduleMap_surjective P)
  change Module.finrank ℂ P = _
  exact e.toLinearEquiv.finrank_eq.trans
    (congrArg (fun L : Submodule ℂ (FermionHilbertL2 k) => Module.finrank ℂ L) hMap)

private theorem orthonormal_assignment_ambientProduct {n : ℕ} {I J : Type*}
    (S : Finset (Fin n)) {a : I → FermionAmbientL2 S.card}
    {b : J → FermionAmbientL2 (n - S.card)}
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) :
    Orthonormal ℂ (fun ij : I × J => spinorAmbientProduct S (a ij.1) (b ij.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [spinorAmbientProduct_inner, (orthonormal_iff_ite.mp ha), (orthonormal_iff_ite.mp hb)]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

private theorem orthonormal_basis_translated_ambient {k : ℕ} (m : Molecule)
    (Z : Configuration m) (hb : FragmentBindingCondition m Z k) (d : Spatial) :
    Orthonormal ℂ (fun i =>
      (translateFermionL2 k d (coulombGroundBasisVectorOfBinding m Z hb i)).val) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [show inner ℂ (translateFermionL2 k d (coulombGroundBasisVectorOfBinding m Z hb i)).val
      (translateFermionL2 k d (coulombGroundBasisVectorOfBinding m Z hb j)).val =
    inner ℂ (coulombGroundBasisVectorOfBinding m Z hb i) (coulombGroundBasisVectorOfBinding m Z hb j)
      from (translateFermionL2 k d).inner_map_map _ _]
  exact (orthonormal_iff_ite.mp (coulombGroundBasisVectorOfBinding_orthonormal m Z hb)) i j

private theorem orthonormal_basis_ambient {k : ℕ} (m : Molecule)
    (Z : Configuration m) (hb : FragmentBindingCondition m Z k) :
    Orthonormal ℂ (fun i => (coulombGroundBasisVectorOfBinding m Z hb i).val) :=
  orthonormal_iff_ite.mpr fun i j =>
    (orthonormal_iff_ite.mp (coulombGroundBasisVectorOfBinding_orthonormal m Z hb)) i j

set_option maxHeartbeats 1200000 in
private theorem finrank_productGroundSpan {n : ℕ} (S : Finset (Fin n))
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    Module.finrank ℂ (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) =
      Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card) *
        Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)) := by
  let k₁ := Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)
  let k₂ := Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))
  change Module.finrank ℂ (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) = k₁ * k₂
  calc
    _ = Fintype.card (Fin k₁ × Fin k₂) :=
      finrank_span_eq_card (orthonormal_assignment_ambientProduct S
        (orthonormal_basis_ambient m₁ Y₁ hb₁) (orthonormal_basis_ambient m₂ Y₂ hb₂)).linearIndependent
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin]

private theorem exists_orthonormalFamilyCoordinates
    {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) [FiniteDimensional ℂ K] (f : I → H)
    (hOrtho : Orthonormal ℂ f) (hfK : ∀ i, f i ∈ K)
    (hRankK : Module.finrank ℂ K = Fintype.card I) :
    ∃ e : PiLp 2 (fun _ : I => ℂ) ≃ₗᵢ[ℂ] K, ∀ z, (e z).val = ∑ i, z i • f i := by
  classical
  have hSpan : Submodule.span ℂ (Set.range f) = K :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr hfK))
      (hRankK.trans (finrank_span_eq_card hOrtho.linearIndependent).symm).le
  let fK (i : I) : K := ⟨f i, hfK i⟩
  have hOrthoK : Orthonormal ℂ fK :=
    orthonormal_iff_ite.mpr fun i j => (orthonormal_iff_ite.mp hOrtho) i j
  have hSpanK : ⊤ ≤ Submodule.span ℂ (Set.range fK) := by
    intro x _
    have hx : (x : H) ∈ (Submodule.span ℂ (Set.range fK)).map K.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      change (x : H) ∈ Submodule.span ℂ (Set.range f)
      exact hSpan.symm ▸ x.property
    obtain ⟨y, hy, hxy⟩ := hx
    exact (show y = x from Subtype.ext hxy) ▸ hy
  let b := OrthonormalBasis.mk hOrthoK hSpanK
  refine ⟨b.repr.symm, fun z => ?_⟩
  have hCoe (i : I) : b i = fK i := congrFun (OrthonormalBasis.coe_mk hOrthoK hSpanK) i
  have hSum := congrArg K.subtype (b.sum_repr_symm z).symm
  simpa only [map_sum, map_smul, hCoe] using hSum

set_option maxHeartbeats 12000000 in
/-- The two reference-frame fragment bases give unitary coordinates for the
exact product ground span of the translated fragments. The coordinates use
the same translated products as the physical dipole source. -/
theorem exists_assignmentGroundBasisCoordinates {n : ℕ}
    (σ : Fin n → Bool) (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (c : Bool → Spatial) :
    let S := electronicRegionIndices (some ∘ σ) false
    let Y₁ := translate m₁ (c false) Z₁
    let Y₂ := translate m₂ (c true) Z₂
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Z₁ S.card))
    let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Z₂ (n - S.card)))
    ∀ (h₁ : FragmentBindingCondition m₁ Z₁ S.card)
      (h₂ : FragmentBindingCondition m₂ Z₂ (n - S.card))
      (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
      (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)),
    ∃ e : PiLp 2 (fun _ : I × J => ℂ) ≃ₗᵢ[ℂ] fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂,
      ∀ z, (e z).val = assignmentGroundProductSum σ c Finset.univ (fun i => z i)
        (fun ij => coulombGroundBasisFormOfBinding m₁ Z₁ h₁ ij.1)
        (fun ij => coulombGroundBasisFormOfBinding m₂ Z₂ h₂ ij.2) := by
  classical
  intro S Y₁ Y₂ I J h₁ h₂ hb₁ hb₂
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ Z₁ h₁ ij.1
  let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ Z₂ h₂ ij.2
  let a (i : I) := translateFermionL2 S.card (c false) (coulombGroundBasisVectorOfBinding m₁ Z₁ h₁ i)
  let b (j : J) := translateFermionL2 (n - S.card) (c true) (coulombGroundBasisVectorOfBinding m₂ Z₂ h₂ j)
  let f (ij : I × J) := spinorAmbientProduct S (a ij.1).val (b ij.2).val
  have hf (ij : I × J) : assignmentGroundProduct σ c (u ij) (v ij) = f ij := by
    change spinorAmbientProduct S
      (translateFermionL2 S.card (c false) (formEmbedding S.card (u ij))).val
      (translateFermionL2 (n - S.card) (c true) (formEmbedding (n - S.card) (v ij))).val = _
    have hu := formEmbedding_coulombGroundBasisFormOfBinding m₁ Z₁ h₁ ij.1
    have hv := formEmbedding_coulombGroundBasisFormOfBinding m₂ Z₂ h₂ ij.2
    exact congrArg₂ (fun a b => spinorAmbientProduct S
      (translateFermionL2 S.card (c false) a).val (translateFermionL2 (n - S.card) (c true) b).val) hu hv
  have ha : Orthonormal ℂ (fun i : I => (a i).val) :=
    orthonormal_basis_translated_ambient m₁ Z₁ h₁ (c false)
  have hb : Orthonormal ℂ (fun j : J => (b j).val) :=
    orthonormal_basis_translated_ambient m₂ Z₂ h₂ (c true)
  have hOrtho : Orthonormal ℂ f :=
    @orthonormal_assignment_ambientProduct n I J S (fun i => (a i).val) (fun j => (b j).val) ha hb
  have hfK (ij : I × J) : f ij ∈ K :=
    spinorAmbientProduct_mem_fullProductGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (x := a ij.1) (y := b ij.2)
      ((mem_coulombHamiltonianGroundEigenspace_translate_iff m₁ Z₁ (c false) _).mpr
        ((coulombGroundOrthonormalBasisOfBinding m₁ Z₁ h₁) ij.1).property)
      ((mem_coulombHamiltonianGroundEigenspace_translate_iff m₂ Z₂ (c true) _).mpr
        ((coulombGroundOrthonormalBasisOfBinding m₂ Z₂ h₂) ij.2).property)
  letI : FiniteDimensional ℂ K := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hRankK : Module.finrank ℂ K = Fintype.card (I × J) := by
    simp only [Fintype.card_prod, Fintype.card_fin, I, J]
    exact (finrank_productGroundSpan S m₁ Y₁ m₂ Y₂ hb₁ hb₂).trans
      (congrArg₂ Nat.mul (finrank_groundEigenspace_translate m₁ Z₁ (c false)).symm
        (finrank_groundEigenspace_translate m₂ Z₂ (c true)).symm)
  obtain ⟨e, he⟩ := exists_orthonormalFamilyCoordinates K f hOrtho hfK hRankK
  refine ⟨e, fun z => (he z).trans ?_⟩
  change (∑ ij, z ij • f ij) = ∑ ij, z ij • assignmentGroundProduct σ c (u ij) (v ij)
  exact Finset.sum_congr rfl fun ij _ => congrArg (fun x => z ij • x) (hf ij).symm


theorem finrank_groundEigenspace_of_isometry {k : ℕ} (m : Molecule)
    (Z Y : Configuration m) (t : FermionHilbertL2 k ≃ₗᵢ[ℂ] FermionHilbertL2 k)
    (ht : ∀ f, t f ∈ coulombHamiltonianGroundEigenspace m Y k ↔
      f ∈ coulombHamiltonianGroundEigenspace m Z k) :
    Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Z k) =
      Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Y k) := by
  let P := coulombHamiltonianGroundEigenspace m Z k
  have hMap : P.map t.toLinearMap = coulombHamiltonianGroundEigenspace m Y k := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (ht u).mpr hu
    · intro hx
      obtain ⟨u, rfl⟩ := t.surjective x
      exact ⟨u, (ht u).mp hx, rfl⟩
  let e := LinearIsometryEquiv.ofSurjective (t.toLinearIsometry.submoduleMap P)
    (t.toLinearMap.submoduleMap_surjective P)
  exact e.toLinearEquiv.finrank_eq.trans
    (congrArg (fun L : Submodule ℂ (FermionHilbertL2 k) => Module.finrank ℂ L) hMap)

private theorem orthonormal_basis_transported_ambient {k : ℕ} (m : Molecule)
    (Z : Configuration m) (hb : FragmentBindingCondition m Z k)
    (t : FermionHilbertL2 k ≃ₗᵢ[ℂ] FermionHilbertL2 k) :
    Orthonormal ℂ (fun i => (t (coulombGroundBasisVectorOfBinding m Z hb i)).val) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [show inner ℂ (t (coulombGroundBasisVectorOfBinding m Z hb i)).val
      (t (coulombGroundBasisVectorOfBinding m Z hb j)).val =
    inner ℂ (coulombGroundBasisVectorOfBinding m Z hb i) (coulombGroundBasisVectorOfBinding m Z hb j)
      from t.inner_map_map _ _]
  exact (orthonormal_iff_ite.mp (coulombGroundBasisVectorOfBinding_orthonormal m Z hb)) i j

set_option maxHeartbeats 12000000 in
/-- The original fragment bases, rotated and translated with their respective
fragments, give isometric coordinates of the exact product ground span. -/
theorem exists_assignmentRigidGroundBasisCoordinates {n : ℕ}
    (σ : Fin n → Bool) (m₁ : Molecule) (Z₁ : Configuration m₁)
    (m₂ : Molecule) (Z₂ : Configuration m₂) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (c : Bool → Spatial) :
    let S := electronicRegionIndices (some ∘ σ) false
    let Y₁ := translate m₁ (c false) (rotateConfiguration m₁ A Z₁)
    let Y₂ := translate m₂ (c true) (rotateConfiguration m₂ B Z₂)
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Z₁ S.card))
    let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Z₂ (n - S.card)))
    ∀ (h₁ : FragmentBindingCondition m₁ Z₁ S.card)
      (h₂ : FragmentBindingCondition m₂ Z₂ (n - S.card))
      (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
      (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)),
    ∃ e : PiLp 2 (fun _ : I × J => ℂ) ≃ₗᵢ[ℂ] fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂,
      ∀ z, (e z).val = assignmentGroundProductSum σ c Finset.univ (fun i => z i)
        (fun ij => rotateClosedForm S.card A (coulombGroundBasisFormOfBinding m₁ Z₁ h₁ ij.1))
        (fun ij => rotateClosedForm (n - S.card) B (coulombGroundBasisFormOfBinding m₂ Z₂ h₂ ij.2)) := by
  classical
  intro S Y₁ Y₂ I J h₁ h₂ hb₁ hb₂
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let u (ij : I × J) := rotateClosedForm S.card A (coulombGroundBasisFormOfBinding m₁ Z₁ h₁ ij.1)
  let v (ij : I × J) := rotateClosedForm (n - S.card) B (coulombGroundBasisFormOfBinding m₂ Z₂ h₂ ij.2)
  let t₁ := (rotateFermionL2 S.card A).trans (translateFermionL2Equiv S.card (c false))
  let t₂ := (rotateFermionL2 (n - S.card) B).trans (translateFermionL2Equiv (n - S.card) (c true))
  let a (i : I) := t₁ (coulombGroundBasisVectorOfBinding m₁ Z₁ h₁ i)
  let b (j : J) := t₂ (coulombGroundBasisVectorOfBinding m₂ Z₂ h₂ j)
  let f (ij : I × J) := spinorAmbientProduct S (a ij.1).val (b ij.2).val
  have hT₁ (x : FermionHilbertL2 S.card) : t₁ x ∈ coulombHamiltonianGroundEigenspace m₁ Y₁ S.card ↔
      x ∈ coulombHamiltonianGroundEigenspace m₁ Z₁ S.card :=
    (mem_coulombHamiltonianGroundEigenspace_translate_iff m₁ (rotateConfiguration m₁ A Z₁) (c false)
      (rotateFermionL2 S.card A x)).trans (mem_coulombHamiltonianGroundEigenspace_rotate_iff m₁ Z₁ A x)
  have hT₂ (x : FermionHilbertL2 (n - S.card)) :
      t₂ x ∈ coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card) ↔
      x ∈ coulombHamiltonianGroundEigenspace m₂ Z₂ (n - S.card) :=
    (mem_coulombHamiltonianGroundEigenspace_translate_iff m₂ (rotateConfiguration m₂ B Z₂) (c true)
      (rotateFermionL2 (n - S.card) B x)).trans (mem_coulombHamiltonianGroundEigenspace_rotate_iff m₂ Z₂ B x)
  have hf (ij : I × J) : assignmentGroundProduct σ c (u ij) (v ij) = f ij := by
    change spinorAmbientProduct S
      (translateFermionL2 S.card (c false) (formEmbedding S.card (u ij))).val
      (translateFermionL2 (n - S.card) (c true) (formEmbedding (n - S.card) (v ij))).val = _
    simp only [u, v, f, a, b, t₁, t₂, formEmbedding_rotateClosedForm,
      formEmbedding_coulombGroundBasisFormOfBinding, LinearIsometryEquiv.trans_apply]
    rfl
  have hOrtho : Orthonormal ℂ f := @orthonormal_assignment_ambientProduct n I J S
    (fun i => (a i).val) (fun j => (b j).val)
    (orthonormal_basis_transported_ambient m₁ Z₁ h₁ t₁) (orthonormal_basis_transported_ambient m₂ Z₂ h₂ t₂)
  have hfK (ij : I × J) : f ij ∈ K :=
    spinorAmbientProduct_mem_fullProductGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (x := a ij.1) (y := b ij.2)
      ((hT₁ _).mpr ((coulombGroundOrthonormalBasisOfBinding m₁ Z₁ h₁) ij.1).property)
      ((hT₂ _).mpr ((coulombGroundOrthonormalBasisOfBinding m₂ Z₂ h₂) ij.2).property)
  letI : FiniteDimensional ℂ K := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hRankK : Module.finrank ℂ K = Fintype.card (I × J) := by
    simp only [Fintype.card_prod, Fintype.card_fin, I, J]
    exact (finrank_productGroundSpan S m₁ Y₁ m₂ Y₂ hb₁ hb₂).trans
      (congrArg₂ Nat.mul (finrank_groundEigenspace_of_isometry m₁ Z₁ Y₁ t₁ hT₁).symm
        (finrank_groundEigenspace_of_isometry m₂ Z₂ Y₂ t₂ hT₂).symm)
  obtain ⟨e, he⟩ := exists_orthonormalFamilyCoordinates K f hOrtho hfK hRankK
  refine ⟨e, fun z => (he z).trans ?_⟩
  change (∑ ij, z ij • f ij) = ∑ ij, z ij • assignmentGroundProduct σ c (u ij) (v ij)
  exact Finset.sum_congr rfl fun ij _ => congrArg (fun x => z ij • x) (hf ij).symm

end Isomerization
