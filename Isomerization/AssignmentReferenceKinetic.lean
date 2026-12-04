import Isomerization.AssignmentGroundDipoleSource
import Isomerization.FullDecoupledAmbientInverse
import Isomerization.TranslatedCoulombGap
import Isomerization.GroundKineticSpan

open scoped InnerProductSpace BigOperators

noncomputable section
namespace Isomerization

variable {n : ℕ}

private theorem groundMinimizer_embedding_mem_eigenspace (m : Molecule) (Y : Configuration m)
    (u : sobolevGraphClosure n) (hu : IsClosedFragmentGroundMinimizer m Y n u) :
    formEmbedding n u ∈ coulombHamiltonianGroundEigenspace m Y n := by
  have hm : closedMass u = 1 := by rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  apply (mem_closedFragmentGroundSpace m Y n u).mp
  apply (mem_closedFragmentGroundSpace_iff_form_eq m Y u).mpr
  rw [hm, mul_one, closedFragmentEnergyForm_eq_trialEnergy_of_mass_one m Y n (coulombFormShift m n) u hm]
  exact hu.2

set_option maxHeartbeats 950000 in
/-- The product of any two physical ground eigenvectors lies in the
canonical product span; no compatibility of the chosen bases is needed. -/
theorem spinorAmbientProduct_mem_fullProductGroundSpan
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {x : FermionHilbertL2 S.card} {y : FermionHilbertL2 (n - S.card)}
    (hx : x ∈ coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)
    (hy : y ∈ coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)) :
    spinorAmbientProduct S x.val y.val ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := by
  let b₁ := coulombGroundOrthonormalBasisOfBinding m₁ Y₁ hb₁
  let b₂ := coulombGroundOrthonormalBasisOfBinding m₂ Y₂ hb₂
  let x' : coulombHamiltonianGroundEigenspace m₁ Y₁ S.card := ⟨x, hx⟩
  let y' : coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card) := ⟨y, hy⟩
  let a := fun i => (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val
  let b := fun j => (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val
  let X := spinorAmbientL2ToL2 S.card
  let Y := spinorAmbientL2ToL2 (n - S.card)
  let L := spinorL2ClusterSplit S
  let a' := fun i => X (a i)
  let b' := fun j => Y (b j)
  have hX : (∑ i, b₁.toBasis.repr x' i • a' i) = X x.val := by
    let f := X.toLinearMap.comp ((fermionL2Submodule S.card).subtype.comp
      (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card).subtype)
    have h := congrArg f (b₁.toBasis.sum_repr x')
    simpa only [map_sum, map_smul] using h
  have hY : (∑ j, b₂.toBasis.repr y' j • b' j) = Y y.val := by
    let f := Y.toLinearMap.comp ((fermionL2Submodule (n - S.card)).subtype.comp
      (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)).subtype)
    have h := congrArg f (b₂.toBasis.sum_repr y')
    simpa only [map_sum, map_smul] using h
  have hTensor : l2ProductTensor (X x.val) (Y y.val) ∈ l2ProductTensorSpan a' b' := by
    rw [← hX, ← hY]
    simp only [← l2ProductTensorRight_apply, map_sum, map_smul]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    rw [l2ProductTensorRight_apply, ← l2ProductTensorLeft_apply, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul, l2ProductTensorLeft_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j), rfl⟩)
  have hMap := ambientTensorSpan_map_clusterSplit S a b
  have hMem : L (spinorAmbientProduct S x.val y.val) ∈ (ambientTensorSpan S a b).map L.toLinearMap := by
    rw [hMap, spinorL2ClusterSplit_product]
    exact hTensor
  obtain ⟨f, hf, heq⟩ := hMem
  exact (L.injective heq) ▸ hf

set_option maxHeartbeats 1200000 in
/-- The reference family used to define the dipole source lies in the very
same translated ground span as the kinetic weak residual. -/
theorem assignmentGroundProductSum_mem_translated_fullProductGroundSpan
    {ι : Type*} (σ : Fin n → Bool) (c : Bool → Spatial) (I : Finset ι) (z : ι → ℂ)
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hu : ∀ i ∈ I, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ i ∈ I, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v i)) :
    let S := electronicRegionIndices (some ∘ σ) false
    let Y₁ := translate m₁ (c false) Z₁
    let Y₂ := translate m₂ (c true) Z₂
    ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)),
      assignmentGroundProductSum σ c I z u v ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := by
  intro S Y₁ Y₂ hb₁ hb₂
  unfold assignmentGroundProductSum
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  have h₁ := (mem_coulombHamiltonianGroundEigenspace_translate_iff m₁ Z₁ (c false)
    (formEmbedding S.card (u i))).mpr (groundMinimizer_embedding_mem_eigenspace m₁ Z₁ (u i) (hu i hi))
  have h₂ := (mem_coulombHamiltonianGroundEigenspace_translate_iff m₂ Z₂ (c true)
    (formEmbedding (n - S.card) (v i))).mpr (groundMinimizer_embedding_mem_eigenspace m₂ Z₂ (v i) (hv i hi))
  exact spinorAmbientProduct_mem_fullProductGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ h₁ h₂

private theorem finrank_shared_fragment_eigenspace_translate (m : Molecule) (Z : Configuration m) (c : Spatial) :
    Module.finrank ℂ (coulombHamiltonianGroundEigenspace m (translate m c Z) n) =
      Module.finrank ℂ (coulombHamiltonianGroundEigenspace m Z n) := by
  let e := (translateFermionL2Equiv n c).toLinearEquiv
  let K := coulombHamiltonianGroundEigenspace m Z n
  have hm : K.map e.toLinearMap = coulombHamiltonianGroundEigenspace m (translate m c Z) n := by
    ext f
    obtain ⟨g, rfl⟩ := e.surjective f
    constructor
    · rintro ⟨v, hv, heq⟩
      have hvg : v = g := e.injective heq
      exact (mem_coulombHamiltonianGroundEigenspace_translate_iff m Z c g).mpr (hvg ▸ hv)
    · intro hg
      exact ⟨g, (mem_coulombHamiltonianGroundEigenspace_translate_iff m Z c g).mp hg, rfl⟩
  rw [← hm]
  exact e.finrank_map_eq K

set_option maxHeartbeats 1700000 in
/-- The translated reference vector defining the dipole source admits the
same physical kinetic weak residual, with a uniform reference-rank bound. -/
theorem exists_assignmentGroundProductSum_kineticResidual
    {ι : Type*} (σ : Fin n → Bool) (I : Finset ι)
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ m₁.electrons)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ m₂.electrons)
    (hu : ∀ i ∈ I, IsClosedFragmentGroundMinimizer m₁ Z₁ _ (u i))
    (hv : ∀ i ∈ I, IsClosedFragmentGroundMinimizer m₂ Z₂ _ (v i)) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∃ K ≥ (0 : ℝ), ∀ (c : Bool → Spatial) (z : ι → ℂ) {r R : ℝ}, 0 < r → ∀ (hR : 0 < R),
      4 ≤ R → (4 / 5 : ℝ) * r ≤ R →
      let Y₁ := translate m₁ (c false) Z₁
      let Y₂ := translate m₂ (c true) Z₂
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      let x := assignmentGroundProductSum σ c I z u v
      ∃ p : fullProductFormDomain S, ∃ b : FermionAmbientL2 n,
        fullProductAmbientEmbedding S p = x ∧ ‖b‖ ≤ (K * ‖x‖) * r⁻¹ ^ 4 ∧
        ∀ w, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w
          (fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p) =
            inner ℂ (fullProductAmbientEmbedding S w) b := by
  intro S
  obtain ⟨A, hA, hKin⟩ := @exists_fullProductScaledGroundCutoff_span_weakResidual n m₁ Z₁ m₂ Z₂ S
    hn₁ hZ₁ hn₂ hZ₂
  let d₁ := Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Z₁ S.card)
  let d₂ := Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Z₂ (n - S.card))
  let K : ℝ := (d₁ * d₂ : ℕ) * A
  refine ⟨K, mul_nonneg (Nat.cast_nonneg _) hA, ?_⟩
  intro c z r R hr hR hR₄ hScale
  dsimp only
  let Y₁ := translate m₁ (c false) Z₁
  let Y₂ := translate m₂ (c true) Z₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
  let x := assignmentGroundProductSum σ c I z u v
  let D := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hX : x ∈ D := assignmentGroundProductSum_mem_translated_fullProductGroundSpan σ c I z
    m₁ Z₁ m₂ Z₂ u v hu hv hb₁ hb₂
  obtain ⟨L, hL, _⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let p := L ⟨x, hX⟩
  have hp : fullProductAmbientEmbedding S p = x := hL ⟨x, hX⟩
  have hpD : fullProductAmbientEmbedding S p ∈ D := hp.symm ▸ hX
  obtain ⟨b, hb, hWeak⟩ := hKin (c false) (c true) hr hR hR₄ hScale hb₁ hb₂ p hpD
  have hd₁ : Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card) = d₁ :=
    finrank_shared_fragment_eigenspace_translate m₁ Z₁ (c false)
  have hd₂ : Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)) = d₂ :=
    finrank_shared_fragment_eigenspace_translate m₂ Z₂ (c true)
  refine ⟨p, b, hp, ?_, hWeak⟩
  dsimp only at hb
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hd₁, hd₂, hp] at hb
  exact hb

end Isomerization

