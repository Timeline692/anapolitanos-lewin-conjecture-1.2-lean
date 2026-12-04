import Isomerization.FullDecoupledAmbientInverse

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

/-- The spinwise almost-everywhere formula determines the physical vector. -/
theorem fermionAmbientL2_eq_of_same_spinor_ae {n : ℕ} {x y : FermionAmbientL2 n}
    {ψ : Spins n → Positions n → ℂ}
    (hx : ∀ s, (x s : Positions n → ℂ) =ᵐ[volume] ψ s)
    (hy : ∀ s, (y s : Positions n → ℂ) =ᵐ[volume] ψ s) : x = y := by
  apply PiLp.ext
  intro s
  exact Lp.ext ((hx s).trans (hy s).symm)

set_option maxHeartbeats 1200000 in
/-- The full decoupled inverse is determined by its weak equation on the
physical complement, independently of the construction of the cutoff inverse. -/
theorem fullDecoupledGroundComplement_weakInverse_unique
    {n : ℕ} (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) {g : ℝ} (hg : 0 < g)
    (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let P₀ := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    ∀ U V : FermionAmbientL2 n →L[ℂ] Q,
      (∀ t (w : Q), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w.val (U t).val =
        inner ℂ (fullProductAmbientEmbedding S w.val) (t - P₀ t)) →
      (∀ t (w : Q), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w.val (V t).val =
        inner ℂ (fullProductAmbientEmbedding S w.val) (t - P₀ t)) → U = V := by
  intro E P₀ Q U V hU hV
  ext t : 1
  let q := U t - V t
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have hNull : F q.val q.val = 0 := by
    change F q.val ((U t).val - (V t).val) = 0
    rw [map_sub, hU t q, hV t q, sub_self]
  have hMass := (fullDecoupledGroundComplement_massGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hGap
    q.val q.property).trans_eq (congrArg Complex.re hNull)
  rw [Complex.zero_re, fullProductFormMass_eq_norm_sq_ambientEmbedding] at hMass
  have hNorm : ‖fullProductAmbientEmbedding S q.val‖ = 0 := by
    by_contra h
    exact (not_lt_of_ge hMass) (mul_pos hg (pow_pos (lt_of_le_of_ne (norm_nonneg _) (fun e => h e.symm)) 2))
  have hq : q.val = 0 := fullProductAmbientEmbedding_injective S
    ((norm_eq_zero.mp hNorm).trans (map_zero _).symm)
  exact sub_eq_zero.mp (Subtype.ext hq)

set_option maxHeartbeats 1600000 in
/-- The physical inverse pairing is the Hermitian decoupled form evaluated
on the two corresponding weak solutions. It applies to any pair of vectors
in the range of a linear dipole source. -/
theorem fullDecoupledAmbientReducedInverse_pairing_eq_form
    {n : ℕ} (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let P₀ := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := fullProductAmbientEmbedding S
    ∀ U : FermionAmbientL2 n →L[ℂ] Q,
      (∀ t (w : Q), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w.val (U t).val =
        inner ℂ (J w.val) (t - P₀ t)) →
      ∀ x y : FermionAmbientL2 n, inner ℂ x (J (U y).val) =
        fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (U x).val (U y).val := by
  intro E P₀ Q J U hU x y
  let K := twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let x₀ := fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (spinorL2ClusterSplit S x)
  have hIn : x₀ ∈ K := by
    change x₀ ∈ twoFragmentGroundTensorSubspaceOfBinding m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    rw [← range_fullProductGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂]
    exact ⟨spinorL2ClusterSplit S x, rfl⟩
  have hPerp : fullProductJointEmbedding S (U y).val ∈ Kᗮ := (U y).property
  have hOrth : inner ℂ (J (U y).val) (P₀ x) = 0 := by
    rw [← spinorL2ClusterSplit_inner S, spinorL2ClusterSplit_fullProductAmbientGroundProjection]
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hPerp x₀ hIn)
  have hInner : inner ℂ (J (U y).val) (x - P₀ x) = inner ℂ (J (U y).val) x := by
    rw [inner_sub_right, hOrth, sub_zero]
  calc
    inner ℂ x (J (U y).val) = conj (inner ℂ (J (U y).val) x) := (inner_conj_symm _ _).symm
    _ = conj (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (U y).val (U x).val) :=
      congrArg (starRingEnd ℂ) ((hU x (U y)).trans hInner).symm
    _ = fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (U x).val (U y).val :=
      fullDecoupledAtEnergyPair_hermitian m₁ Y₁ m₂ Y₂ S E (U y).val (U x).val

end Isomerization
