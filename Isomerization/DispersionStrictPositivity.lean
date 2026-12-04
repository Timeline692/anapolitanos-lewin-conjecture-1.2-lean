import Isomerization.FullProductSourceProjection
import Isomerization.FullProductMultipliers
import Isomerization.GroundDipoleSourceTail
import Isomerization.GroundKineticSpan
import Isomerization.AssignmentReferenceKinetic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology InnerProductSpace ComplexConjugate

noncomputable section
namespace Isomerization

set_option maxHeartbeats 5000000 in
/-- A nonzero projected force in the physical product space has strictly
positive pairing with its full reduced Coulomb weak solution. -/
theorem fullDecoupledReducedWeakSolution_pairing_pos_of_complement
    {n : ℕ} (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (f : FermionAmbientL2 n) (hf : f ∈ fullProductPhysicalSpace S) :
    let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := fullProductAmbientEmbedding S
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    ∀ u : fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂,
      (∀ v : fullProductFormDomain S, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v u.val =
        inner ℂ (J v) (f - P f)) →
      f - P f ≠ 0 → 0 < (inner ℂ f (J u.val)).re := by
  intro P J E u hWeak hfNonzero
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let I := fullProductFormEmbedding S
  let f₀ := f - P f
  letI : FiniteDimensional ℂ K := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  have hP : P = K.starProjection := fullProductAmbientGroundProjection_eq_starProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hPMem : P f ∈ K := by rw [hP]; exact K.starProjection_apply_mem f
  obtain ⟨L, hL, _, _⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hPPhysical : P f ∈ fullProductPhysicalSpace S := by
    let k : K := ⟨P f, hPMem⟩
    have h := (I (L k)).property
    change J (L k) ∈ fullProductPhysicalSpace S at h
    rw [hL k] at h
    exact h
  have hf₀ : f₀ ∈ fullProductPhysicalSpace S := Submodule.sub_mem _ hf hPPhysical
  have hu : u.val ≠ 0 := by
    intro hZero
    have hAll (v : fullProductFormDomain S) : inner ℂ (J v) f₀ = 0 := by
      have h := hWeak v
      rw [hZero, map_zero] at h
      exact h.symm
    have hSelf : inner ℂ f₀ f₀ = 0 := by
      refine (fullProductFormEmbedding_denseRange S).induction_on
        (p := fun v : fullProductPhysicalSpace S => inner ℂ v.val f₀ = 0) ⟨f₀, hf₀⟩ ?_ hAll
      exact isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const
    exact hfNonzero ((inner_self_eq_zero (𝕜 := ℂ)).mp hSelf)
  have hJu : J u.val ≠ 0 := by
    intro hZero
    exact hu (fullProductAmbientEmbedding_injective S (hZero.trans (map_zero J).symm))
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledTwoFragmentEnergy_ge_productGroundDefect m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hLower : g * fullProductFormMass S u.val ≤ (F u.val u.val).re :=
    fullDecoupledGroundComplement_massGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ hGap u.val u.property
  rw [fullProductFormMass_eq_norm_sq_ambientEmbedding] at hLower
  have hPositive : 0 < (F u.val u.val).re := (mul_pos hg (sq_pos_of_pos (norm_pos_iff.mpr hJu))).trans_le hLower
  have hOrtho : J u.val ∈ Kᗮ := fullProductAmbientEmbedding_mem_groundOrthogonal m₁ Y₁ m₂ Y₂ S hb₁ hb₂ u
  have hLeftZero : inner ℂ (P f) (J u.val) = 0 := (Submodule.mem_orthogonal K _).mp hOrtho _ hPMem
  have hRightZero : inner ℂ (J u.val) (P f) = 0 := by rw [← inner_conj_symm, hLeftZero, map_zero]
  have hTest := hWeak u.val
  change F u.val u.val = _ at hTest
  rw [inner_sub_right, hRightZero, sub_zero] at hTest
  rw [← inner_conj_symm, Complex.conj_re, ← hTest]
  exact hPositive

/-- A finite nonzero space of spinors cannot be invariant under real
multiplication if every level set of the multiplier has measure zero. -/
theorem exists_ambientMultiplier_source_outside_finite_groundSpan
    {n : ℕ} (K : Submodule ℂ (FermionAmbientL2 n)) [FiniteDimensional ℂ K] [Nontrivial K]
    (φ : Positions n → ℝ) (hLevel : ∀ a : ℝ, ∀ᵐ x ∂volume, φ x ≠ a)
    (W : K →ₗ[ℂ] FermionAmbientL2 n)
    (hW : ∀ q s, (W q s : Positions n → ℂ) =ᵐ[volume] fun x => φ x • q.val s x) :
    ∃ q : K, W q ∉ K := by
  by_contra! hInvariant
  let T : Module.End ℂ K := W.codRestrict K hInvariant
  obtain ⟨μ, hμ⟩ := T.exists_eigenvalue
  obtain ⟨q, hq⟩ := hμ.exists_hasEigenvector
  obtain ⟨hEig, hqNe⟩ := Module.End.hasEigenvector_iff.mp hq
  have hWq : W q = μ • q.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hEig)
  have hEach (s : Spins n) : q.val s = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hW q s, Lp.coeFn_smul μ (q.val s), hLevel μ.re] with x hw hs hx
    have he := congrArg (fun v : FermionAmbientL2 n => v s x) hWq
    simp only [PiLp.smul_apply] at he
    change W q s x = (μ • q.val s) x at he
    rw [hw, hs] at he
    simp only [Complex.real_smul, smul_eq_mul, Pi.smul_apply] at he
    have hNonzero : (φ x : ℂ) ≠ μ := fun h => hx (congrArg Complex.re h)
    have he' : ((φ x : ℂ) - μ) * q.val s x = 0 := by rw [sub_mul, he, sub_self]
    exact (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hNonzero)
  exact hqNe (Subtype.ext (PiLp.ext hEach))

/-- A smooth block-symmetric multiplier of a product graph state is physical
whenever its ambient representative has an exponential L² moment. -/
theorem fullProductPhysicalSpace_mem_of_smoothMultiplier_exponential
    {n : ℕ} (S : Finset (Fin n)) (φ : Positions n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hPerm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, φ (x ∘ p) = φ x)
    (u : fullProductFormDomain S) (f : FermionAmbientL2 n)
    (hf : ∀ s, (f s : Positions n → ℂ) =ᵐ[volume] fun x => φ x • fullProductAmbientEmbedding S u s x)
    {r : ℝ} (hr : 0 < r) (hExp : ∀ s, MemLp (fun x => Real.exp (r * ‖x - 0‖) • f s x) 2 volume) :
    f ∈ fullProductPhysicalSpace S := by
  have hCutPhysical {R : ℝ} (hR : 0 < R) :
      scaledProductPhysicalCutoff 0 R f ∈ fullProductPhysicalSpace S := by
    let g (x : Positions n) := scaledProductBallCutoff 0 R x * φ x
    have hg : ContDiff ℝ ∞ g := (scaledProductBallCutoff_contDiff 0 R).mul hφ
    have hCompact : HasCompactSupport g := (scaledProductBallCutoff_compact 0 hR).mul_right
    have hgPerm (p : Equiv.Perm (Fin n)) (hp : ∀ i, p i ∈ S ↔ i ∈ S) (x : Positions n) :
        g (x ∘ p) = g x := by
      dsimp only [g]
      rw [scaledProductBallCutoff_perm 0 R p (fun _ => rfl) x, hPerm p hp x]
    obtain ⟨A, hA⟩ := hCompact.exists_bound_of_continuous hg.continuous
    have hBound (p : Fin n × Fin 3) : ∃ C : ℝ, ∀ x, ‖cutoffSlope g p.1 p.2 x‖ ≤ C :=
      (hCompact.fderiv_apply ℝ (coordinateDirection p.1 p.2)).exists_bound_of_continuous
        (cutoffSlope_contDiff hg p.1 p.2).continuous
    choose C hC using hBound
    let D := ∑ p, ‖C p‖
    have hD (x : Positions n) (i : Fin n) (j : Fin 3) : ‖cutoffSlope g i j x‖ ≤ D :=
      (hC (i, j) x).trans ((le_abs_self (C (i, j))).trans
        (Finset.single_le_sum (fun p _ => norm_nonneg (C p)) (Finset.mem_univ (i, j))))
    let w := fullProductScalarMultiplier S g hg hgPerm hA hD u
    have hRep : scaledProductPhysicalCutoff 0 R f = fullProductAmbientEmbedding S w := by
      apply PiLp.ext
      intro s
      apply Lp.ext
      filter_upwards [ambientScaledProductBallCutoff_ae 0 R f s, hf s,
        fullProductScalarMultiplier_ambientEmbedding_ae S g hg hgPerm hA hD u s] with x hCut hx hGraph
      rw [hCut, hx, hGraph]
      exact (mul_smul _ _ _).symm
    rw [hRep]
    exact (fullProductFormEmbedding S w).property
  have hClosed : IsClosed (fullProductPhysicalSpace S : Set (FermionAmbientL2 n)) :=
    Submodule.isClosed_topologicalClosure _
  change f ∈ (fullProductPhysicalSpace S : Set (FermionAmbientL2 n))
  rw [← hClosed.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let B := (32 / r) * ‖ambientExponentialL2 0 r f hExp‖
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let R := B / ε + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hScaling : R * ε = B + ε := by dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
  refine ⟨scaledProductPhysicalCutoff 0 R f, hCutPhysical hR, ?_⟩
  rw [dist_eq_norm]
  have hError : ‖f - scaledProductPhysicalCutoff 0 R f‖ ≤ B / R :=
    (norm_sub_scaledProductPhysicalCutoff_le_inv_radius 0 f hR hr hExp).trans_eq (by dsimp only [B]; ring)
  exact hError.trans_lt ((div_lt_iff₀ hR).mpr (by rw [mul_comm ε R, hScaling]; linarith only [hε]))

/-- The actual double-dipole multiplier in the full product coordinates
with the two fragment centers at the origin. -/
def productDipoleMultiplier {n : ℕ} (S : Finset (Fin n)) (e d₁ d₂ : Spatial)
    (x : Positions n) : ℝ :=
  electronicDipoleInteraction e d₁ d₂ (electronicClusterFinSplit S x)

theorem contDiff_productDipoleMultiplier {n : ℕ} (S : Finset (Fin n)) (e d₁ d₂ : Spatial) :
    ContDiff ℝ ∞ (productDipoleMultiplier S e d₁ d₂) := by
  have hLeft (i : Fin S.card) : ContDiff ℝ ∞ (fun x => (electronicClusterFinSplit S x).1 i) := by
    have he (x : Positions n) : (electronicClusterFinSplit S x).1 i = x ((clusterInsideIndex S).symm i) := by
      simpa only [Equiv.apply_symm_apply] using electronicClusterFinSplit_left S x ((clusterInsideIndex S).symm i)
    simpa only [he] using (contDiff_apply ℝ Spatial (n := ∞) (((clusterInsideIndex S).symm i : S) : Fin n))
  have hRight (i : Fin (n - S.card)) : ContDiff ℝ ∞ (fun x => (electronicClusterFinSplit S x).2 i) := by
    have he (x : Positions n) : (electronicClusterFinSplit S x).2 i = x ((clusterOutsideIndex S).symm i) := by
      simpa only [Equiv.apply_symm_apply] using electronicClusterFinSplit_right S x ((clusterOutsideIndex S).symm i)
    simpa only [he] using (contDiff_apply ℝ Spatial (n := ∞)
      (((clusterOutsideIndex S).symm i : {j : Fin n // j ∉ S}) : Fin n))
  have h₁ : ContDiff ℝ ∞ (fun x => d₁ - ∑ i, (electronicClusterFinSplit S x).1 i) :=
    contDiff_const.sub (ContDiff.sum fun i _ => hLeft i)
  have h₂ : ContDiff ℝ ∞ (fun x => d₂ - ∑ i, (electronicClusterFinSplit S x).2 i) :=
    contDiff_const.sub (ContDiff.sum fun i _ => hRight i)
  unfold productDipoleMultiplier electronicDipoleInteraction dipoleDipoleCoefficient
  exact (h₁.inner ℝ h₂).sub ((contDiff_const.mul (contDiff_const.inner ℝ h₁)).mul (contDiff_const.inner ℝ h₂))

theorem productDipoleMultiplier_blockPerm {n : ℕ} (S : Finset (Fin n)) (e d₁ d₂ : Spatial)
    (p : Equiv.Perm (Fin n)) (hp : ∀ i, p i ∈ S ↔ i ∈ S) (x : Positions n) :
    productDipoleMultiplier S e d₁ d₂ (x ∘ p) = productDipoleMultiplier S e d₁ d₂ x := by
  unfold productDipoleMultiplier
  rw [electronicClusterFinSplit_comp_perm S p hp x]
  unfold electronicDipoleInteraction
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (clusterPermInside S p hp) (electronicClusterFinSplit S x).1,
    Equiv.sum_comp (clusterPermOutside S p hp) (electronicClusterFinSplit S x).2]

theorem ae_productDipoleMultiplier_ne {n : ℕ} (S : Finset (Fin n))
    (hn : 0 < S.card) (hk : 0 < n - S.card) (e d₁ d₂ : Spatial) (he : ‖e‖ = 1) (a : ℝ) :
    ∀ᵐ x ∂volume, productDipoleMultiplier S e d₁ d₂ x ≠ a :=
  (measurePreserving_electronicClusterFinSplit S).quasiMeasurePreserving.ae
    (ae_electronicDipoleInteraction_ne hn hk e d₁ d₂ he a)

private theorem ambient_finset_sum_ae {n : ℕ} {ι : Type*} (I : Finset ι)
    (v : ι → FermionAmbientL2 n) (s : Spins n) (g : ι → Positions n → ℂ)
    (hg : ∀ i ∈ I, (v i s : Positions n → ℂ) =ᵐ[volume] g i) :
    (((∑ i ∈ I, v i) s) : Positions n → ℂ) =ᵐ[volume] fun x => ∑ i ∈ I, g i x := by
  classical
  revert hg
  induction I using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty, PiLp.zero_apply] using
        (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Positions n))))
  | insert i I hi ih =>
      intro hg
      rw [Finset.sum_insert hi]
      change (((v i s + (∑ j ∈ I, v j) s) : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] _
      filter_upwards [Lp.coeFn_add (v i s) ((∑ j ∈ I, v j) s), hg i (Finset.mem_insert_self _ _),
        ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))] with x hAdd hHead hTail
      rw [hAdd, Pi.add_apply, hHead, hTail, Finset.sum_insert hi]

set_option maxHeartbeats 3600000 in
/-- Multiplication by the actual double-dipole coefficient maps each
isolated ground tensor sum into the physical product Hilbert space. -/
theorem exists_physical_productDipole_source {n : ℕ}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn : 0 < S.card) (hk : 0 < n - S.card)
    (hnZ : S.card ≤ m₁.electrons) (hkZ : n - S.card ≤ m₂.electrons)
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (e d₁ d₂ : Spatial) (q : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :
    ∃ f ∈ fullProductPhysicalSpace S, ∀ s, (f s : Positions n → ℂ) =ᵐ[volume]
      fun x => productDipoleMultiplier S e d₁ d₂ x • q.val s x := by
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))
  let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ ij.1
  let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ ij.2
  let a (ij : I × J) := spinorAmbientProduct S (formEmbedding S.card (u ij)).val
    (formEmbedding (n - S.card) (v ij)).val
  obtain ⟨z, hz, _⟩ := exists_fullProductGroundSpan_coefficients m₁ Y₁ m₂ Y₂ S hb₁ hb₂ q
  have hSum : (∑ ij, z ij • a ij) = q.val := by
    simpa only [a, u, v, formEmbedding_coulombGroundBasisFormOfBinding] using hz
  obtain ⟨r, hr, hTail⟩ := exists_groundDipoleSource_scaledProductPhysicalCutoff_tail
    (ι := I × J) m₁ Y₁ m₂ Y₂ S hn hk hnZ hkZ
  obtain ⟨f, hf, hExp, _⟩ := hTail 0 e d₁ d₂ Finset.univ (fun ij => z ij) u v
    (fun ij _ => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ ij.1)
    (fun ij _ => isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ ij.2)
  let g (s : Spins n) (ij : I × J) (x : Positions n) :=
    let p := electronicClusterFinSplit S x
    let t := electronicClusterSpinSplit S s
    z ij * ((u ij).val (t.1, none) p.1 * (v ij).val (t.2, none) p.2)
  have hEach (s : Spins n) (ij : I × J) :
      ((z ij • a ij) s : Positions n → ℂ) =ᵐ[volume] g s ij := by
    filter_upwards [Lp.coeFn_smul (z ij) (a ij s), spinorAmbientProduct_ae S
      (formEmbedding S.card (u ij)).val (formEmbedding (n - S.card) (v ij)).val s] with x hScalar hTensor
    change (a ij s : Positions n → ℂ) x = _ at hTensor
    rw [PiLp.smul_apply, hScalar, Pi.smul_apply, hTensor]
    rfl
  have hGround (s : Spins n) : (q.val s : Positions n → ℂ) =ᵐ[volume] fun x => ∑ ij, g s ij x := by
    rw [← hSum]
    exact ambient_finset_sum_ae Finset.univ (fun ij => z ij • a ij) s (g s) (fun ij _ => hEach s ij)
  have hProduct (s : Spins n) : (f s : Positions n → ℂ) =ᵐ[volume]
      fun x => productDipoleMultiplier S e d₁ d₂ x • q.val s x := by
    filter_upwards [hf s, hGround s] with x h1 h2
    rw [h1, h2]
    simp only [groundDipoleSourceSpinor, sub_zero, productDipoleMultiplier, g]
  obtain ⟨L, hL, _, _⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hF : f ∈ fullProductPhysicalSpace S :=
    fullProductPhysicalSpace_mem_of_smoothMultiplier_exponential S (productDipoleMultiplier S e d₁ d₂)
      (contDiff_productDipoleMultiplier S e d₁ d₂) (productDipoleMultiplier_blockPerm S e d₁ d₂)
      (L q) f (by simpa only [hL q] using hProduct) hr hExp
  exact ⟨f, hF, hProduct⟩

private theorem nontrivial_fullProductAmbientGroundSpan_of_bound {n : ℕ}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hb₁ : FragmentBindingCondition m₁ Y₁ S.card)
    (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    Nontrivial (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) := by
  obtain ⟨a, ha, haEig⟩ := coulombHamiltonian_groundEigen_of_binding m₁ Y₁ hb₁
  obtain ⟨b, hb, hbEig⟩ := coulombHamiltonian_groundEigen_of_binding m₂ Y₂ hb₂
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let q : K := ⟨spinorAmbientProduct S a.val b.val,
    spinorAmbientProduct_mem_fullProductGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ haEig hbEig⟩
  have hNorm : ‖q.val‖ = 1 := by
    change ‖spinorAmbientProduct S a.val b.val‖ = 1
    rw [← (spinorL2ClusterSplit S).norm_map, spinorL2ClusterSplit_product, norm_l2ProductTensor,
      LinearIsometry.norm_map, LinearIsometry.norm_map]
    change ‖a‖ * ‖b‖ = 1
    rw [ha, hb, one_mul]
  refine ⟨⟨q, 0, fun hz => ?_⟩⟩
  have he : q.val = 0 := congrArg Subtype.val hz
  rw [he, norm_zero] at hNorm
  norm_num at hNorm

set_option maxHeartbeats 7000000 in
/-- For two bound fragments that both contain electrons, a normalized product
ground-space vector has strictly positive genuine dipole dispersion in every
unit direction. The source is the actual double-dipole multiplier, and the
inverse is any full decoupled weak inverse satisfying its projected equation. -/
theorem exists_positive_productDipoleDispersion_pairing {n : ℕ}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn : 0 < S.card) (hk : 0 < n - S.card)
    (hnZ : S.card ≤ m₁.electrons) (hkZ : n - S.card ≤ m₂.electrons)
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (e d₁ d₂ : Spatial) (he : ‖e‖ = 1) :
    let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let Q := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let P := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let J := fullProductAmbientEmbedding S
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    ∀ U : FermionAmbientL2 n →L[ℂ] Q,
      (∀ f (v : fullProductFormDomain S), fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v (U f).val =
        inner ℂ (J v) (f - P f)) →
      ∃ q : K, ‖q‖ = 1 ∧ ∃ f ∈ fullProductPhysicalSpace S,
        (∀ s, (f s : Positions n → ℂ) =ᵐ[volume] fun x => productDipoleMultiplier S e d₁ d₂ x • q.val s x) ∧
        0 < (inner ℂ f (J (U f).val)).re := by
  classical
  intro K Q P J E U hWeak
  letI : FiniteDimensional ℂ K := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  letI : Nontrivial K := nontrivial_fullProductAmbientGroundSpan_of_bound m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let φ := productDipoleMultiplier S e d₁ d₂
  choose f hfPhys hf using fun q : K =>
    exists_physical_productDipole_source m₁ Y₁ m₂ Y₂ S hn hk hnZ hkZ hb₁ hb₂ e d₁ d₂ q
  let W : K →ₗ[ℂ] FermionAmbientL2 n :=
    { toFun := f
      map_add' := fun p q => by
        apply PiLp.ext
        intro s
        apply Lp.ext
        filter_upwards [hf (p + q) s, hf p s, hf q s, Lp.coeFn_add (f p s) (f q s),
          Lp.coeFn_add (p.val s) (q.val s)] with x hLeft hp hq hFAdd hGAdd
        change f (p + q) s x = ((f p s) + (f q s)) x
        change f (p + q) s x = φ x • (p.val s + q.val s) x at hLeft
        rw [hLeft, hFAdd, hGAdd, Pi.add_apply, Pi.add_apply, hp, hq, smul_add]
      map_smul' := fun t q => by
        apply PiLp.ext
        intro s
        apply Lp.ext
        filter_upwards [hf (t • q) s, hf q s, Lp.coeFn_smul t (f q s), Lp.coeFn_smul t (q.val s)]
          with x hLeft hq hFSmul hGSmul
        change f (t • q) s x = (t • f q s) x
        change f (t • q) s x = φ x • (t • q.val s) x at hLeft
        rw [hLeft, hFSmul, hGSmul, Pi.smul_apply, Pi.smul_apply, hq]
        exact smul_comm (φ x) t (q.val s x) }
  obtain ⟨p, hpOut⟩ := exists_ambientMultiplier_source_outside_finite_groundSpan K φ
    (ae_productDipoleMultiplier_ne S hn hk e d₁ d₂ he) W hf
  have hpNe : p ≠ 0 := by
    intro hz
    exact hpOut (by rw [hz, map_zero]; exact K.zero_mem)
  let t : ℂ := (‖p‖⁻¹ : ℝ)
  let q := t • p
  have ht : t ≠ 0 := by
    change ((‖p‖⁻¹ : ℝ) : ℂ) ≠ 0
    exact_mod_cast (inv_ne_zero (norm_ne_zero_iff.mpr hpNe))
  have hqNorm : ‖q‖ = 1 := by
    change ‖((‖p‖⁻¹ : ℝ) : ℂ) • p‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg p)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpNe)]
  have hqOut : W q ∉ K := by
    intro h
    have h' := K.smul_mem t⁻¹ h
    change t⁻¹ • W (t • p) ∈ K at h'
    rw [map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul] at h'
    exact hpOut h'
  have hP : P = K.starProjection := fullProductAmbientGroundProjection_eq_starProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hForce : W q - P (W q) ≠ 0 := by
    intro hz
    have hMem : P (W q) ∈ K := by rw [hP]; exact K.starProjection_apply_mem _
    exact hqOut ((sub_eq_zero.mp hz).symm ▸ hMem)
  exact ⟨q, hqNorm, W q, hfPhys q, hf q,
    fullDecoupledReducedWeakSolution_pairing_pos_of_complement m₁ Y₁ m₂ Y₂ S hb₁ hb₂ (W q) (hfPhys q)
      (U (W q)) (hWeak (W q)) hForce⟩

end Isomerization
