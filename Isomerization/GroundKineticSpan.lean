import Isomerization.GroundKineticFamily

open scoped InnerProductSpace BigOperators

noncomputable section
namespace Isomerization

variable {n : ℕ}

private theorem exists_orthonormalSpan_coefficients
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]
    (e : ι → H) (he : Orthonormal ℂ e) (p : Submodule.span ℂ (Set.range e)) :
    ∃ z : PiLp 2 (fun _ : ι => ℂ), (∑ i, z i • e i) = p.val ∧ ‖z‖ = ‖p‖ := by
  let A := Fintype.linearCombination ℂ e
  have hp : p.val ∈ LinearMap.range A := by
    rw [show LinearMap.range A = _ from Fintype.range_linearCombination _ _]
    exact p.property
  obtain ⟨q, hq⟩ := hp
  let z : PiLp 2 (fun _ : ι => ℂ) := WithLp.toLp 2 q
  have hSum : (∑ i, z i • e i) = p.val := hq
  refine ⟨z, hSum, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  have h := congrArg Complex.re (he.inner_sum (fun i => z i) (fun i => z i) Finset.univ)
  have hpNorm : (inner ℂ p.val p.val).re = ‖p‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) p.val
  rw [hSum, hpNorm] at h
  simp only [Complex.re_sum, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at h
  exact h.symm

/-- Fixed coefficient coordinates for the canonical product ground span,
with the coefficient norm exactly the physical norm. -/
theorem exists_fullProductGroundSpan_coefficients
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂) :
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card))
    let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))
    ∃ z : PiLp 2 (fun _ : I × J => ℂ),
      (∑ ij, z ij • spinorAmbientProduct S (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ ij.1).val
        (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ ij.2).val) = p.val ∧ ‖z‖ = ‖p‖ := by
  intro I J
  let a := fun i : I => (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val
  let b := fun j : J => (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val
  let e := fun ij : I × J => spinorAmbientProduct S (a ij.1) (b ij.2)
  have ha : Orthonormal ℂ a := coulombGroundBasisVectorOfBinding_orthonormal m₁ Y₁ hb₁
  have hb : Orthonormal ℂ b := coulombGroundBasisVectorOfBinding_orthonormal m₂ Y₂ hb₂
  have he : Orthonormal ℂ e := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (spinorAmbientProduct S (a i.1) (b i.2)) (spinorAmbientProduct S (a j.1) (b j.2)) = _
    rw [spinorAmbientProduct_inner, (orthonormal_iff_ite.mp ha), (orthonormal_iff_ite.mp hb)]
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]
  exact exists_orthonormalSpan_coefficients e he p

set_option maxHeartbeats 1550000 in
/-- The kinetic cutoff estimate holds for every vector in the ambient
ground span, so it can be used with any physical choice of basis. -/
theorem exists_fullProductScaledGroundCutoff_span_weakResidual
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ A ≥ (0 : ℝ), ∀ (c₁ c₂ : Spatial) {r R : ℝ}, 0 < r → ∀ (hR : 0 < R),
      4 ≤ R → (4 / 5 : ℝ) * r ≤ R →
      let Y₁ := translate m₁ c₁ Z₁
      let Y₂ := translate m₂ c₂ Z₂
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)),
        let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card))
        let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))
        ∀ (u : fullProductFormDomain S),
          fullProductAmbientEmbedding S u ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ →
          ∃ b : FermionAmbientL2 n,
            ‖b‖ ≤ ((Fintype.card (I × J) : ℝ) * A * ‖fullProductAmbientEmbedding S u‖) * r⁻¹ ^ 4 ∧
            ∀ w, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w
              (fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u) =
                inner ℂ (fullProductAmbientEmbedding S w) b := by
  obtain ⟨A, hA, hFam⟩ :=
    @exists_fullProductScaledGroundCutoff_family_weakResidual n m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  refine ⟨A, hA, ?_⟩
  intro c₁ c₂ r R hr hR hR₄ hScale
  dsimp only
  intro hb₁ hb₂ u hu
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := ⟨fullProductAmbientEmbedding S u, hu⟩
  obtain ⟨z, hz, hnorm⟩ := exists_fullProductGroundSpan_coefficients m₁ Y₁ m₂ Y₂ S hb₁ hb₂ p
  obtain ⟨v, hv⟩ := exists_fullProductGroundBasisFamilyLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  obtain ⟨b, hb, hWeak⟩ := hFam c₁ c₂ hr hR hR₄ hScale hb₁ hb₂ v hv
  have hSum : (∑ ij, z ij • v ij) = u := by
    apply fullProductAmbientEmbedding_injective S
    simp only [map_sum, map_smul, hv]
    exact hz
  have hZ : ‖z‖ = ‖fullProductAmbientEmbedding S u‖ := hnorm
  refine ⟨b z, (hb z).trans_eq ?_, ?_⟩
  · exact congrArg (fun t : ℝ => ((_ : ℝ) * A * t) * r⁻¹ ^ 4) hZ
  · intro w
    have hh := hWeak z w
    rw [hSum] at hh
    exact hh

end Isomerization

