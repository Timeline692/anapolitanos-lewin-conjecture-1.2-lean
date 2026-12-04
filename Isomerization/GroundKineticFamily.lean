import Isomerization.FullProductCutoffGroundResidual
import Isomerization.OccupationSchurScales

open scoped InnerProductSpace BigOperators

noncomputable section
namespace Isomerization

/-- Combine exact weak sources for a family, retaining an explicit uniform
norm bound linear in the norm of the coefficients. -/
theorem exists_sum_weakResidual
    {ι G H : Type*} [Fintype ι] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : G →L[ℂ] H) (F : G →L⋆[ℂ] G →L[ℂ] ℂ) (T : G →L[ℂ] G) (u : ι → G)
    {K : ℝ} (h : ∀ i, ∃ b : H, ‖b‖ ≤ K ∧ ∀ w : G, F w (T (u i)) = inner ℂ (J w) b) :
    ∃ b : PiLp 2 (fun _ : ι => ℂ) → H,
      (∀ z, ‖b z‖ ≤ (Fintype.card ι : ℝ) * K * ‖z‖) ∧
      ∀ z w, F w (T (∑ i, z i • u i)) = inner ℂ (J w) (b z) := by
  classical
  choose b hb hWeak using h
  refine ⟨fun z => ∑ i, z i • b i, ?_, ?_⟩
  · intro z
    calc
      _ ≤ ∑ i, ‖z i • b i‖ := norm_sum_le Finset.univ _
      _ ≤ ∑ _ : ι, ‖z‖ * K := Finset.sum_le_sum fun i _ => by
        rw [norm_smul]
        exact mul_le_mul (PiLp.norm_apply_le z i) (hb i) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro z w
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, hWeak, smul_eq_mul]

variable {n : ℕ}

set_option maxHeartbeats 1300000 in
/-- At separated scales, every finite combination of the concrete product
ground lifts has one physical kinetic weak source with an inverse-fourth bound. -/
theorem exists_fullProductScaledGroundCutoff_family_weakResidual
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
        ∀ (u : I × J → fullProductFormDomain S),
          (∀ ij, fullProductAmbientEmbedding S (u ij) = spinorAmbientProduct S
            (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ ij.1).val
            (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ ij.2).val) →
          ∃ b : PiLp 2 (fun _ : I × J => ℂ) → FermionAmbientL2 n,
            (∀ z, ‖b z‖ ≤ ((Fintype.card (I × J) : ℝ) * A * ‖z‖) * r⁻¹ ^ 4) ∧
            ∀ z w, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w
              (fullProductScaledGroundBallFormCutoff S c₁ c₂ hR (∑ ij, z ij • u ij)) =
                inner ℂ (fullProductAmbientEmbedding S w) (b z) := by
  obtain ⟨a, M, ha, hM, hRes⟩ :=
    @exists_fullProductScaledGroundCutoff_exponential_weakResidual n m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  let A := 6 * M / (a ^ 3 * (4 / 5 : ℝ) ^ 4)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro c₁ c₂ r R hr hR hR₄ hscale
  dsimp only
  intro hb₁ hb₂ u hu
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let T := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
  have hEach (ij : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)) ×
      Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))) :
      ∃ b : FermionAmbientL2 n, ‖b‖ ≤ M / R * Real.exp (-a * R) ∧
        ∀ w : fullProductFormDomain S, F w (T (u ij)) = inner ℂ (fullProductAmbientEmbedding S w) b :=
    hRes c₁ c₂ hR hR₄ hb₁ hb₂ ij.1 ij.2 (u ij) (hu ij)
  obtain ⟨b, hB, hWeak⟩ := exists_sum_weakResidual (fullProductAmbientEmbedding S) F T u hEach
  refine ⟨b, ?_, hWeak⟩
  intro z
  have hRate := scaledCutoff_kineticResidual_le_inv_fourth ha hM hr (by norm_num) hscale
  exact (hB z).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRate (by positivity)) (norm_nonneg z)).trans_eq (by ring))

/-- A cutoff at relative distance at most one half from the identity
maps a coefficient vector of norm at most two to any unit cutoff vector. -/
theorem norm_coeff_le_two_of_cutoff_unit
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : X →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) (z : X)
    (hz : ‖T (V z)‖ = 1) (hclose : ‖T (V z) - V z‖ ≤ (1 / 2 : ℝ) * ‖V z‖) :
    ‖z‖ ≤ 2 := by
  have h := norm_sub_le (T (V z)) (T (V z) - V z)
  rw [sub_sub_cancel, hz] at h
  rw [V.norm_map] at h hclose
  linarith only [h, hclose]

set_option maxHeartbeats 850000 in
/-- Every product basis tensor has a lift in the full decoupled form domain. -/
theorem exists_fullProductGroundBasisFamilyLift
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)) :
    let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card))
    let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))
    ∃ u : I × J → fullProductFormDomain S, ∀ ij,
      fullProductAmbientEmbedding S (u ij) = spinorAmbientProduct S
        (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ ij.1).val
        (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ ij.2).val := by
  intro I J
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hLift := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  obtain ⟨L, hL, _⟩ := hLift
  let p (ij : I × J) : K :=
    ⟨spinorAmbientProduct S
      (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ ij.1).val
      (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ ij.2).val,
      Submodule.subset_span ⟨ij, rfl⟩⟩
  exact ⟨fun ij => L (p ij), fun ij => hL (p ij)⟩

end Isomerization

