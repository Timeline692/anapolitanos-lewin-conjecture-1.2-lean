import Isomerization.FullProductGroundCutoffGraphTail
import Isomerization.AmbientNestedCutoffResidual

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 2800000 in
/-- The wide cutoff commutator acts only on the graph error of the skinny cutoff. -/
theorem norm_scaledProductBallCutoffResidual_le_graph_error
    (S : Finset (Fin n)) (c₁ c₂ : Spatial) {R D L : ℝ} (hR : 0 < R) (hD₀ : 0 ≤ D) (hL₀ : 0 ≤ L)
    (u : fullProductFormDomain S) :
    let c : Positions n := fun i => if i ∈ S then c₁ else c₂
    let f := scaledProductBallCutoff c R
    ∀ (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D) (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L),
      ‖ambientCutoffResidual f (scaledProductBallCutoff_contDiff c R) hD hL u.val‖ ≤
        Real.sqrt (Fintype.card (Spins n)) *
          ((n : ℝ) * 3 * (2 * D + L) * ‖fullProductScaledGroundBallFormCutoff S c₁ c₂ (by positivity : 0 < R / 4) u - u‖) := by
  let c : Positions n := fun i => if i ∈ S then c₁ else c₂
  let f := scaledProductBallCutoff c R
  let r := R / 4
  have hr : 0 < r := by positivity
  let F := fullProductScaledGroundBallFormCutoff S c₁ c₂ hr
  dsimp only
  intro hD hL
  let A := ambientCutoffResidual f (scaledProductBallCutoff_contDiff c R) hD hL
  have hZero : A (F u).val = 0 :=
    ambientCutoffResidual_scaledProductBallCutoff_skinny_eq_zero c hR hD hL
      ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 c hr).1 u.val
  have heq : A (F u - u).val = - A u.val := by
    change A ((F u).val - u.val) = - A u.val
    rw [map_sub, hZero, zero_sub]
  have h := norm_ambientCutoffResidual_le f (scaledProductBallCutoff_contDiff c R)
    hD hL hD₀ hL₀ (F u - u).val
  change ‖A (F u - u).val‖ ≤ _ at h
  rw [heq, norm_neg] at h
  exact h

set_option maxHeartbeats 4200000 in
/-- For actual isolated ground products the kinetic cross term of the cutoff
is a physical source with an exponentially small norm. -/
theorem exists_fullProductScaledGroundCutoff_exponential_weakResidual
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R), 4 ≤ R →
      let Y₁ := translate m₁ c₁ Z₁
      let Y₂ := translate m₂ c₂ Z₂
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
        (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)))
        (j : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card))))
        (u : fullProductFormDomain S),
        fullProductAmbientEmbedding S u = spinorAmbientProduct S
          (coulombGroundBasisVectorOfBinding m₁ Y₁ hb₁ i).val
          (coulombGroundBasisVectorOfBinding m₂ Y₂ hb₂ j).val →
        ∃ b : FermionAmbientL2 n, ‖b‖ ≤ M / R * Real.exp (-a * R) ∧
          ∀ w : fullProductFormDomain S,
            fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w
              (fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u) = inner ℂ (fullProductAmbientEmbedding S w) b := by
  obtain ⟨a, M, ha, hM, hTail⟩ := exists_fullProductScaledGroundBallFormCutoff_graph_error
    m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  let hs := scaledProductBallCutoff_derivative_bounds n
  let D := hs.choose
  let L := hs.choose_spec.choose
  have hD₀ : 0 ≤ D := hs.choose_spec.choose_spec.1
  have hL₀ : 0 ≤ L := hs.choose_spec.choose_spec.2.1
  let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
  refine ⟨a / 4, C * M, by positivity, by positivity, ?_⟩
  intro c₁ c₂ R hR hR₄
  dsimp only
  intro hb₁ hb₂ i j u hu
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let c : Positions n := fun i => if i ∈ S then c₁ else c₂
  let f := scaledProductBallCutoff c R
  let hD := (hs.choose_spec.choose_spec.2.2 c hR).1
  let hL := (hs.choose_spec.choose_spec.2.2 c hR).2
  let hf := scaledProductBallCutoff_contDiff c R
  let A := ambientCutoffResidual f hf hD hL
  have hp : fullProductAmbientEmbedding S u ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ :=
    Submodule.subset_span ⟨(i, j), hu.symm⟩
  obtain ⟨G, hG, hNull, _⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := ⟨fullProductAmbientEmbedding S u, hp⟩
  have hEq : G p = u := fullProductAmbientEmbedding_injective S (hG p)
  have hWeak (w : fullProductFormDomain S) : fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w u =
      inner ℂ (fullProductAmbientEmbedding S w) (0 : FermionAmbientL2 n) := by
    rw [← hEq, hNull, inner_zero_right]
  refine ⟨A u.val, ?_, ?_⟩
  · have hr : 0 < R / 4 := by positivity
    have h1 : 1 ≤ R / 4 := by linarith only [hR₄]
    have hTailR := hTail c₁ c₂ hr h1 hb₁ hb₂ i j u hu
    have hBound := norm_scaledProductBallCutoffResidual_le_graph_error S c₁ c₂ hR
      (div_nonneg hD₀ hR.le) (div_nonneg hL₀ (sq_nonneg R)) u hD hL
    have hCurv : L / R ^ 2 ≤ L / R := by
      apply div_le_div_of_nonneg_left hL₀ hR
      nlinarith only [mul_nonneg hR.le (show 0 ≤ R - 1 by linarith only [hR₄])]
    calc
      _ ≤ _ := hBound
      _ ≤ Real.sqrt (Fintype.card (Spins n)) *
          ((n : ℝ) * 3 * (2 * (D / R) + L / R) * (M * Real.exp (-a * (R / 4)))) := by
        gcongr
      _ = _ := by dsimp only [C]; simp only [div_eq_mul_inv]; ring_nf
  · intro w
    have h := fullDecoupledAtEnergyPair_cutoff_weak S f hf (scaledProductBallCutoff_blockPerm S c₁ c₂ R)
      (scaledProductBallCutoff_norm_le_one c R) hD hL m₁ Y₁ m₂ Y₂ E u 0 hWeak w
    rw [map_zero, zero_add] at h
    exact h

end Isomerization
