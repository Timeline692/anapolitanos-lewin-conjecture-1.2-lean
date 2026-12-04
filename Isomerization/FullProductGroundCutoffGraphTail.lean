import Isomerization.FullProductCutoffLowEnergy
import Isomerization.FullProductGroundCutoffTail
import Isomerization.FullDecoupledGroundGraphApproximation

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 5000000 in
/-- The scaled ball cutoff approximates an actual normalized product ground
state in graph norm, with constants independent of the cluster translations. -/
theorem exists_fullProductScaledGroundBallFormCutoff_graph_error
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R), 1 ≤ R →
      ∀ (hb₁ : FragmentBindingCondition m₁ (translate m₁ c₁ Z₁) S.card)
        (hb₂ : FragmentBindingCondition m₂ (translate m₂ c₂ Z₂) (n - S.card))
        (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (translate m₁ c₁ Z₁) S.card)))
        (j : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (translate m₂ c₂ Z₂) (n - S.card))))
        (u : fullProductFormDomain S),
      fullProductAmbientEmbedding S u = spinorAmbientProduct S
        (coulombGroundBasisVectorOfBinding m₁ (translate m₁ c₁ Z₁) hb₁ i).val
        (coulombGroundBasisVectorOfBinding m₂ (translate m₂ c₂ Z₂) hb₂ j).val →
      ‖fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u - u‖ ≤ M * Real.exp (-a * R) := by
  obtain ⟨a₁, M₁, ha₁, hM₁, hEnergy⟩ := exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_excess_le
    m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  obtain ⟨a₂, M₂, ha₂, hM₂, hTail⟩ := exists_fullProductAmbientGroundSpan_scaledCutoff_error
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  let a := min (a₁ / 2) a₂
  let E₀ := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  let β := max (E₀ + (fullDecoupledFormShift m₁ m₂ n + 1)) 0
  let C := 2 * (M₁ + β * M₂ ^ 2)
  have ha : 0 < a := lt_min (half_pos ha₁) ha₂
  have hβ : 0 ≤ β := le_max_right _ _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨a, Real.sqrt C, ha, Real.sqrt_nonneg _, fun c₁ c₂ R hR hLarge hb₁ hb₂ i j u hu => ?_⟩
  let Y₁ := translate m₁ c₁ Z₁
  let Y₂ := translate m₂ c₂ Z₂
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let J := fullProductAmbientEmbedding S
  let F := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
  let v := coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i
  let w := coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ j
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have hE : E = E₀ := by dsimp [E, E₀, fullProductGroundEnergy, Y₁, Y₂]; rw [fragmentGroundEnergy_translate, fragmentGroundEnergy_translate]
  have hp : J u ∈ fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ :=
    Submodule.subset_span ⟨(i, j), hu.symm⟩
  have hNull : ∀ ψ, B ψ u = 0 := by
    obtain ⟨A, hA, hWeak, _⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := ⟨J u, hp⟩
    have heq : A p = u := fullProductAmbientEmbedding_injective S (hA p)
    simpa only [heq] using hWeak p
  have hvEmb := formEmbedding_coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i
  have hwEmb := formEmbedding_coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ j
  have huv : J u = spinorAmbientProduct S (formEmbedding S.card v).val (formEmbedding (n - S.card) w).val := by
    rw [hvEmb, hwEmb]
    exact hu
  have hv := isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i
  have hw := isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ j
  have hNorm : ‖J u‖ = 1 := by
    rw [huv, ← (spinorL2ClusterSplit S).norm_map, spinorL2ClusterSplit_product, norm_l2ProductTensor,
      LinearIsometry.norm_map, LinearIsometry.norm_map]
    exact (congrArg₂ (· * ·) hv.1 hw.1).trans (one_mul _)
  have hPhys : ‖J (F u) - J u‖ ≤ M₂ * Real.exp (-a₂ * R) := by
    change ‖fullProductAmbientEmbedding S (fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u) - J u‖ ≤ _
    rw [fullProductScaledGroundBallFormCutoff_ambient]
    let p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := ⟨J u, hp⟩
    have h := hTail c₁ c₂ hR hb₁ hb₂ p
    change _ ≤ _ * ‖J u‖ at h
    rwa [hNorm, mul_one] at h
  have hap : a ≤ a₂ := min_le_right _ _
  have hae : 2 * a ≤ a₁ := by have h := min_le_left (a₁ / 2) a₂; linarith only [h]
  have hPhys' : ‖J (F u) - J u‖ ≤ M₂ * Real.exp (-a * R) := hPhys.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hap hR.le])) hM₂)
  have hEterm : (B (F u) (F u)).re ≤ M₁ * Real.exp (-2 * a * R) := calc
    _ ≤ M₁ / R ^ 2 * Real.exp (-a₁ * R) := hEnergy c₁ c₂ hR v w u hv hw huv
    _ ≤ _ := mul_le_mul (div_le_self hM₁ (by nlinarith only [mul_nonneg (sub_nonneg.mpr hLarge) (by linarith only [hLarge] : 0 ≤ R + 1)]))
      (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hae hR.le]))
      (Real.exp_nonneg _) hM₁
  have hSq : Real.exp (-a * R) ^ 2 = Real.exp (-2 * a * R) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hPhysSq := pow_le_pow_left₀ (norm_nonneg _) hPhys' 2
  rw [mul_pow, hSq] at hPhysSq
  have hGraph := norm_fullDecoupledGraph_sub_ground_sq_le m₁ Y₁ m₂ Y₂ S E u (F u) hNull
  have hβeq : max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0 = β := by rw [hE]
  rw [hβeq] at hGraph
  change ‖F u - u‖ ^ 2 ≤ 2 * ((B (F u) (F u)).re + β * ‖J (F u) - J u‖ ^ 2) at hGraph
  change ‖F u - u‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hC, hSq]
  refine hGraph.trans ((mul_le_mul_of_nonneg_left (add_le_add hEterm
    (mul_le_mul_of_nonneg_left hPhysSq hβ)) zero_le_two).trans_eq ?_)
  dsimp only [C]
  ring

end Isomerization
