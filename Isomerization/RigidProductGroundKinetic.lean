import Isomerization.RigidDecoupledCutoffEnergy
import Isomerization.RigidProductGroundCutoff
import Isomerization.AssignmentReferenceBasis

open scoped InnerProductSpace BigOperators

noncomputable section
namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 5000000 in
/-- The scaled ball cutoff approximates an actual normalized product ground
state in graph norm, with constants independent of the cluster translations. -/
theorem exists_fullProductScaledGroundBallFormCutoff_graph_error_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (A₁ A₂ : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R), 1 ≤ R →
      ∀ (hb₁ : FragmentBindingCondition m₁ (translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)) S.card)
        (hb₂ : FragmentBindingCondition m₂ (translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)) (n - S.card))
        (i : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)) S.card)))
        (j : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)) (n - S.card))))
        (u : fullProductFormDomain S),
      fullProductAmbientEmbedding S u = spinorAmbientProduct S
        (coulombGroundBasisVectorOfBinding m₁ (translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)) hb₁ i).val
        (coulombGroundBasisVectorOfBinding m₂ (translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)) hb₂ j).val →
      ‖fullProductScaledGroundBallFormCutoff S c₁ c₂ hR u - u‖ ≤ M * Real.exp (-a * R) := by
  obtain ⟨a₁, M₁, ha₁, hM₁, hEnergy⟩ := exists_fullDecoupledAtGroundPair_scaledGroundBallFormCutoff_excess_le_rigid_uniform
    m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  obtain ⟨a₂, M₂, ha₂, hM₂, hTail⟩ := exists_fullProductAmbientGroundSpan_scaledCutoff_error_rigid_uniform
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  let a := min (a₁ / 2) a₂
  let E₀ := fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S
  let β := max (E₀ + (fullDecoupledFormShift m₁ m₂ n + 1)) 0
  let C := 2 * (M₁ + β * M₂ ^ 2)
  have ha : 0 < a := lt_min (half_pos ha₁) ha₂
  have hβ : 0 ≤ β := le_max_right _ _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨a, Real.sqrt C, ha, Real.sqrt_nonneg _, fun A₁ A₂ c₁ c₂ R hR hLarge hb₁ hb₂ i j u hu => ?_⟩
  let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)
  let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let J := fullProductAmbientEmbedding S
  let F := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
  let v := coulombGroundBasisFormOfBinding m₁ Y₁ hb₁ i
  let w := coulombGroundBasisFormOfBinding m₂ Y₂ hb₂ j
  let B := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  have hE : E = E₀ := by simp only [E, E₀, Y₁, Y₂, fullProductGroundEnergy, fragmentGroundEnergy_translate,
    fragmentGroundEnergy_rotate]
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
    have h := hTail A₁ A₂ c₁ c₂ hR hb₁ hb₂ p
    change _ ≤ _ * ‖J u‖ at h
    rwa [hNorm, mul_one] at h
  have hap : a ≤ a₂ := min_le_right _ _
  have hae : 2 * a ≤ a₁ := by have h := min_le_left (a₁ / 2) a₂; linarith only [h]
  have hPhys' : ‖J (F u) - J u‖ ≤ M₂ * Real.exp (-a * R) := hPhys.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right hap hR.le])) hM₂)
  have hEterm : (B (F u) (F u)).re ≤ M₁ * Real.exp (-2 * a * R) := calc
    _ ≤ M₁ / R ^ 2 * Real.exp (-a₁ * R) := hEnergy A₁ A₂ c₁ c₂ hR v w u hv hw huv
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


set_option maxHeartbeats 4200000 in
/-- For actual isolated ground products the kinetic cross term of the cutoff
is a physical source with an exponentially small norm. -/
theorem exists_fullProductScaledGroundCutoff_exponential_weakResidual_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (A₁ A₂ : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) {R : ℝ} (hR : 0 < R), 4 ≤ R →
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)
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
  obtain ⟨a, M, ha, hM, hTail⟩ := exists_fullProductScaledGroundBallFormCutoff_graph_error_rigid_uniform
    m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  let hs := scaledProductBallCutoff_derivative_bounds n
  let D := hs.choose
  let L := hs.choose_spec.choose
  have hD₀ : 0 ≤ D := hs.choose_spec.choose_spec.1
  have hL₀ : 0 ≤ L := hs.choose_spec.choose_spec.2.1
  let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
  refine ⟨a / 4, C * M, by positivity, by positivity, ?_⟩
  intro A₁ A₂ c₁ c₂ R hR hR₄
  dsimp only
  intro hb₁ hb₂ i j u hu
  let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)
  let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)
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
    have hTailR := hTail A₁ A₂ c₁ c₂ hr h1 hb₁ hb₂ i j u hu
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



set_option maxHeartbeats 1300000 in
/-- At separated scales, every finite combination of the concrete product
ground lifts has one physical kinetic weak source with an inverse-fourth bound. -/
theorem exists_fullProductScaledGroundCutoff_family_weakResidual_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ A ≥ (0 : ℝ), ∀ (A₁ A₂ : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) {r R : ℝ}, 0 < r → ∀ (hR : 0 < R),
      4 ≤ R → (4 / 5 : ℝ) * r ≤ R →
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)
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
    @exists_fullProductScaledGroundCutoff_exponential_weakResidual_rigid_uniform n m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  let A := 6 * M / (a ^ 3 * (4 / 5 : ℝ) ^ 4)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro A₁ A₂ c₁ c₂ r R hr hR hR₄ hscale
  dsimp only
  intro hb₁ hb₂ u hu
  let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)
  let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let F := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let T := fullProductScaledGroundBallFormCutoff S c₁ c₂ hR
  have hEach (ij : Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card)) ×
      Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)))) :
      ∃ b : FermionAmbientL2 n, ‖b‖ ≤ M / R * Real.exp (-a * R) ∧
        ∀ w : fullProductFormDomain S, F w (T (u ij)) = inner ℂ (fullProductAmbientEmbedding S w) b :=
    hRes A₁ A₂ c₁ c₂ hR hR₄ hb₁ hb₂ ij.1 ij.2 (u ij) (hu ij)
  obtain ⟨b, hB, hWeak⟩ := exists_sum_weakResidual (fullProductAmbientEmbedding S) F T u hEach
  refine ⟨b, ?_, hWeak⟩
  intro z
  have hRate := scaledCutoff_kineticResidual_le_inv_fourth ha hM hr (by norm_num) hscale
  exact (hB z).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRate (by positivity)) (norm_nonneg z)).trans_eq (by ring))

set_option maxHeartbeats 1550000 in
/-- The kinetic cutoff estimate holds for every vector in the ambient
ground span, so it can be used with any physical choice of basis. -/
theorem exists_fullProductScaledGroundCutoff_span_weakResidual_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂) (S : Finset (Fin n))
    (hn₁ : 0 < S.card) (hZ₁ : S.card ≤ m₁.electrons) (hn₂ : 0 < n - S.card) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ A ≥ (0 : ℝ), ∀ (A₁ A₂ : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) {r R : ℝ}, 0 < r → ∀ (hR : 0 < R),
      4 ≤ R → (4 / 5 : ℝ) * r ≤ R →
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)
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
    @exists_fullProductScaledGroundCutoff_family_weakResidual_rigid_uniform n m₁ Z₁ m₂ Z₂ S hn₁ hZ₁ hn₂ hZ₂
  refine ⟨A, hA, ?_⟩
  intro A₁ A₂ c₁ c₂ r R hr hR hR₄ hScale
  dsimp only
  intro hb₁ hb₂ u hu
  let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A₁ Z₁)
  let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ A₂ Z₂)
  let p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂ := ⟨fullProductAmbientEmbedding S u, hu⟩
  obtain ⟨z, hz, hnorm⟩ := exists_fullProductGroundSpan_coefficients m₁ Y₁ m₂ Y₂ S hb₁ hb₂ p
  obtain ⟨v, hv⟩ := exists_fullProductGroundBasisFamilyLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  obtain ⟨b, hb, hWeak⟩ := hFam A₁ A₂ c₁ c₂ hr hR hR₄ hScale hb₁ hb₂ v hv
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

set_option maxHeartbeats 1700000 in
/-- The translated reference vector defining the dipole source admits the
same physical kinetic weak residual, with a uniform reference-rank bound. -/
theorem exists_assignmentGroundProductSum_kineticResidual_rigid_uniform
    {ι : Type*} (σ : Fin n → Bool) (I : Finset ι)
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ m₁.electrons)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hZ₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ m₂.electrons) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∃ K ≥ (0 : ℝ), ∀ (A₁ A₂ : Spatial ≃ₗᵢ[ℝ] Spatial) (c : Bool → Spatial) (z : ι → ℂ) {r R : ℝ}, 0 < r → ∀ (hR : 0 < R),
      4 ≤ R → (4 / 5 : ℝ) * r ≤ R →
      ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
        (∀ i ∈ I, IsClosedFragmentGroundMinimizer m₁ (rotateConfiguration m₁ A₁ Z₁) _ (u i)) →
        (∀ i ∈ I, IsClosedFragmentGroundMinimizer m₂ (rotateConfiguration m₂ A₂ Z₂) _ (v i)) →
      let Y₁ := translate m₁ (c false) (rotateConfiguration m₁ A₁ Z₁)
      let Y₂ := translate m₂ (c true) (rotateConfiguration m₂ A₂ Z₂)
      let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
      let x := assignmentGroundProductSum σ c I z u v
      ∃ p : fullProductFormDomain S, ∃ b : FermionAmbientL2 n,
        fullProductAmbientEmbedding S p = x ∧ ‖b‖ ≤ (K * ‖x‖) * r⁻¹ ^ 4 ∧
        ∀ w, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w
          (fullProductScaledGroundBallFormCutoff S (c false) (c true) hR p) =
            inner ℂ (fullProductAmbientEmbedding S w) b := by
  intro S
  obtain ⟨A, hA, hKin⟩ := @exists_fullProductScaledGroundCutoff_span_weakResidual_rigid_uniform n m₁ Z₁ m₂ Z₂ S
    hn₁ hZ₁ hn₂ hZ₂
  let d₁ := Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Z₁ S.card)
  let d₂ := Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Z₂ (n - S.card))
  let K : ℝ := (d₁ * d₂ : ℕ) * A
  refine ⟨K, mul_nonneg (Nat.cast_nonneg _) hA, ?_⟩
  intro A₁ A₂ c z r R hr hR hR₄ hScale u v hu hv
  dsimp only
  let Y₁ := translate m₁ (c false) (rotateConfiguration m₁ A₁ Z₁)
  let Y₂ := translate m₂ (c true) (rotateConfiguration m₂ A₂ Z₂)
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Y₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Y₂ hZ₂
  let x := assignmentGroundProductSum σ c I z u v
  let D := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  have hX : x ∈ D := assignmentGroundProductSum_mem_translated_fullProductGroundSpan σ c I z
    m₁ (rotateConfiguration m₁ A₁ Z₁) m₂ (rotateConfiguration m₂ A₂ Z₂) u v hu hv hb₁ hb₂
  obtain ⟨L, hL, _⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let p := L ⟨x, hX⟩
  have hp : fullProductAmbientEmbedding S p = x := hL ⟨x, hX⟩
  have hpD : fullProductAmbientEmbedding S p ∈ D := hp.symm ▸ hX
  obtain ⟨b, hb, hWeak⟩ := hKin A₁ A₂ (c false) (c true) hr hR hR₄ hScale hb₁ hb₂ p hpD
  have hd₁ : Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ Y₁ S.card) = d₁ := by
    let t := (rotateFermionL2 S.card A₁).trans (translateFermionL2Equiv S.card (c false))
    refine (finrank_groundEigenspace_of_isometry m₁ Z₁ Y₁ t (fun x => ?_)).symm
    exact (mem_coulombHamiltonianGroundEigenspace_translate_iff m₁ (rotateConfiguration m₁ A₁ Z₁)
      (c false) (rotateFermionL2 S.card A₁ x)).trans (mem_coulombHamiltonianGroundEigenspace_rotate_iff m₁ Z₁ A₁ x)
  have hd₂ : Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ Y₂ (n - S.card)) = d₂ := by
    let t := (rotateFermionL2 (n - S.card) A₂).trans (translateFermionL2Equiv (n - S.card) (c true))
    refine (finrank_groundEigenspace_of_isometry m₂ Z₂ Y₂ t (fun x => ?_)).symm
    exact (mem_coulombHamiltonianGroundEigenspace_translate_iff m₂ (rotateConfiguration m₂ A₂ Z₂)
      (c true) (rotateFermionL2 (n - S.card) A₂ x)).trans
        (mem_coulombHamiltonianGroundEigenspace_rotate_iff m₂ Z₂ A₂ x)
  refine ⟨p, b, hp, ?_, hWeak⟩
  dsimp only at hb
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hd₁, hd₂, hp] at hb
  exact hb


end Isomerization
