import Isomerization.DecoupledDipoleRotation
import Isomerization.AssignmentCutoffLowSpace

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

private theorem translateConfiguration_zero_rigidCutoff (m : Molecule) (Z : Configuration m) :
    translate m 0 Z = Z := by
  apply Subtype.ext
  funext i
  simp [translate]

private theorem rotateConfiguration_refl_rigidCutoff (m : Molecule) (Z : Configuration m) :
    rotateConfiguration m (LinearIsometryEquiv.refl ℝ Spatial) Z = Z := by
  apply Subtype.ext
  funext i
  rfl

/-- First rotate, then translate the two fragments independently on physical L². -/
def rigidProductAmbientSpinor (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) :
    FermionAmbientL2 n ≃ₗᵢ[ℂ] FermionAmbientL2 n :=
  (rotateProductAmbientSpinor S A B).trans (translateAmbientSpinor (productTranslationVector S c₁ c₂))

private theorem rigidProductAmbientSpinor_ae (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (c₁ c₂ : Spatial) (u : FermionAmbientL2 n) (s : Spins n) :
    let d := productTranslationVector S c₁ c₂
    (rigidProductAmbientSpinor S A B c₁ c₂ u s : Positions n → ℂ) =ᵐ[volume]
      fun x => u s (rotateProductPositions S A.symm B.symm (x - d)) := by
  let d := productTranslationVector S c₁ c₂
  have hd : MeasurePreserving (fun x : Positions n => x - d) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-d)
  have hr := rotateProductAmbientSpinor_ae S A B u s
  have hr' : (fun x => rotateProductAmbientSpinor S A B u s (x - d)) =ᵐ[volume]
      fun x => u s (rotateProductPositions S A.symm B.symm (x - d)) := hd.quasiMeasurePreserving.ae hr
  exact (translateAmbientSpinor_ae d (rotateProductAmbientSpinor S A B u) s).trans hr'

private theorem ambientScaledCutoff_rigid_nested
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial)
    {R : ℝ} (hR : 0 < R) (u : FermionAmbientL2 n) :
    let d := productTranslationVector S c₁ c₂
    let D := rigidProductAmbientSpinor S A B c₁ c₂
    let T := ambientScaledProductBallCutoff d R
    let T₀ := ambientScaledProductBallCutoff (0 : Positions n) (R / 2)
    T (D (T₀ u)) = D (T₀ u) := by
  dsimp only
  let d := productTranslationVector S c₁ c₂
  let D := rigidProductAmbientSpinor S A B c₁ c₂
  let T := ambientScaledProductBallCutoff d R
  let T₀ := ambientScaledProductBallCutoff (0 : Positions n) (R / 2)
  let k (x : Positions n) := rotateProductPositions S A.symm B.symm (x - d)
  have hR₀ : 0 < R / 2 := by positivity
  have hk : MeasurePreserving k volume volume := (measurePreserving_rotateProductPositions S A.symm B.symm).comp
    (show MeasurePreserving (fun x : Positions n => x - d) volume volume by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-d))
  have hnorm (x : Positions n) (i : Fin n) : ‖k x i‖ = dist (x i) (d i) := by
    change ‖(if i ∈ S then A.symm else B.symm) (x i - d i)‖ = dist (x i) (d i)
    rw [LinearIsometryEquiv.norm_map, dist_eq_norm]
  change T (D (T₀ u)) = D (T₀ u)
  apply PiLp.ext
  intro s
  apply Lp.ext
  filter_upwards [ambientScaledProductBallCutoff_ae d R (D (T₀ u)) s,
    rigidProductAmbientSpinor_ae S A B c₁ c₂ (T₀ u) s,
    hk.quasiMeasurePreserving.ae (ambientScaledProductBallCutoff_ae 0 (R / 2) u s)] with x hT hD hT₀
  change T (D (T₀ u)) s x = scaledProductBallCutoff d R x • D (T₀ u) s x at hT
  change D (T₀ u) s x = T₀ u s (k x) at hD
  change T₀ u s (k x) = scaledProductBallCutoff 0 (R / 2) (k x) • u s (k x) at hT₀
  rw [hT, hD, hT₀]
  by_cases h0 : scaledProductBallCutoff 0 (R / 2) (k x) = 0
  · simp [h0]
  have hOne : scaledProductBallCutoff d R x = 1 := by
    apply scaledProductBallCutoff_one d x hR
    intro i
    have hi := scaledProductBallCutoff_nonzero 0 (k x) hR₀ h0 i
    change dist (k x i) 0 < R / 2 / 8 at hi
    rw [dist_zero_right, hnorm] at hi
    linarith only [hi]
  rw [hOne, one_smul]

/-- The moved cutoff defect is controlled by the defect of the reference
cutoff at half the radius, using only the two geometric support bounds. -/
theorem norm_rigidProduct_scaledCutoff_sub_le
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial)
    {R : ℝ} (hR : 0 < R) (u : FermionAmbientL2 n) :
    let d := productTranslationVector S c₁ c₂
    let D := rigidProductAmbientSpinor S A B c₁ c₂
    let T := ambientScaledProductBallCutoff d R
    let T₀ := ambientScaledProductBallCutoff (0 : Positions n) (R / 2)
    ‖T (D u) - D u‖ ≤ 2 * ‖T₀ u - u‖ := by
  let d := productTranslationVector S c₁ c₂
  let D := rigidProductAmbientSpinor S A B c₁ c₂
  let T := ambientScaledProductBallCutoff d R
  let T₀ := ambientScaledProductBallCutoff (0 : Positions n) (R / 2)
  have hFix : T (D (T₀ u)) = D (T₀ u) := ambientScaledCutoff_rigid_nested S A B c₁ c₂ hR u
  change ‖T (D u) - D u‖ ≤ 2 * ‖T₀ u - u‖
  calc
    _ = ‖T (D (u - T₀ u)) - D (u - T₀ u)‖ := by
      rw [map_sub, map_sub, hFix]
      congr 1
      abel
    _ ≤ ‖T (D (u - T₀ u))‖ + ‖D (u - T₀ u)‖ := norm_sub_le _ _
    _ ≤ ‖D (u - T₀ u)‖ + ‖D (u - T₀ u)‖ :=
      add_le_add_right (norm_ambientScaledProductBallCutoff_apply_le d R _) _
    _ = _ := by rw [← two_mul, D.norm_map, norm_sub_rev]

set_option maxHeartbeats 1800000 in
private theorem rigidProductAmbientSpinor_mem_groundSpan_iff
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial)
    (hb₁ : FragmentBindingCondition m₁ Z₁ S.card) (hb₂ : FragmentBindingCondition m₂ Z₂ (n - S.card))
    (hY₁ : FragmentBindingCondition m₁ (translate m₁ c₁ (rotateConfiguration m₁ A Z₁)) S.card)
    (hY₂ : FragmentBindingCondition m₂ (translate m₂ c₂ (rotateConfiguration m₂ B Z₂)) (n - S.card))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hGap : BoundDecoupledFragmentProductGap m₁ Z₁ m₂ Z₂ S hb₁ hb₂ g)
    (hGap' : BoundDecoupledFragmentProductGap m₁ (translate m₁ c₁ (rotateConfiguration m₁ A Z₁))
      m₂ (translate m₂ c₂ (rotateConfiguration m₂ B Z₂)) S hY₁ hY₂ k)
    (u : FermionAmbientL2 n) :
    (rigidProductAmbientSpinor S A B c₁ c₂ u ∈
      fullProductAmbientGroundSpan m₁ (translate m₁ c₁ (rotateConfiguration m₁ A Z₁))
        m₂ (translate m₂ c₂ (rotateConfiguration m₂ B Z₂)) S hY₁ hY₂) ↔
      u ∈ fullProductAmbientGroundSpan m₁ Z₁ m₂ Z₂ S hb₁ hb₂ := by
  let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A Z₁)
  let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ B Z₂)
  let D := rigidProductAmbientSpinor S A B c₁ c₂
  let T := (rotateFullProductForm S A B).trans (translateFullProductForm S c₁ c₂)
  let J := fullProductAmbientEmbedding S
  let F := fullDecoupledAtEnergyPair m₁ Z₁ m₂ Z₂ S (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S)
  let F' := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
  have hJ (v : fullProductFormDomain S) : J (T v) = D (J v) := by
    simp only [T, D, J, rigidProductAmbientSpinor, LinearIsometryEquiv.trans_apply,
      fullProductAmbientEmbedding_translateFullProductForm, fullProductAmbientEmbedding_rotateFullProductForm]
  have hF (v w : fullProductFormDomain S) : F' (T v) (T w) = F v w := by
    simp only [F, F', T, Y₁, Y₂, LinearIsometryEquiv.trans_apply, fullProductGroundEnergy_rigid_motion,
      fullDecoupledAtEnergyPair_translate_product, fullDecoupledAtEnergyPair_rotate_product]
  rw [fullProductAmbientGroundSpan_iff_weakKernel m₁ Y₁ m₂ Y₂ S hY₁ hY₂ hk hGap',
    fullProductAmbientGroundSpan_iff_weakKernel m₁ Z₁ m₂ Z₂ S hb₁ hb₂ hg hGap]
  change (∃ w : fullProductFormDomain S, J w = D u ∧ ∀ v, F' v w = 0) ↔
    ∃ w : fullProductFormDomain S, J w = u ∧ ∀ v, F v w = 0
  constructor
  · rintro ⟨w, hw, hker⟩
    refine ⟨T.symm w, D.injective ?_, fun v => ?_⟩
    · rw [← hJ, T.apply_symm_apply, hw]
    · rw [← hF, T.apply_symm_apply]; exact hker (T v)
  · rintro ⟨w, hw, hker⟩
    refine ⟨T w, (hJ w).trans (congrArg D hw), fun v => ?_⟩
    rw [← T.apply_symm_apply v, hF, hker]

set_option maxHeartbeats 2500000 in
/-- One exponential cutoff bound holds on the entire physical ground
span for all independent rotations and translations of the reference fragments. -/
theorem exists_fullProductAmbientGroundSpan_scaledCutoff_error_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ a M : ℝ, 0 < a ∧ 0 ≤ M ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) {R : ℝ}, 0 < R →
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ B Z₂)
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
        (p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂),
        ‖ambientScaledProductBallCutoff (productTranslationVector S c₁ c₂) R p.val - p.val‖ ≤
          (M * Real.exp (-a * R)) * ‖p‖ := by
  obtain ⟨a, M, ha, hM, hTail⟩ :=
    exists_fullProductAmbientGroundSpan_scaledCutoff_error m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ Z₁ hZ₁
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ Z₂ hZ₂
  obtain ⟨g, hg, hGap⟩ := exists_boundDecoupledFragmentProductGap_rigid_uniform m₁ Z₁ m₂ Z₂ S hb₁ hb₂
  have hBaseGap : BoundDecoupledFragmentProductGap m₁ Z₁ m₂ Z₂ S hb₁ hb₂ g := by
    let I := LinearIsometryEquiv.refl ℝ Spatial
    have h₁ : FragmentBindingCondition m₁ (translate m₁ 0 (rotateConfiguration m₁ I Z₁)) S.card := by
      simpa only [I, translateConfiguration_zero_rigidCutoff, rotateConfiguration_refl_rigidCutoff] using hb₁
    have h₂ : FragmentBindingCondition m₂ (translate m₂ 0 (rotateConfiguration m₂ I Z₂)) (n - S.card) := by
      simpa only [I, translateConfiguration_zero_rigidCutoff, rotateConfiguration_refl_rigidCutoff] using hb₂
    simpa only [I, translateConfiguration_zero_rigidCutoff, rotateConfiguration_refl_rigidCutoff] using
      hGap I I 0 0 h₁ h₂
  refine ⟨a / 2, 2 * M, by positivity, by positivity, ?_⟩
  intro A B c₁ c₂ R hR
  dsimp only
  intro hY₁ hY₂ p
  let D := rigidProductAmbientSpinor S A B c₁ c₂
  let u := D.symm p.val
  have hu : u ∈ fullProductAmbientGroundSpan m₁ Z₁ m₂ Z₂ S hb₁ hb₂ := by
    apply (rigidProductAmbientSpinor_mem_groundSpan_iff m₁ Z₁ m₂ Z₂ S A B c₁ c₂
      hb₁ hb₂ hY₁ hY₂ hg hg hBaseGap (hGap A B c₁ c₂ hY₁ hY₂) u).mp
    change D (D.symm p.val) ∈ _
    rw [D.apply_symm_apply]
    exact p.property
  have hR₀ : 0 < R / 2 := by positivity
  have href : ‖ambientScaledProductBallCutoff (0 : Positions n) (R / 2) u - u‖ ≤
      (M * Real.exp (-a * (R / 2))) * ‖u‖ := by
    let h₁ : FragmentBindingCondition m₁ (translate m₁ 0 Z₁) S.card := by
      rwa [translateConfiguration_zero_rigidCutoff]
    let h₂ : FragmentBindingCondition m₂ (translate m₂ 0 Z₂) (n - S.card) := by
      rwa [translateConfiguration_zero_rigidCutoff]
    have hu' : u ∈ fullProductAmbientGroundSpan m₁ (translate m₁ 0 Z₁) m₂ (translate m₂ 0 Z₂) S h₁ h₂ := by
      simpa only [translateConfiguration_zero_rigidCutoff, h₁, h₂] using hu
    have h := hTail 0 0 hR₀ h₁ h₂ ⟨u, hu'⟩
    have hzero : (fun i : Fin n => if i ∈ S then (0 : Spatial) else 0) = 0 := by
      funext i
      simp
    rw [hzero] at h
    exact h
  have hRigid := norm_rigidProduct_scaledCutoff_sub_le S A B c₁ c₂ hR u
  change ‖ambientScaledProductBallCutoff (productTranslationVector S c₁ c₂) R (D u) - D u‖ ≤ _ at hRigid
  have hDu : D u = p.val := D.apply_symm_apply _
  have hn : ‖u‖ = ‖p‖ := D.symm.norm_map _
  rw [hDu] at hRigid
  refine (hRigid.trans (mul_le_mul_of_nonneg_left href zero_le_two)).trans_eq ?_
  rw [hn, show -a * (R / 2) = -(a / 2) * R by ring]
  ring

/-- The full product ground cutoff constant used in the high block can be
chosen over all independent rigid fragment motions. -/
theorem exists_fullProductAmbientGroundSpan_scaledCutoff_invRadius_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) {R : ℝ}, 0 < R →
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ B Z₂)
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
        (p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂),
        ‖ambientScaledProductBallCutoff (productTranslationVector S c₁ c₂) R p.val - p.val‖ ≤
          (K / R) * ‖p‖ := by
  obtain ⟨a, M, ha, hM, hTail⟩ :=
    exists_fullProductAmbientGroundSpan_scaledCutoff_error_rigid_uniform m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  refine ⟨M / a, by positivity, ?_⟩
  intro A B c₁ c₂ R hR
  dsimp only
  intro hb₁ hb₂ p
  have hExp : Real.exp (-a * R) ≤ (1 / a) / R := by
    have h := scaledProductBallCutoff_exp_le_inv_radius hR (show 0 < 16 * a by positivity)
    have he : -(16 * a) * (R / 16) = -a * R := by ring
    have hc : 16 / (16 * a) = 1 / a := by field_simp
    simpa only [he, hc] using h
  calc
    _ ≤ (M * Real.exp (-a * R)) * ‖p‖ := hTail A B c₁ c₂ hR hb₁ hb₂ p
    _ ≤ (M * ((1 / a) / R)) * ‖p‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hM) (norm_nonneg _)
    _ = _ := by ring

/-- At a fixed positive fraction of the separation, the cutoff error is
seventh order uniformly over independent rigid motions. -/
theorem exists_fullProductAmbientGroundSpan_scaledCutoff_error_inv_seventh_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (S : Finset (Fin n)) (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons) (τ : ℝ) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c₁ c₂ : Spatial) {r R : ℝ},
      0 < r → τ * r ≤ R →
      let Y₁ := translate m₁ c₁ (rotateConfiguration m₁ A Z₁)
      let Y₂ := translate m₂ c₂ (rotateConfiguration m₂ B Z₂)
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
        (p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂),
        ‖ambientScaledProductBallCutoff (productTranslationVector S c₁ c₂) R p.val - p.val‖ ≤
          K * r⁻¹ ^ 7 * ‖p‖ := by
  obtain ⟨a, M, ha, hM, hTail⟩ :=
    exists_fullProductAmbientGroundSpan_scaledCutoff_error_rigid_uniform m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂
  refine ⟨5040 * M / (a ^ 7 * τ ^ 7), by positivity, ?_⟩
  intro A B c₁ c₂ r R hr hscale
  dsimp only
  intro hb₁ hb₂ p
  have hR : 0 < R := (mul_pos hτ hr).trans_le hscale
  have hτr : 0 < τ * r := mul_pos hτ hr
  have hPow : (τ * r) ^ 7 ≤ R ^ 7 := pow_le_pow_left₀ hτr.le hscale 7
  have hExp : Real.exp (-a * R) ≤ 5040 / (a * R) ^ 7 := by
    rw [neg_mul]
    exact exp_neg_le_inv_seventh ha hR
  calc
    _ ≤ (M * Real.exp (-a * R)) * ‖p‖ := hTail A B c₁ c₂ hR hb₁ hb₂ p
    _ ≤ (M * (5040 / (a * R) ^ 7)) * ‖p‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hM) (norm_nonneg _)
    _ = (5040 * M / (a ^ 7 * R ^ 7)) * ‖p‖ := by rw [mul_pow]; ring
    _ ≤ (5040 * M / (a ^ 7 * (τ * r) ^ 7)) * ‖p‖ := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hPow (by positivity))) (norm_nonneg _)
    _ = _ := by rw [mul_pow, inv_pow]; ring

set_option maxHeartbeats 2600000 in
/-- A single Gram bound and separation threshold suffice for the exact
cutoff lift over the full family of rigid configurations. -/
theorem exists_assignmentCutoffLift_gram_control_rigid_uniform
    (m₁ : Molecule) (Z₁ : Configuration m₁) (m₂ : Molecule) (Z₂ : Configuration m₂)
    (σ : Fin n → Bool) (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (hZ₁ : S.card ≤ m₁.electrons) (hZ₂ : n - S.card ≤ m₂.electrons) (τ : ℝ) (hτ : 0 < τ) :
    ∃ M r₀ : ℝ, 0 ≤ M ∧ 1 ≤ r₀ ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (c : Bool → Spatial) {r R ρ : ℝ},
      r₀ ≤ r → τ * r ≤ R → R / 8 ≤ ρ →
      let Y₁ := translate m₁ (c false) (rotateConfiguration m₁ A Z₁)
      let Y₂ := translate m₂ (c true) (rotateConfiguration m₂ B Z₂)
      ∀ (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card)),
        let K₀ := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
        let T := ambientScaledProductBallCutoff (productTranslationVector S (c false) (c true)) R
        let T₀ := T.comp K₀.subtypeL
        let K := LinearMap.range T₀.toLinearMap
        let Ω := clusterAssignmentCell ρ c σ
        (∀ u : K₀, ‖u‖ = 1 → |‖T₀ u‖ ^ 2 - 1| ≤ M * r⁻¹ ^ 6) ∧
        ∃ L : K →L[ℂ] fullProductDirichletFormDomain S Ω,
          ∀ k : K, fullProductDirichletEmbedding S Ω (L k) = k.val := by
  obtain ⟨C, hC, hTail⟩ := exists_fullProductAmbientGroundSpan_scaledCutoff_error_inv_seventh_rigid_uniform
    m₁ Z₁ m₂ Z₂ S hn₁ hn₂ hZ₁ hZ₂ τ hτ
  refine ⟨3 * C, C + 1, by positivity, by linarith, ?_⟩
  intro A B c r R ρ hr hscale hRρ
  dsimp only
  intro hb₁ hb₂
  have hr₁ : 1 ≤ r := by linarith
  have hr' : 0 < r := zero_lt_one.trans_le hr₁
  have hR : 0 < R := (mul_pos hτ hr').trans_le hscale
  have hi₀ : 0 ≤ r⁻¹ := inv_nonneg.mpr hr'.le
  have hi₁ : r⁻¹ ≤ 1 := (inv_le_one₀ hr').mpr hr₁
  let η := C * r⁻¹ ^ 7
  have hη₀ : 0 ≤ η := by positivity
  have hη₁ : η < 1 := calc
    η ≤ C * r⁻¹ := mul_le_mul_of_nonneg_left (by simpa only [pow_one] using
      (pow_le_pow_of_le_one hi₀ hi₁ (by norm_num : (1 : ℕ) ≤ 7))) hC
    _ < 1 := by rw [← div_eq_mul_inv, div_lt_iff₀ hr', one_mul]; linarith
  have hClose := hTail A B (c false) (c true) hr' hscale hb₁ hb₂
  refine ⟨fun u hu => ?_, ?_⟩
  · have h := abs_norm_sq_sub_norm_sq_le _ _ (hClose u)
    change |‖ambientScaledProductBallCutoff (productTranslationVector S (c false) (c true)) R u.val‖ ^ 2 -
      ‖u‖ ^ 2| ≤ (2 * η + η ^ 2) * ‖u‖ ^ 2 at h
    rw [hu, one_pow, mul_one] at h
    refine h.trans ?_
    calc
      2 * η + η ^ 2 ≤ 3 * η := by nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr hη₁.le)]
      _ = (3 * C) * r⁻¹ ^ 7 := by dsimp only [η]; ring
      _ ≤ (3 * C) * r⁻¹ ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi₀ hi₁ (by norm_num)) (by positivity)
  · let centers := productTranslationVector S (c false) (c true)
    let f := scaledProductBallCutoff centers R
    let Ω := clusterAssignmentCell ρ c σ
    have hLift := exists_fullProductGroundCutoffDirichletLift
      m₁ (translate m₁ (c false) (rotateConfiguration m₁ A Z₁))
      m₂ (translate m₂ (c true) (rotateConfiguration m₂ B Z₂)) S hb₁ hb₂ Ω f
      (scaledProductBallCutoff_contDiff centers R) (scaledProductBallCutoff_blockPerm S (c false) (c true) R)
      (scaledProductBallCutoff_norm_le_one centers R)
      ((scaledProductBallCutoff_derivative_bounds n).choose_spec.choose_spec.2.2 centers hR).1
      (scaledProductBallCutoff_nonzero_mem_assignment c σ S hS hR hRρ) hη₀ hη₁ hClose
    exact Exists.elim hLift fun L h => Exists.elim h fun _ data => ⟨L, data.1⟩

end Isomerization
