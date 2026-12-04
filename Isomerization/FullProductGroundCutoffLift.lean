import Isomerization.FullGroundCutoffLift
import Isomerization.FullDecoupledAmbientInverse
import Isomerization.FullProductCutoffWeak

open scoped InnerProductSpace ContDiff

noncomputable section

namespace Isomerization

/-- For a self-adjoint cutoff close to the identity on the ground subspace,
the cutoff of an orthogonal source has a small ground-subspace pairing. -/
theorem norm_fullGroundCutoff_orthogonalSource_pair_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : Submodule ℂ H) (M : H →L[ℂ] H)
    (hSym : ∀ x y, inner ℂ x (M y) = inner ℂ (M x) y) {δ : ℝ}
    (hclose : ∀ p : K, ‖M p.val - p.val‖ ≤ δ * ‖p‖)
    (f : H) (hf : f ∈ Kᗮ) (p : K) : ‖inner ℂ p.val (M f)‖ ≤ (δ * ‖f‖) * ‖p‖ := by
  have hZero := (Submodule.mem_orthogonal _ _).mp hf p.val p.property
  have hEq : inner ℂ p.val (M f) = inner ℂ (M p.val - p.val) f := by
    rw [hSym, inner_sub_left, hZero, sub_zero]
  calc
    ‖inner ℂ p.val (M f)‖ = ‖inner ℂ (M p.val - p.val) f‖ := congrArg norm hEq
    _ ≤ ‖M p.val - p.val‖ * ‖f‖ := norm_inner_le_norm _ _
    _ ≤ (δ * ‖p‖) * ‖f‖ := mul_le_mul_of_nonneg_right (hclose p) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- The actual cutoff image of the full decoupled ground span has a bounded
Dirichlet lift. Localizing an originally orthogonal source needs only a
first-order correction in the cutoff error. -/
theorem exists_fullProductGroundCutoffDirichletLift {n : ℕ}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (Ω : Set (Positions n)) (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
    (hA : ∀ x, ‖f x‖ ≤ 1) {D : ℝ} (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
    (hsupp : ∀ x, f x ≠ 0 → x ∈ Ω) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hclose : ∀ p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂,
      ‖ambientCutoffPhysical f hf hA p.val - p.val‖ ≤ δ * ‖p‖) :
    let H := FermionAmbientL2 n
    let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let M := ambientCutoffPhysical f hf hA
    let F := fullProductScalarMultiplier S f hf hperm hA hD
    let P := LinearMap.range (M.comp K.subtypeL).toLinearMap
    let G := fullProductDirichletFormDomain S Ω
    let J := (fullProductAmbientEmbedding S).comp G.subtypeL
    let B := ‖F‖ * Real.sqrt (2 * max (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S +
      (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
    ∃ L : P →L[ℂ] G, ∃ C : H →L[ℂ] G,
      (∀ p : P, J (L p) = p.val) ∧ ‖L‖ ≤ B / (1 - δ) ∧
      (∀ z, J (C z) ∈ P ∧ z - J (C z) ∈ Pᗮ) ∧ ‖C‖ ≤ B / (1 - δ) ∧
      (∀ z ∈ Kᗮ, ‖C (M z)‖ ≤ (2 * B * δ / (1 - δ) ^ 2) * ‖z‖) := by
  let H := FermionAmbientL2 n
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K := by
    unfold K fullProductAmbientGroundSpan ambientTensorSpan
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let M := ambientCutoffPhysical f hf hA
  let F := fullProductScalarMultiplier S f hf hperm hA hD
  let T : K →L[ℂ] H := M.comp K.subtypeL
  let G := fullProductDirichletFormDomain S Ω
  let J := (fullProductAmbientEmbedding S).comp G.subtypeL
  let b := Real.sqrt (2 * max (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S +
    (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
  let B := ‖F‖ * b
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg F) (Real.sqrt_nonneg _)
  obtain ⟨L₀, hPhys, _, hL₀⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let A : K →L[ℂ] G := (F.comp L₀).codRestrict G fun p =>
    fullProductScalarMultiplier_mem_fullProductDirichletFormDomain S f hf hperm hA hD Ω hsupp (L₀ p)
  have hAop : ‖A‖ ≤ B := by
    apply A.opNorm_le_bound hB
    intro p
    change ‖F (L₀ p)‖ ≤ (‖F‖ * b) * ‖p‖
    calc
      _ ≤ ‖F‖ * ‖L₀ p‖ := F.le_opNorm _
      _ ≤ ‖F‖ * (b * ‖p‖) := mul_le_mul_of_nonneg_left
        ((L₀.le_opNorm p).trans (mul_le_mul_of_nonneg_right hL₀ (norm_nonneg p))) (norm_nonneg F)
      _ = _ := by ring
  have hJT (p : K) : J (A p) = T p := by
    change fullProductAmbientEmbedding S (F (L₀ p)) = M p.val
    rw [fullProductAmbientEmbedding_cutoff S f hf hperm hA hD, hPhys]
  obtain ⟨L, C, hL, hLN, hC, hCN, hSource⟩ :=
    exists_fullGroundCutoffLift K A T J hJT hδ₀ hδ₁ hclose
  have hden : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hAB : ‖A‖ / (1 - δ) ≤ B / (1 - δ) := div_le_div_of_nonneg_right hAop hden.le
  refine ⟨L, C, hL, hLN.trans hAB, hC, hCN.trans hAB, ?_⟩
  intro z hz
  have hPair := norm_fullGroundCutoff_orthogonalSource_pair_le K M
    (ambientCutoffPhysical_inner f hf hA) hclose z hz
  have hε : 0 ≤ δ * ‖z‖ := mul_nonneg hδ₀ (norm_nonneg _)
  have hbound := (hSource (M z) hε hPair).2
  have hM : ‖M z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using norm_ambientCutoffPhysical_le f hf hA zero_le_one z
  calc
    ‖C (M z)‖ ≤ ‖A‖ * (δ * ‖M z‖ + δ * ‖z‖) / (1 - δ) ^ 2 := hbound
    _ ≤ B * (δ * ‖z‖ + δ * ‖z‖) / (1 - δ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hAop (add_le_add_right (mul_le_mul_of_nonneg_left hM hδ₀) _) (by positivity) hB
    _ = (2 * B * δ / (1 - δ) ^ 2) * ‖z‖ := by ring

set_option maxHeartbeats 4000000 in
/-- Testing a cutoff ground state in the decoupled threshold form costs only
the cutoff commutator, in the physical norms of both states. -/
theorem norm_fullDecoupledAtGroundPair_cutoffLow_le {n : ℕ}
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
    {A D L : ℝ} (hA : ∀ x, ‖f x‖ ≤ A)
    (hD₀ : 0 ≤ D) (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
    (hL₀ : 0 ≤ L) (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L)
    {δ : ℝ} (hδ₁ : δ < 1)
    (hclose : ∀ p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂,
      ‖ambientCutoffPhysical f hf hA p.val - p.val‖ ≤ δ * ‖p‖)
    (w u : fullProductFormDomain S)
    (hu : fullProductAmbientEmbedding S u ∈ LinearMap.range
      ((ambientCutoffPhysical f hf hA).comp
        (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂).subtypeL).toLinearMap) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let b := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
    ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w u‖ ≤
      (Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L)) * b / (1 - δ)) *
        ‖fullProductAmbientEmbedding S w‖ * ‖fullProductAmbientEmbedding S u‖ := by
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let b := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
  let K := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K := by
    unfold K fullProductAmbientGroundSpan ambientTensorSpan
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let M := ambientCutoffPhysical f hf hA
  let T := M.comp K.subtypeL
  let F := fullProductScalarMultiplier S f hf hperm hA hD
  let J := fullProductAmbientEmbedding S
  let p : LinearMap.range T.toLinearMap := ⟨J u, hu⟩
  obtain ⟨I, hInv, hInvNorm⟩ := exists_fullGroundCutoffRangeInverse K T hδ₁ hclose
  obtain ⟨G, hPhys, hKer, hGNorm⟩ := exists_fullProductAmbientGroundLift m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let v := G (I p)
  have hv : F v = u := by
    apply fullProductAmbientEmbedding_injective S
    change fullProductAmbientEmbedding S (F (G (I p))) = J u
    rw [fullProductAmbientEmbedding_cutoff S f hf hperm hA hD, hPhys]
    exact hInv p
  have hvNorm : ‖v‖ ≤ b * ((1 - δ)⁻¹ * ‖J u‖) := calc
    _ ≤ ‖G‖ * ‖I p‖ := G.le_opNorm _
    _ ≤ b * ((1 - δ)⁻¹ * ‖J u‖) := mul_le_mul hGNorm
      ((I.le_opNorm p).trans (mul_le_mul_of_nonneg_right hInvNorm (norm_nonneg p)))
      (norm_nonneg _) (Real.sqrt_nonneg _)
  have hComm := fullDecoupledAtEnergyPair_cutoff_commutator S f hf hperm hA hD hL m₁ Y₁ m₂ Y₂ E w v
  change fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (F v) -
    fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (F w) (G (I p)) = _ at hComm
  rw [hKer, sub_zero, hv] at hComm
  have hDsum : 0 ≤ (n : ℝ) * 3 * (2 * D + L) := by positivity
  have hR := norm_ambientCutoffResidual_le f hf hD hL hD₀ hL₀ v.val
  change ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w u‖ ≤ _
  rw [hComm]
  calc
    _ ≤ ‖J w‖ * ‖ambientCutoffResidual f hf hD hL v.val‖ := norm_inner_le_norm _ _
    _ ≤ ‖J w‖ * (Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L) * ‖v‖)) :=
      mul_le_mul_of_nonneg_left hR (norm_nonneg _)
    _ ≤ ‖J w‖ * (Real.sqrt (Fintype.card (Spins n)) *
          ((n : ℝ) * 3 * (2 * D + L) * (b * ((1 - δ)⁻¹ * ‖J u‖)))) := by
      gcongr
    _ = _ := by ring

end Isomerization
