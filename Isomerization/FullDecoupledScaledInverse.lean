import Isomerization.FullDecoupledLocalizedPairing
import Isomerization.GroundDipoleSourceTail
import Isomerization.ScaledLocalizedInverseBounds

open Set
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

private theorem norm_sub_starProjection_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Submodule ℂ H) [K.HasOrthogonalProjection] (s : H) : ‖s - K.starProjection s‖ ≤ ‖s‖ := by
  rw [← K.starProjection_orthogonal_val]
  exact Kᗮ.norm_starProjection_apply_le s

private theorem cutoffRangeProjection_error_le_three {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [FiniteDimensional ℂ K]
    [K.HasOrthogonalProjection] (T : H →L[ℂ] H) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₂ : δ ≤ 1 / 2)
    (hCut : ∀ p : K, ‖T p.val - p.val‖ ≤ δ * ‖p‖) :
    ‖K.starProjection - cutoffRangeProjection K T‖ ≤ 3 * δ := by
  have hden : 0 < 1 - δ := by linarith only [hδ₂]
  refine (norm_starProjection_sub_cutoffRangeProjection_le K T hδ (by linarith only [hδ₂]) hCut).trans ?_
  have hd : δ / (1 - δ) ≤ 2 * δ := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_nonneg hδ (show 0 ≤ 1 - 2 * δ by linarith only [hδ₂])]
  linarith only [hd]

set_option maxHeartbeats 18000000 in
/-- The concrete scaled cutoff compares the full and supported reduced inverse
matrix elements at inverse-radius order on sources with inverse-radius tails.
Both inverses use the given isolated product gap and the exact cutoff ground range. -/
theorem exists_fullDecoupledScaledInversePairing
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g : ℝ} (hg : 0 < g) (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g)
    (a b : Spatial) (Ω : Set (Positions n)) {R B D L : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hRB : 6 * B ≤ R)
    (hD : 0 ≤ D) (hL : 0 ≤ L) :
    let H := FermionAmbientL2 n
    let c : Positions n := fun i => if i ∈ S then a else b
    let f := scaledProductBallCutoff c R
    let T := ambientScaledProductBallCutoff c R
    let K0 := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    letI : FiniteDimensional ℂ K0 := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let P := cutoffRangeProjection K0 T
    let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let J0 := fullProductAmbientEmbedding S
    let JD := fullProductDirichletEmbedding S Ω
    let Q0 := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let Q := localizedHighDomain JD P
    let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
    let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
    let bw := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
    let Cw := C * ((fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹ + 2 * bw * g⁻¹)
    (∀ x, f x ≠ 0 → x ∈ Ω) →
    (∀ x i j, ‖cutoffSlope f i j x‖ ≤ D / R) → (∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L / R) →
    (∀ p : K0, ‖T p.val - p.val‖ ≤ (B / R) * ‖p‖) →
    ∃ U : H →L[ℂ] Q0, ∃ UR : H →L[ℂ] Q,
      (∀ t (w : fullProductFormDomain S),
        fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (U t).val = inner ℂ (J0 w) (t - P0 t)) ∧
      (∀ t (w : Q), BD w.val (UR t).val = inner ℂ (JD w.val) t) ∧
      ‖(JD.comp Q.subtypeL).comp UR‖ ≤ (g / 2)⁻¹ ∧
      ∀ (s t : H) {A M μ ν : ℝ}, ‖s‖ ≤ M * μ → ‖t‖ ≤ M * ν → ‖s - T s‖ ≤ (A / R) * μ →
        ‖inner ℂ (T s - P (T s)) (JD (UR (T t)).val) - inner ℂ s (J0 (U t).val)‖ ≤
          (((Cw / (g / 2)) * M + (3 * (A + B * M) + (3 * B) * M) * g⁻¹) * M / R) * μ * ν := by
  have hFull := @exists_fullDecoupledAmbientReducedInverse_of_gap n m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g hg hGap
  dsimp only at hFull
  obtain ⟨U, hU⟩ := hFull
  have hWeak := hU.1
  have hPhys := hU.2.1
  have hGraph := hU.2.2
  let H := FermionAmbientL2 n
  let c : Positions n := fun i => if i ∈ S then a else b
  let f := scaledProductBallCutoff c R
  let T := ambientScaledProductBallCutoff c R
  let K0 := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K0 := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K0 := FiniteDimensional.complete ℂ K0
  let K := LinearMap.range (T.comp K0.subtypeL).toLinearMap
  letI : FiniteDimensional ℂ K := Module.Finite.range _
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  letI : K.HasOrthogonalProjection := inferInstance
  let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let P := cutoffRangeProjection K0 T
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let J0 := fullProductAmbientEmbedding S
  let JD := fullProductDirichletEmbedding S Ω
  let Q := localizedHighDomain JD P
  let Q0 := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let δ := B / R
  let η := 3 * δ
  let gR := g * (1 - η ^ 2)
  have hδ : 0 ≤ δ := div_nonneg hB hR.le
  have hδ₆ : δ ≤ 1 / 6 := (div_le_iff₀ hR).mpr (by linarith only [hRB])
  have hδ₂ : δ ≤ 1 / 2 := by linarith only [hδ₆]
  have hδ₁ : δ < 1 := by linarith only [hδ₂]
  have hη : 0 ≤ η := mul_nonneg (by norm_num) hδ
  have hη₂ : η ≤ 1 / 2 := by dsimp only [η]; linarith only [hδ₆]
  have hη₁ : η < 1 := by linarith only [hη₂]
  have hP : P = K.starProjection := rfl
  have hP0 : P0 = K0.starProjection :=
    fullProductAmbientGroundProjection_eq_starProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  dsimp only
  intro hsupp hslope hcurve hclose
  have hproj : ‖P0 - K.starProjection‖ ≤ η := by
    have he := congrArg₂ (fun (p q : H →L[ℂ] H) => ‖p - q‖) hP0 hP.symm
    exact he.le.trans (cutoffRangeProjection_error_le_three K0 T hδ hδ₂ hclose)
  have hDir := @exists_fullDecoupledAtGroundDirichletComplement_weakInverse_of_gap_and_near_projection
    n m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g hg hGap Ω K (inferInstance : K.HasOrthogonalProjection) η hη hη₁ hproj
  dsimp only at hDir
  have hgR := hDir.1
  have hGapR := hDir.2.1
  obtain ⟨UR, hUR⟩ := hDir.2.2
  have hSolveR := hUR.1
  have hRPhys := hUR.2.1
  have hγ : 0 < g / 2 := by positivity
  have hγR : g / 2 ≤ gR := scaledLocalizedInverse_gap_lower hg.le hη hη₂
  have hRPhys' : ‖(JD.comp Q.subtypeL).comp UR‖ ≤ (g / 2)⁻¹ :=
    hRPhys.trans ((inv_le_inv₀ hgR hγ).mpr hγR)
  refine ⟨U, UR, hWeak, hSolveR, hRPhys', ?_⟩
  intro s t A M μ ν hS hT hTail
  let s0 : H := s - P0 s
  have hS0 : ‖s0‖ ≤ M * μ := by
    apply le_trans _ hS
    change ‖s - P0 s‖ ≤ ‖s‖
    rw [hP0]
    exact norm_sub_starProjection_le K0 s
  have hLow : ‖P0 s - T (P0 s)‖ ≤ (B / R) * ‖P0 s‖ := by
    have hp : P0 s ∈ K0 := by rw [hP0]; exact K0.starProjection_apply_mem s
    rw [norm_sub_rev]
    exact hclose ⟨P0 s, hp⟩
  have hPN : ‖P0 s‖ ≤ ‖s‖ := by rw [hP0]; exact K0.norm_starProjection_apply_le s
  have hTail0 : ‖T s0 - s0‖ ≤ ((A + B * M) / R) * μ := by
    rw [norm_sub_rev]
    exact norm_sub_scaledProductPhysicalCutoff_projected_le_inv_radius c hR hB P0 s hPN hS hTail hLow
  have hPair := norm_fullDecoupledLocalizedInversePairing_sub_le m₁ Y₁ m₂ Y₂ S hb₁ hb₂ Ω f
    (scaledProductBallCutoff_contDiff c R) (scaledProductBallCutoff_blockPerm S a b R)
    (scaledProductBallCutoff_norm_le_one c R) (η := η) (g := g) (gR := gR)
    (div_nonneg hD hR.le) hslope (div_nonneg hL hR.le) hcurve hsupp hδ hδ₁ hg hgR K
    hclose rfl hproj U UR hWeak hPhys hGraph hGapR hSolveR s t
  have hε := scaledLocalizedInverse_residualSum_le m₁ m₂ n (E := E) hg hδ₂ hR hD hL
  have hηR : η ≤ (3 * B) / R := by dsimp only [η, δ]; simp only [div_eq_mul_inv, mul_assoc, le_refl]
  exact norm_localizedDipolePairing_le_inv_radius hR hg hγ hγR hε.1 hη (norm_nonneg s0)
    (norm_nonneg t) (norm_nonneg (T s0 - s0)) hε.2 hηR hS0 hT hTail0 hPair

/-- The physical projection in the cutoff pairing is self-adjoint. -/
theorem cutoffRangeProjection_inner_left_eq_right
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K₀ : Submodule ℂ H) [FiniteDimensional ℂ K₀] (T : H →L[ℂ] H) (x y : H) :
    inner ℂ (cutoffRangeProjection K₀ T x) y = inner ℂ x (cutoffRangeProjection K₀ T y) := by
  let K := LinearMap.range (T.comp K₀.subtypeL).toLinearMap
  letI : FiniteDimensional ℂ K := Module.Finite.range _
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  letI : K.HasOrthogonalProjection := inferInstance
  exact K.inner_starProjection_left_eq_right x y


set_option maxHeartbeats 1300000 in
/-- The mass and graph coercivity needed for the interacting perturbation are
on the very same cutoff complement as the decoupled pairing. -/
theorem fullDecoupledScaledCutoff_mass_graph_gaps
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g : ℝ} (hg : 0 < g) (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g)
    (a b : Spatial) (Ω : Set (Positions n)) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hRB : 6 * B ≤ R) :
    let c : Positions n := fun i => if i ∈ S then a else b
    let T := ambientScaledProductBallCutoff c R
    let K₀ := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    letI : FiniteDimensional ℂ K₀ := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let P := cutoffRangeProjection K₀ T
    let JD := fullProductDirichletEmbedding S Ω
    let Q := localizedHighDomain JD P
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
    (∀ p : K₀, ‖T p.val - p.val‖ ≤ (B / R) * ‖p‖) →
    (∀ v : Q, (g / 2) * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re) ∧
    (∀ v : Q, fullDecoupledComplementCoercivity m₁ m₂ n E (g / 2) * ‖v‖ ^ 2 ≤ (BD v.val v.val).re) := by
  let H := FermionAmbientL2 n
  let c : Positions n := fun i => if i ∈ S then a else b
  let T := ambientScaledProductBallCutoff c R
  let K₀ := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : FiniteDimensional ℂ K₀ := finiteDimensional_fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  letI : CompleteSpace K₀ := FiniteDimensional.complete ℂ K₀
  let K := LinearMap.range (T.comp K₀.subtypeL).toLinearMap
  letI : FiniteDimensional ℂ K := Module.Finite.range _
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  letI : K.HasOrthogonalProjection := inferInstance
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let JD := fullProductDirichletEmbedding S Ω
  let Q := localizedHighDomain JD (cutoffRangeProjection K₀ T)
  let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
  let δ := B / R
  let η := 3 * δ
  have hδ : 0 ≤ δ := div_nonneg hB hR.le
  have hδ₆ : δ ≤ 1 / 6 := (div_le_iff₀ hR).mpr (by linarith only [hRB])
  have hδ₂ : δ ≤ 1 / 2 := by linarith only [hδ₆]
  have hη : 0 ≤ η := mul_nonneg (by norm_num) hδ
  have hη₂ : η ≤ 1 / 2 := by dsimp only [η]; linarith only [hδ₆]
  have hη₁ : η < 1 := by linarith only [hη₂]
  have hP : cutoffRangeProjection K₀ T = K.starProjection := rfl
  have hP₀ : fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ = K₀.starProjection :=
    fullProductAmbientGroundProjection_eq_starProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  dsimp only
  intro hclose
  have hProj : ‖fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ - K.starProjection‖ ≤ η := by
    have hEq := congrArg₂ (fun (p q : H →L[ℂ] H) => ‖p - q‖) hP₀ hP.symm
    exact hEq.le.trans (cutoffRangeProjection_error_le_three K₀ T hδ hδ₂ hclose)
  have hD := @exists_fullDecoupledAtGroundDirichletComplement_weakInverse_of_gap_and_near_projection
    n m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g hg hGap Ω K (inferInstance : K.HasOrthogonalProjection) η hη hη₁ hProj
  dsimp only at hD
  have hHalf := scaledLocalizedInverse_gap_lower hg.le hη hη₂
  have hMass (v : Q) : (g / 2) * ‖JD v.val‖ ^ 2 ≤ (BD v.val v.val).re :=
    (mul_le_mul_of_nonneg_right hHalf (sq_nonneg _)).trans (hD.2.1 v)
  refine ⟨hMass, ?_⟩
  intro v
  have hm := hMass v
  change (g / 2) * ‖fullProductAmbientEmbedding S v.val.val‖ ^ 2 ≤
    (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E v.val.val v.val.val).re at hm
  rw [← fullProductFormMass_eq_norm_sq_ambientEmbedding] at hm
  exact fullDecoupledAtEnergyPair_graph_coercive_of_massGap m₁ Y₁ m₂ Y₂ S E (half_pos hg) v.val.val hm

end Isomerization
