import Isomerization.FullProductGroundCutoffLift

open Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- A supported smooth cutoff, acting from the full graph into the Dirichlet graph. -/
def fullProductDirichletCutoff (S : Finset (Fin n)) (Ω : Set (Positions n))
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
    (hA : ∀ x, ‖f x‖ ≤ 1) {D : ℝ} (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
    (hsupp : ∀ x, f x ≠ 0 → x ∈ Ω) : fullProductFormDomain S →L[ℂ] fullProductDirichletFormDomain S Ω :=
  (fullProductScalarMultiplier S f hf hperm hA hD).codRestrict _
    (fullProductScalarMultiplier_mem_fullProductDirichletFormDomain S f hf hperm hA hD Ω hsupp)

theorem fullProductDirichletCutoff_embedding (S : Finset (Fin n)) (Ω : Set (Positions n))
    (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
    (hA : ∀ x, ‖f x‖ ≤ 1) {D : ℝ} (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
    (hsupp : ∀ x, f x ≠ 0 → x ∈ Ω) (u : fullProductFormDomain S) :
    fullProductAmbientEmbedding S (fullProductDirichletCutoff S Ω f hf hperm hA hD hsupp u).val =
      ambientCutoffPhysical f hf hA (fullProductAmbientEmbedding S u) :=
  fullProductAmbientEmbedding_cutoff S f hf hperm hA hD u

set_option maxHeartbeats 5000000 in
/-- The cutoff inverse has only two physical weak errors at the isolated threshold:
the kinetic commutator and the subtraction of the cutoff ground projection. -/
theorem exists_fullDecoupledLocalizedResidual
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (Ω : Set (Positions n)) (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
    (hA : ∀ x, ‖f x‖ ≤ 1) {D L δ g : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D) (hL₀ : 0 ≤ L)
    (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L) (hsupp : ∀ x, f x ≠ 0 → x ∈ Ω)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hg : 0 < g)
    (hclose : ∀ p : fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂,
      ‖ambientCutoffPhysical f hf hA p.val - p.val‖ ≤ δ * ‖p‖)
    (K : Submodule ℂ (FermionAmbientL2 n)) [K.HasOrthogonalProjection]
    (hK : K = LinearMap.range ((ambientCutoffPhysical f hf hA).comp
      (fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂).subtypeL).toLinearMap)
    (U : FermionAmbientL2 n →L[ℂ] fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂)
    (hWeak : ∀ t w, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S)
      w (U t).val = inner ℂ (fullProductAmbientEmbedding S w)
        (t - fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ t))
    (hPhys : ‖((fullProductAmbientEmbedding S).comp
      (fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂).subtypeL).comp U‖ ≤ g⁻¹)
    (hGraph : ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n (fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S) g)⁻¹) :
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let A := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
    let J := fullProductAmbientEmbedding S
    let T := ambientCutoffPhysical f hf hA
    let F := fullProductDirichletCutoff S Ω f hf hperm hA hD hsupp
    let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
    let b := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
    let εCut := C * (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹
    let εLow := C * b / (1 - δ) * g⁻¹
    0 ≤ εCut ∧ 0 ≤ εLow ∧ ∃ P : FermionAmbientL2 n →L[ℂ] fullProductDirichletFormDomain S Ω,
      (∀ t, J (P t).val = K.starProjection t) ∧
      (∀ t w, ‖A w (F (U t).val).val - inner ℂ (J w)
        (T (t - fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ t))‖ ≤ εCut * ‖J w‖ * ‖t‖) ∧
      (∀ t w, ‖A w (P (J (F (U t).val).val)).val‖ ≤ εLow * ‖J w‖ * ‖t‖) := by
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let A := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
  let J := fullProductAmbientEmbedding S
  let T := ambientCutoffPhysical f hf hA
  let F := fullProductDirichletCutoff S Ω f hf hperm hA hD hsupp
  let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
  let b := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
  let κ := fullDecoupledComplementCoercivity m₁ m₂ n E g
  have hκ : 0 < κ := fullDecoupledComplementCoercivity_pos m₁ m₂ n E hg
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hden : 0 < 1 - δ := sub_pos.mpr hδ₁
  obtain ⟨_, P, _, _, hProj, _, _⟩ := exists_fullProductGroundCutoffDirichletLift
    m₁ Y₁ m₂ Y₂ S hb₁ hb₂ Ω f hf hperm hA hD hsupp hδ₀ hδ₁ hclose
  have hP (t : FermionAmbientL2 n) : J (P t).val = K.starProjection t := by
    obtain ⟨hMem, hOrth⟩ := hProj t
    symm
    apply K.eq_starProjection_of_mem_orthogonal
    · rwa [hK]
    · rwa [hK]
  refine ⟨mul_nonneg hC (inv_nonneg.mpr hκ.le),
    mul_nonneg (div_nonneg (mul_nonneg hC hb) hden.le) (inv_nonneg.mpr hg.le), P, hP, ?_, ?_⟩
  · intro t w
    have hRes := fullDecoupledAtEnergyPair_cutoff_weak_residual_le
      S f hf hperm hA hD hL m₁ Y₁ m₂ Y₂ E (U t).val
        (t - fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂ t) (hWeak t) w
    have hU : ‖U t‖ ≤ κ⁻¹ * ‖t‖ := (U.le_opNorm t).trans
      (mul_le_mul_of_nonneg_right hGraph (norm_nonneg _))
    calc
      _ ≤ ‖J w‖ * ‖ambientCutoffResidual f hf hD hL (U t).val.val‖ := hRes
      _ ≤ ‖J w‖ * (C * ‖U t‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [C, mul_assoc] using norm_ambientCutoffResidual_le f hf hD hL hD₀ hL₀ (U t).val.val
      _ ≤ ‖J w‖ * (C * (κ⁻¹ * ‖t‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hC) (norm_nonneg _)
      _ = (C * κ⁻¹) * ‖J w‖ * ‖t‖ := by ring
  · intro t w
    let x := J (F (U t).val).val
    have hX : x = T (J (U t).val) :=
      fullProductDirichletCutoff_embedding S Ω f hf hperm hA hD hsupp (U t).val
    have hUx : ‖J (U t).val‖ ≤ g⁻¹ * ‖t‖ := by
      have h := ((J.comp (fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂).subtypeL).comp U).le_opNorm t
      exact h.trans (mul_le_mul_of_nonneg_right hPhys (norm_nonneg _))
    have hx : ‖x‖ ≤ g⁻¹ * ‖t‖ := by
      rw [hX]
      exact (by simpa only [one_mul] using norm_ambientCutoffPhysical_le f hf hA zero_le_one (J (U t).val) :
        ‖T (J (U t).val)‖ ≤ ‖J (U t).val‖).trans hUx
    have hPx : ‖J (P x).val‖ ≤ g⁻¹ * ‖t‖ := by
      rw [hP]
      exact (K.norm_starProjection_apply_le x).trans hx
    have hMem := (hProj x).1
    calc
      ‖A w (P x).val‖ ≤ (C * b / (1 - δ)) * ‖J w‖ * ‖J (P x).val‖ :=
        norm_fullDecoupledAtGroundPair_cutoffLow_le m₁ Y₁ m₂ Y₂ S hb₁ hb₂ f hf hperm hA
          hD₀ hD hL₀ hL hδ₁ hclose w (P x).val hMem
      _ ≤ (C * b / (1 - δ)) * ‖J w‖ * (g⁻¹ * ‖t‖) :=
        mul_le_mul_of_nonneg_left hPx (mul_nonneg (div_nonneg (mul_nonneg hC hb) hden.le) (norm_nonneg _))
      _ = (C * b / (1 - δ) * g⁻¹) * ‖J w‖ * ‖t‖ := by ring

end Isomerization
