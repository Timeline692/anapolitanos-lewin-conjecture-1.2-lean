import Isomerization.Coulomb
import Mathlib.Analysis.InnerProductSpace.Calculus

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The pointwise real kinetic quadratic form after transport. -/
def fragmentTranslationKineticQuadratic (M : Spatial →L[ℝ] Spatial) (w : Spatial) : ℝ :=
  ⟪M w, w⟫

/-- First derivative of the kinetic quadratic form along a line. -/
def fragmentTranslationKineticQuadraticSlope
    (M M₁ : Spatial →L[ℝ] Spatial) (w w₁ : Spatial) : ℝ :=
  ⟪M₁ w, w⟫ + ⟪M w₁, w⟫ + ⟪M w, w₁⟫

/-- Second derivative of the kinetic quadratic form along a line. -/
def fragmentTranslationKineticQuadraticCurvature
    (M M₁ M₂ : Spatial →L[ℝ] Spatial) (w w₁ w₂ : Spatial) : ℝ :=
  ⟪M₂ w, w⟫ + 2 * ⟪M₁ w₁, w⟫ + 2 * ⟪M₁ w, w₁⟫ +
    ⟪M w₂, w⟫ + 2 * ⟪M w₁, w₁⟫ + ⟪M w, w₂⟫

private theorem hasDerivAt_inner_clm_apply
    {M : ℝ → Spatial →L[ℝ] Spatial} {M₁ : Spatial →L[ℝ] Spatial}
    {u v : ℝ → Spatial} {u₁ v₁ : Spatial} {t : ℝ}
    (hM : HasDerivAt M M₁ t) (hu : HasDerivAt u u₁ t) (hv : HasDerivAt v v₁ t) :
    HasDerivAt (fun x => ⟪M x (u x), v x⟫)
      (⟪M₁ (u t), v t⟫ + ⟪M t u₁, v t⟫ + ⟪M t (u t), v₁⟫) t := by
  refine ((hM.clm_apply hu).inner ℝ hv).congr_deriv ?_
  rw [inner_add_left]
  ring

theorem hasDerivAt_fragmentTranslationKineticQuadratic
    {M : ℝ → Spatial →L[ℝ] Spatial} {M₁ : Spatial →L[ℝ] Spatial}
    (d : Spatial) (b : ℝ) {g : ℝ → Spatial} {g₁ : Spatial} {t : ℝ}
    (hM : HasDerivAt M M₁ t) (hg : HasDerivAt g g₁ t) :
    HasDerivAt (fun x => fragmentTranslationKineticQuadratic (M x) (d - b • g x))
      (fragmentTranslationKineticQuadraticSlope (M t) M₁ (d - b • g t) (-(b • g₁))) t := by
  have hw : HasDerivAt (fun x => d - b • g x) (-(b • g₁)) t := by
    simpa only [zero_sub] using (hasDerivAt_const t d).sub (hg.const_smul b)
  exact hasDerivAt_inner_clm_apply hM hw hw

theorem hasDerivAt_fragmentTranslationKineticQuadraticSlope
    {M M₁ : ℝ → Spatial →L[ℝ] Spatial} {M₂ : Spatial →L[ℝ] Spatial}
    (d : Spatial) (b : ℝ) {g g₁ : ℝ → Spatial} {g₂ : Spatial} {t : ℝ}
    (hM : HasDerivAt M (M₁ t) t) (hM₁ : HasDerivAt M₁ M₂ t)
    (hg : HasDerivAt g (g₁ t) t) (hg₁ : HasDerivAt g₁ g₂ t) :
    HasDerivAt (fun x => fragmentTranslationKineticQuadraticSlope
      (M x) (M₁ x) (d - b • g x) (-(b • g₁ x)))
      (fragmentTranslationKineticQuadraticCurvature (M t) (M₁ t) M₂
        (d - b • g t) (-(b • g₁ t)) (-(b • g₂))) t := by
  have hw : HasDerivAt (fun x => d - b • g x) (-(b • g₁ t)) t := by
    simpa only [zero_sub] using (hasDerivAt_const t d).sub (hg.const_smul b)
  have hw₁ := (hg₁.const_smul b).neg
  have hA := hasDerivAt_inner_clm_apply hM₁ hw hw
  have hB := hasDerivAt_inner_clm_apply hM hw₁ hw
  have hC := hasDerivAt_inner_clm_apply hM hw hw₁
  refine ((hA.add hB).add hC).congr_deriv ?_
  simp only [fragmentTranslationKineticQuadraticCurvature, Pi.neg_apply, Pi.smul_apply]
  ring

/-- On an open parameter set, the second formula differentiates the
actual first derivative of the kinetic quadratic line. -/
theorem hasDerivAt_deriv_fragmentTranslationKineticQuadratic
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    {M M₁ : ℝ → Spatial →L[ℝ] Spatial} {M₂ : Spatial →L[ℝ] Spatial}
    (d : Spatial) (b : ℝ) {g g₁ : ℝ → Spatial} {g₂ : Spatial}
    (hM : ∀ x ∈ U, HasDerivAt M (M₁ x) x) (hM₁ : HasDerivAt M₁ M₂ t)
    (hg : ∀ x ∈ U, HasDerivAt g (g₁ x) x) (hg₁ : HasDerivAt g₁ g₂ t) :
    HasDerivAt (deriv (fun x => fragmentTranslationKineticQuadratic (M x) (d - b • g x)))
      (fragmentTranslationKineticQuadraticCurvature (M t) (M₁ t) M₂
        (d - b • g t) (-(b • g₁ t)) (-(b • g₂))) t := by
  refine (hasDerivAt_fragmentTranslationKineticQuadraticSlope d b (hM t ht) hM₁
    (hg t ht) hg₁).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds ht] with x hx
  exact (hasDerivAt_fragmentTranslationKineticQuadratic d b (hM x hx) (hg x hx)).deriv

/-- One energy weight dominates the value and both derivatives of the real
kinetic quadratic form. This bound also applies at points where the six
given values represent only the formal line-derivative data. -/
theorem abs_fragmentTranslationKineticQuadraticJet_le
    (M M₁ M₂ : Spatial →L[ℝ] Spatial) (d : Spatial) (b : ℝ) (g g₁ g₂ : Spatial)
    {L L₁ L₂ G G₁ G₂ : ℝ} (hM : ‖M‖ ≤ L) (hM₁ : ‖M₁‖ ≤ L₁) (hM₂ : ‖M₂‖ ≤ L₂)
    (hg : ‖g‖ ≤ G) (hg₁ : ‖g₁‖ ≤ G₁) (hg₂ : ‖g₂‖ ≤ G₂) :
    |fragmentTranslationKineticQuadratic M (d - b • g)| +
      |fragmentTranslationKineticQuadraticSlope M M₁ (d - b • g) (-(b • g₁))| +
      |fragmentTranslationKineticQuadraticCurvature M M₁ M₂ (d - b • g) (-(b • g₁)) (-(b • g₂))| ≤
      (‖d‖ ^ 2 + |b| ^ 2) * (26 * (L + L₁ + L₂) * (1 + G + G₁ + G₂) ^ 2) := by
  let w := d - b • g
  let w₁ := -(b • g₁)
  let w₂ := -(b • g₂)
  let K := L + L₁ + L₂
  let R := 1 + G + G₁ + G₂
  let S := ‖d‖ + |b|
  let Z := R * S
  let A := K * Z ^ 2
  have hK : 0 ≤ K := add_nonneg
    (add_nonneg ((norm_nonneg _).trans hM) ((norm_nonneg _).trans hM₁)) ((norm_nonneg _).trans hM₂)
  have hR : 1 ≤ R := by
    dsimp only [R]
    linarith [(norm_nonneg _).trans hg, (norm_nonneg _).trans hg₁, (norm_nonneg _).trans hg₂]
  have hRg : G ≤ R := by dsimp only [R]; linarith [(norm_nonneg _).trans hg₁, (norm_nonneg _).trans hg₂]
  have hRg₁ : G₁ ≤ R := by dsimp only [R]; linarith [(norm_nonneg _).trans hg, (norm_nonneg _).trans hg₂]
  have hRg₂ : G₂ ≤ R := by dsimp only [R]; linarith [(norm_nonneg _).trans hg, (norm_nonneg _).trans hg₁]
  have hZ : 0 ≤ Z := mul_nonneg ((by norm_num : 0 ≤ (1 : ℝ)).trans hR)
    (add_nonneg (norm_nonneg _) (abs_nonneg _))
  have hw : ‖w‖ ≤ Z := by
    calc
      ‖w‖ ≤ ‖d‖ + |b| * ‖g‖ := by
        simpa only [w, norm_smul, Real.norm_eq_abs] using norm_sub_le d (b • g)
      _ ≤ R * ‖d‖ + R * |b| := add_le_add
        (le_mul_of_one_le_left (norm_nonneg _) hR) (by
          rw [mul_comm |b|]
          exact mul_le_mul_of_nonneg_right (hg.trans hRg) (abs_nonneg _))
      _ = Z := by rw [show Z = R * (‖d‖ + |b|) from rfl, mul_add]
  have hw₁ : ‖w₁‖ ≤ Z := by
    rw [show w₁ = -(b • g₁) from rfl, norm_neg, norm_smul, Real.norm_eq_abs, mul_comm |b|]
    exact (mul_le_mul_of_nonneg_right (hg₁.trans hRg₁) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) ((by norm_num : 0 ≤ (1 : ℝ)).trans hR))
  have hw₂ : ‖w₂‖ ≤ Z := by
    rw [show w₂ = -(b • g₂) from rfl, norm_neg, norm_smul, Real.norm_eq_abs, mul_comm |b|]
    exact (mul_le_mul_of_nonneg_right (hg₂.trans hRg₂) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) ((by norm_num : 0 ≤ (1 : ℝ)).trans hR))
  have hKM : ‖M‖ ≤ K := by dsimp only [K]; linarith [(norm_nonneg _).trans hM₁, (norm_nonneg _).trans hM₂]
  have hKM₁ : ‖M₁‖ ≤ K := by dsimp only [K]; linarith [(norm_nonneg _).trans hM, (norm_nonneg _).trans hM₂]
  have hKM₂ : ‖M₂‖ ≤ K := by dsimp only [K]; linarith [(norm_nonneg _).trans hM, (norm_nonneg _).trans hM₁]
  have hPair {N : Spatial →L[ℝ] Spatial} {u v : Spatial}
      (hN : ‖N‖ ≤ K) (hu : ‖u‖ ≤ Z) (hv : ‖v‖ ≤ Z) : |⟪N u, v⟫| ≤ A := by
    calc
      _ ≤ ‖N u‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (K * Z) * Z := mul_le_mul
        ((N.le_opNorm u).trans (mul_le_mul hN hu (norm_nonneg _) hK))
        hv (norm_nonneg _) (mul_nonneg hK hZ)
      _ = A := by simp only [A, pow_two, mul_assoc]
  have hAdd {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
    (abs_add_le a b).trans (add_le_add ha hb)
  have hTwo {a A : ℝ} (ha : |a| ≤ A) : |2 * a| ≤ 2 * A := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ha (by norm_num)
  have hVal : |fragmentTranslationKineticQuadratic M w| ≤ A := hPair hKM hw hw
  have hSlope : |fragmentTranslationKineticQuadraticSlope M M₁ w w₁| ≤ A + A + A :=
    hAdd (hAdd (hPair hKM₁ hw hw) (hPair hKM hw₁ hw)) (hPair hKM hw hw₁)
  have hCurve : |fragmentTranslationKineticQuadraticCurvature M M₁ M₂ w w₁ w₂| ≤
      A + 2 * A + 2 * A + A + 2 * A + A :=
    hAdd (hAdd (hAdd (hAdd (hAdd (hPair hKM₂ hw hw) (hTwo (hPair hKM₁ hw₁ hw)))
      (hTwo (hPair hKM₁ hw hw₁))) (hPair hKM hw₂ hw)) (hTwo (hPair hKM hw₁ hw₁))) (hPair hKM hw hw₂)
  have hS : S ^ 2 ≤ 2 * (‖d‖ ^ 2 + |b| ^ 2) := by
    dsimp only [S]
    nlinarith [sq_nonneg (‖d‖ - |b|)]
  change |fragmentTranslationKineticQuadratic M w| +
    |fragmentTranslationKineticQuadraticSlope M M₁ w w₁| +
    |fragmentTranslationKineticQuadraticCurvature M M₁ M₂ w w₁ w₂| ≤
    (‖d‖ ^ 2 + |b| ^ 2) * (26 * K * R ^ 2)
  calc
    _ ≤ 13 * A := by linarith
    _ = (13 * K * R ^ 2) * S ^ 2 := by dsimp only [A, Z]; ring
    _ ≤ (13 * K * R ^ 2) * (2 * (‖d‖ ^ 2 + |b| ^ 2)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

/-- Domination in terms of the actual derivatives on an open parameter set. -/
theorem abs_fragmentTranslationKineticQuadraticDeriv_le
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    {M M₁ : ℝ → Spatial →L[ℝ] Spatial} {M₂ : Spatial →L[ℝ] Spatial}
    (d : Spatial) (b : ℝ) {g g₁ : ℝ → Spatial} {g₂ : Spatial}
    (hM : ∀ x ∈ U, HasDerivAt M (M₁ x) x) (hM₁ : HasDerivAt M₁ M₂ t)
    (hg : ∀ x ∈ U, HasDerivAt g (g₁ x) x) (hg₁ : HasDerivAt g₁ g₂ t)
    {L L₁ L₂ G G₁ G₂ : ℝ} (hL : ‖M t‖ ≤ L) (hL₁ : ‖M₁ t‖ ≤ L₁) (hL₂ : ‖M₂‖ ≤ L₂)
    (hG : ‖g t‖ ≤ G) (hG₁ : ‖g₁ t‖ ≤ G₁) (hG₂ : ‖g₂‖ ≤ G₂) :
    let Q := fun x => fragmentTranslationKineticQuadratic (M x) (d - b • g x)
    |Q t| + |deriv Q t| + |deriv (deriv Q) t| ≤
      (‖d‖ ^ 2 + |b| ^ 2) * (26 * (L + L₁ + L₂) * (1 + G + G₁ + G₂) ^ 2) := by
  dsimp only
  rw [(hasDerivAt_fragmentTranslationKineticQuadratic d b (hM t ht) (hg t ht)).deriv,
    (hasDerivAt_deriv_fragmentTranslationKineticQuadratic hU ht d b hM hM₁ hg hg₁).deriv]
  exact abs_fragmentTranslationKineticQuadraticJet_le
    (M t) (M₁ t) M₂ d b (g t) (g₁ t) g₂ hL hL₁ hL₂ hG hG₁ hG₂

end Isomerization
