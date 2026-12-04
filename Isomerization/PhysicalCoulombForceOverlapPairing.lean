import Isomerization.PhysicalCoulombForceEmptyDifference
import Isomerization.FiniteTranslateForcePairing

open Filter MeasureTheory
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The four translations of the electron-pair difference. -/
def electronMixedForceShifts (A B : Positions n) : Finset (Positions n) := by
  classical
  exact {0, A, B, A + B}

def electronMixedForceSigns (A B s : Positions n) : ℝ := by
  classical
  exact if s = A ∨ s = B then -1 else 1

/-- The two translations of the one-electron difference. -/
def electronFirstForceShifts (A : Positions n) : Finset (Positions n) := by
  classical
  exact {0, A}

def electronFirstForceSigns (s : Positions n) : ℝ := by
  classical
  exact if s = 0 then -1 else 1

theorem electronMixedForceShifts_signed_sum (A B : Positions n) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A ≠ B) (hSum : A + B ≠ 0) (K : Positions n → ℝ) (x : Positions n) :
    (∑ s ∈ electronMixedForceShifts A B, electronMixedForceSigns A B s * K (x + s)) =
      K (x + (A + B)) - K (x + B) - K (x + A) + K x := by
  classical
  have hSumA : A + B ≠ A := fun h => hB (add_left_cancel (h.trans (add_zero A).symm))
  have hSumB : A + B ≠ B := fun h => hA (add_right_cancel (h.trans (zero_add B).symm))
  simp [electronMixedForceShifts, electronMixedForceSigns, hAB, hSumA, hSumB,
    hA.symm, hB.symm, hAB.symm, hSum.symm, hSumA.symm, hSumB.symm, Finset.sum_insert]
  ring

theorem electronFirstForceShifts_signed_sum (A : Positions n) (hA : A ≠ 0)
    (K : Positions n → ℝ) (x : Positions n) :
    (∑ s ∈ electronFirstForceShifts A, electronFirstForceSigns s * K (x + s)) =
      K (x + A) - K x := by
  classical
  simp [electronFirstForceShifts, electronFirstForceSigns, hA, hA.symm, Finset.sum_insert]
  ring

theorem electronMixedForceSigns_sum_zero (A B : Positions n) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : A ≠ B) (hSum : A + B ≠ 0) :
    ∑ s ∈ electronMixedForceShifts A B, electronMixedForceSigns A B s = 0 := by
  simpa using electronMixedForceShifts_signed_sum A B hA hB hAB hSum (fun _ => 1) 0

theorem electronFirstForceSigns_sum_zero (A : Positions n) (hA : A ≠ 0) :
    ∑ s ∈ electronFirstForceShifts A, electronFirstForceSigns s = 0 := by
  simpa using electronFirstForceShifts_signed_sum A hA (fun _ => 1) 0

private theorem add_single_eq_shiftLabelledCharge (x : Positions n) (i : Fin n) (v : Spatial) :
    x + Pi.single i v = shiftLabelledCharge x i v := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.add_apply, Pi.single_eq_same, shiftLabelledCharge_same]
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, shiftLabelledCharge_other x i j v hj, add_zero]

private theorem forceShift_nonzero {i : Fin n} {v : Spatial} (hv : v ≠ 0) :
    (Pi.single i v : Positions n) ≠ 0 := by
  intro h
  have he := congrFun h i
  exact hv (by simpa only [Pi.single_eq_same, Pi.zero_apply] using he)

private theorem forceShifts_distinct {i j : Fin n} {v : Spatial} (hij : i ≠ j) (hv : v ≠ 0) :
    (Pi.single i v : Positions n) ≠ Pi.single j v ∧
      (Pi.single i v + Pi.single j v : Positions n) ≠ 0 := by
  constructor <;> intro h
  · exact hv (by simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hij] using congrFun h i)
  · exact hv (by
      simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, add_zero, Pi.zero_apply]
        using congrFun h i)

/-- The signed limit integrand for the actual force is integrable.
The translated terms are dominated by the physical Coulomb form bound
against the original spin density. -/
theorem integrable_fragmentTranslationPhysicalCoulombForce_overlap_terms
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c h : ι → Spatial)
    (u : sobolevGraphClosure m.electrons) (L : ℝ) (ce : Positions m.electrons)
    (T : Finset (Positions m.electrons)) (hT : 0 ∈ T)
    (sign : Positions m.electrons → ℝ) :
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let ψ : Spinor m.electrons := fun s x => u.val (s, none) x
    let b := spinMassAmplitude ψ
    let d := finiteTranslateOverlap T ⟨0, hT⟩ (fun x => labelledPhysicalOverlapCutoff L ce x * b x)
    Measurable b ∧ Measurable d ∧ Integrable (fun x => d x ^ 2) ∧
      (∀ s ∈ T, ∀ x, 0 ≤ d (x - s) ∧ d (x - s) ≤ b x) ∧
      (∀ s ∈ T, Integrable (fun x => |K x| * d (x - s) ^ 2)) ∧
      Integrable (fun x => d x ^ 2 * ∑ s ∈ T, sign s * K (x + s)) := by
  intro K ψ b d
  have hρ₀ (x : Positions m.electrons) : 0 ≤ spinMassDensity ψ x :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbSq (x : Positions m.electrons) : b x ^ 2 = spinMassDensity ψ x :=
    Real.sq_sqrt (hρ₀ x)
  have hb₀ (x : Positions m.electrons) : 0 ≤ b x := Real.sqrt_nonneg _
  have hbM : Measurable b := by
    apply Real.continuous_sqrt.measurable.comp
    exact Finset.measurable_fun_sum _ fun s _ =>
      (Lp.stronglyMeasurable (u.val (s, none))).measurable.norm.pow_const 2
  have hbI : Integrable (fun x => b x ^ 2) := by
    simp only [hbSq, spinMassDensity]
    exact integrable_finset_sum _ fun s _ => spinorL2_integrable_norm_sq (u.val (s, none))
  have hdI : Integrable (fun x => d x ^ 2) :=
    integrable_finiteTranslateOverlap_sq_of_labelledCutoff T hT L ce b hb₀ hbM hbI
  have hdM : Measurable d := measurable_finiteTranslateOverlap T ⟨0, hT⟩ _
    ((contDiff_labelledPhysicalOverlapCutoff L ce).continuous.measurable.mul hbM)
  have hOrder (s : Positions m.electrons) (hs : s ∈ T) (x : Positions m.electrons) :
      0 ≤ d (x - s) ∧ d (x - s) ≤ b x := by
    have h₀ : 0 ≤ d (x - s) :=
      Finset.le_inf' _ _ fun z _ => mul_nonneg
        (labelledPhysicalOverlapCutoff_unit_interval L ce _).1 (hb₀ _)
    have h₁ : d (x - s) ≤ labelledPhysicalOverlapCutoff L ce x * b x := by
      simpa only [sub_add_cancel] using Finset.inf'_le
        (fun z => labelledPhysicalOverlapCutoff L ce (x - s + z) * b (x - s + z)) hs
    exact ⟨h₀, h₁.trans (mul_le_of_le_one_left (hb₀ x) (labelledPhysicalOverlapCutoff_unit_interval L ce x).2)⟩
  obtain ⟨C, hC, hForce⟩ := exists_closedFragmentTranslationCoulombSlope_as_force_integral (ι := ι)
  have hSmall : (∑ a : ι, ‖(0 : ι → Spatial) a‖) ≤ r / (2 * C) := by
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  have hKρ : Integrable (fun x => K x * spinMassDensity ψ x) := (hForce r hr c 0 h hSmall m Y u).1
  have hAbs : Integrable (fun x => |K x| * b x ^ 2) := hKρ.abs.congr
    (Eventually.of_forall fun x => by
      change |K x * spinMassDensity ψ x| = |K x| * b x ^ 2
      rw [abs_mul, abs_of_nonneg (hρ₀ x), hbSq])
  have hKM : Measurable K := measurable_fragmentTranslationPhysicalCoulombForce m Y r c 0 h
  have hKAM : Measurable (fun x => |K x|) := by simpa only [Real.norm_eq_abs] using hKM.norm
  have hEachAbs (s : Positions m.electrons) (hs : s ∈ T) :
      Integrable (fun x => |K x| * d (x - s) ^ 2) := by
    refine hAbs.mono' (hKAM.mul ((hdM.comp (measurable_id.sub measurable_const)).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖|K x| * d (x - s) ^ 2‖ ≤ |K x| * b x ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hOrder s hs x).1 (hb₀ x)).2 (hOrder s hs x).2) (abs_nonneg _)
  refine ⟨hbM, hdM, hdI, hOrder, hEachAbs, ?_⟩
  simp only [Finset.mul_sum]
  refine integrable_finset_sum _ fun s hs => ?_
  have hSigned : Integrable (fun x => K x * d (x - s) ^ 2) := by
    refine (hEachAbs s hs).mono'
      (hKM.mul ((hdM.comp (measurable_id.sub measurable_const)).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖K x * d (x - s) ^ 2‖ ≤ |K x| * d (x - s) ^ 2
    rw [norm_mul, Real.norm_eq_abs (K x), Real.norm_of_nonneg (sq_nonneg _)]
  refine (((measurePreserving_add_right volume s).integrable_comp_of_integrable hSigned).const_mul
    (sign s)).congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, add_sub_cancel_right]
  ring

private theorem fragmentTranslationPhysicalCoulombForce_overlap_integral_lower
    (m : Molecule) (Y : Configuration m) {r : ℝ} (hr : 0 < r) (c h : ι → Spatial)
    (u : sobolevGraphClosure m.electrons) (L : ℝ) (ce : Positions m.electrons)
    (T : Finset (Positions m.electrons)) (hT : 0 ∈ T)
    (sign : Positions m.electrons → ℝ) {β p : ℝ} (hβ : 0 ≤ β) :
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    let d := finiteTranslateOverlap T ⟨0, hT⟩ (fun x => labelledPhysicalOverlapCutoff L ce x * b x)
    p / 2 ≤ (∫ x, d x ^ 2) →
    (∀ x, d x ≠ 0 → β ≤ ∑ s ∈ T, sign s * K (x + s)) →
    (p / 2) * β ≤ ∫ x, d x ^ 2 * ∑ s ∈ T, sign s * K (x + s) := by
  intro K b d hMass hLower
  obtain ⟨_, _, hdI, _, _, hF⟩ :=
    integrable_fragmentTranslationPhysicalCoulombForce_overlap_terms m Y hr c h u L ce T hT sign
  refine (mul_le_mul_of_nonneg_right hMass hβ).trans ?_
  rw [← integral_mul_const]
  apply integral_mono (hdI.mul_const β) hF
  intro x
  change d x ^ 2 * β ≤ d x ^ 2 * ∑ s ∈ T, sign s * K (x + s)
  by_cases hx : d x = 0
  · simp [hx]
  · exact mul_le_mul_of_nonneg_left (hLower x hx) (sq_nonneg _)

/-- The signed full-force limit in the two-occupied case is positive
on the actual labelled overlap and has the order-four lower bound. -/
theorem fragmentTranslationPhysicalCoulombForce_mixed_overlap_integral_lower
    (m : Molecule) (Y : Configuration m) {r ℓ L p : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hL : 0 < L)
    (c h : ι → Spatial) (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (e : Spatial) (he : ‖e‖ = 1) (a b : ι)
    (hcentres : c a - c b = r • e) (ha : h a = e) (hb : h b = 0)
    (ce : Positions m.electrons) (i j : Fin m.electrons) (hij : i ≠ j)
    (hi : ce i = c a) (hj : ce j = c b)
    (hScale : 4 * L + 3 * ℓ ≤ r / 100) (u : sobolevGraphClosure m.electrons) :
    let A : Positions m.electrons := Pi.single i (ℓ • e)
    let B : Positions m.electrons := Pi.single j (ℓ • e)
    let T := electronMixedForceShifts A B
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let b₀ := spinMassAmplitude (fun s x => u.val (s, none) x)
    let d := finiteTranslateOverlap T ⟨0, by simp [T, electronMixedForceShifts]⟩
      (fun x => labelledPhysicalOverlapCutoff L ce x * b₀ x)
    p / 2 ≤ (∫ x, d x ^ 2) →
      (3 * p / 2) * ℓ ^ 2 * r ^ (-4 : ℤ) ≤
        ∫ x, d x ^ 2 * ∑ s ∈ T, electronMixedForceSigns A B s * K (x + s) := by
  intro A B T K b₀ d hMass
  have heu : ℓ • e ≠ 0 := smul_ne_zero hℓ.ne' (fun hz => by simp [hz] at he)
  obtain ⟨hAB, hSum⟩ := forceShifts_distinct hij heu
  have hT : 0 ∈ T := by simp [T, electronMixedForceShifts]
  let β := 3 * ℓ ^ 2 * r ^ (-4 : ℤ)
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hBound := fragmentTranslationPhysicalCoulombForce_overlap_integral_lower m Y hr c h u L ce T hT
    (electronMixedForceSigns A B) hβ hMass
  have hResult := hBound fun x hx => by
    have hBox := finiteTranslateOverlap_nonzero_in_labelledBox T hT hL ce b₀
      (fun _ => Real.sqrt_nonneg _) hx
    have hBoth : x + (A + B) =
        shiftLabelledCharge (shiftLabelledCharge x j (ℓ • e)) i (ℓ • e) := by
      rw [add_comm A B, ← add_assoc, add_single_eq_shiftLabelledCharge x j (ℓ • e),
        add_single_eq_shiftLabelledCharge _ i (ℓ • e)]
    change β ≤ ∑ s ∈ electronMixedForceShifts A B, electronMixedForceSigns A B s * K (x + s)
    rw [electronMixedForceShifts_signed_sum A B (forceShift_nonzero heu) (forceShift_nonzero heu) hAB hSum K x,
      hBoth, add_single_eq_shiftLabelledCharge x j (ℓ • e), add_single_eq_shiftLabelledCharge x i (ℓ • e)]
    exact fragmentTranslationPhysicalCoulombForce_electron_mixed_difference_lower m Y hr hℓ.le
      c h hsep e he a b hcentres ha hb x i j hij
      (by simpa only [hi] using hBox i) (by simpa only [hj] using hBox j) hScale
  calc
    _ = (p / 2) * β := by dsimp only [β]; ring
    _ ≤ _ := hResult

/-- The signed full-force limit for an empty moving fragment is positive
on the actual labelled overlap with the order-three charge coefficient. -/
theorem fragmentTranslationPhysicalCoulombForce_empty_overlap_integral_lower
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (σ : Fin m.electrons → ι)
    {r ℓ L H p : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (hL : 0 < L) (hH : 0 ≤ H) (c : ι → Spatial)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) [DecidableEq ι]
    (a b : ι) (e : Spatial) (he : ‖e‖ = 1) (hcentres : c a - c b = r • e)
    (i : Fin m.electrons) (hi : σ i = b) (hEmpty : ∀ j, σ j ≠ a)
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8)
    (hNucMoved : ∀ j, ν j = a → dist (Y.val j) (c a) ≤ H)
    (hScale : H + 2 * L + 2 * ℓ ≤ r / 100) (u : sobolevGraphClosure m.electrons) :
    let h (j : ι) := if j = a then e else 0
    let A : Positions m.electrons := Pi.single i (ℓ • e)
    let T := electronFirstForceShifts A
    let K := fragmentTranslationPhysicalCoulombForce m Y r c 0 h
    let b₀ := spinMassAmplitude (fun s x => u.val (s, none) x)
    let ce := c ∘ σ
    let d := finiteTranslateOverlap T ⟨0, by simp [T, electronFirstForceShifts]⟩
      (fun x => labelledPhysicalOverlapCutoff L ce x * b₀ x)
    let I := Finset.univ.filter (fun j : Fin m.nuclei => ν j = a)
    p / 2 ≤ (∫ x, d x ^ 2) →
      (p / 2) * (∑ j ∈ I, (m.charge j : ℝ)) * ℓ * r ^ (-3 : ℤ) ≤
        ∫ x, d x ^ 2 * ∑ s ∈ T, electronFirstForceSigns s * K (x + s) := by
  intro h A T K b₀ ce d I hMass
  have heu : ℓ • e ≠ 0 := smul_ne_zero hℓ.ne' (fun hz => by simp [hz] at he)
  have hT : 0 ∈ T := by simp [T, electronFirstForceShifts]
  let β := (∑ j ∈ I, (m.charge j : ℝ)) * ℓ * r ^ (-3 : ℤ)
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hBound := fragmentTranslationPhysicalCoulombForce_overlap_integral_lower m Y hr c h u L ce T hT
    electronFirstForceSigns hβ hMass
  have hResult := hBound fun x hx => by
    have hBox := finiteTranslateOverlap_nonzero_in_labelledBox T hT hL ce b₀
      (fun _ => Real.sqrt_nonneg _) hx
    change β ≤ ∑ s ∈ electronFirstForceShifts A, electronFirstForceSigns s * K (x + s)
    rw [electronFirstForceShifts_signed_sum A (forceShift_nonzero heu) K x,
      add_single_eq_shiftLabelledCharge x i (ℓ • e)]
    exact fragmentTranslationPhysicalCoulombForce_empty_first_difference_lower m Y ν σ
      hr hℓ.le hH c hsep a b e he hcentres x i hi hEmpty hNuc hNucMoved hBox hScale
  calc
    _ = (p / 2) * β := by dsimp only [β]; ring
    _ ≤ _ := hResult

end Isomerization
