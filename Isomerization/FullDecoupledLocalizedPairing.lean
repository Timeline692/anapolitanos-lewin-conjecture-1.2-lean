import Isomerization.FullDecoupledDirichletInverse
import Isomerization.FullDecoupledLocalizedResidual
import Isomerization.FullProductSourceProjection

open Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 4700000 in
/-- Compare the actual full and supported decoupled inverse pairings at the
isolated threshold on the exact physical cutoff ground complement. -/
theorem norm_fullDecoupledLocalizedInversePairing_sub_le
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    (Ω : Set (Positions n)) (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
    (hA : ∀ x, ‖f x‖ ≤ 1) {D L δ η g gR : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D) (hL₀ : 0 ≤ L)
    (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L) (hsupp : ∀ x, f x ≠ 0 → x ∈ Ω)
    (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (hg : 0 < g) (hgR : 0 < gR)
    (K : Submodule ℂ (FermionAmbientL2 n)) [K.HasOrthogonalProjection] :
    let T := ambientCutoffPhysical f hf hA
    let K0 := fullProductAmbientGroundSpan m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
    let J0 := fullProductAmbientEmbedding S
    let Q0 := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
    let JD := fullProductDirichletEmbedding S Ω
    let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
    let Q := localizedHighDomain JD K.starProjection
    let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
    let b := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
    let εCut := C * (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹
    let εLow := C * b / (1 - δ) * g⁻¹
    (∀ p : K0, ‖T p.val - p.val‖ ≤ δ * ‖p‖) →
    K = LinearMap.range (T.comp K0.subtypeL).toLinearMap → ‖P0 - K.starProjection‖ ≤ η →
    ∀ (U : FermionAmbientL2 n →L[ℂ] Q0) (UR : FermionAmbientL2 n →L[ℂ] Q),
      (∀ (t : FermionAmbientL2 n) (w : fullProductFormDomain S),
        fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (U t).val = inner ℂ (J0 w) (t - P0 t)) →
      ‖(J0.comp Q0.subtypeL).comp U‖ ≤ g⁻¹ →
      ‖U‖ ≤ (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹ →
      (∀ w : Q, gR * ‖JD w.val‖ ^ 2 ≤ (BD w.val w.val).re) →
      (∀ t (w : Q), BD w.val (UR t).val = inner ℂ (JD w.val) t) →
      ∀ (s t : FermionAmbientL2 n), let s0 := s - P0 s
        ‖inner ℂ (T s - K.starProjection (T s)) (JD (UR (T t)).val) - inner ℂ s (J0 (U t).val)‖ ≤
          (((εCut + εLow) / gR) * ‖s0‖ + (3 * ‖T s0 - s0‖ + η * ‖s0‖) * g⁻¹) * ‖t‖ := by
  let H := FermionAmbientL2 n
  let E := fullProductGroundEnergy m₁ Y₁ m₂ Y₂ S
  let J0 := fullProductAmbientEmbedding S
  let Q0 := fullProductGroundComplementFormDomain m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let P0 := fullProductAmbientGroundProjection m₁ Y₁ m₂ Y₂ S hb₁ hb₂
  let J := J0.comp Q0.subtypeL
  dsimp only
  intro hclose hK hproj U UR hWeak hPhys hGraph hGapR hSolveR s t
  let T := ambientCutoffPhysical f hf hA
  let P := K.starProjection
  let JD := fullProductDirichletEmbedding S Ω
  let BD := fullDecoupledDirichletAtEnergyPair m₁ Y₁ m₂ Y₂ S Ω E
  let DGraph := fullProductDirichletFormDomain S Ω
  let Q := localizedHighDomain JD P
  let C := Real.sqrt (Fintype.card (Spins n)) * ((n : ℝ) * 3 * (2 * D + L))
  let b := Real.sqrt (2 * max (E + (fullDecoupledFormShift m₁ m₂ n + 1)) 0)
  let εCut := C * (fullDecoupledComplementCoercivity m₁ m₂ n E g)⁻¹
  let εLow := C * b / (1 - δ) * g⁻¹
  let F := (fullProductDirichletCutoff S Ω f hf hperm hA hD hsupp).comp Q0.subtypeL
  obtain ⟨hεCut, hεLow, M, hM, hCutRes, hLowRes⟩ := exists_fullDecoupledLocalizedResidual
    m₁ Y₁ m₂ Y₂ S hb₁ hb₂ Ω f hf hperm hA hD₀ hD hL₀ hL hsupp hδ hδ₁ hg hclose K hK U hWeak hPhys hGraph
  have hTNorm (s : H) : ‖T s‖ ≤ ‖s‖ := by
    simpa only [one_mul] using norm_ambientCutoffPhysical_le f hf hA zero_le_one s
  have hPNorm (s : H) : ‖P s‖ ≤ ‖s‖ := K.norm_starProjection_apply_le s
  have hPId (s : H) : P (P s) = P s :=
    K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem s)
  have hCut (w : Q0) : JD (F w) = T (J w) := by
    change J0 (fullProductDirichletCutoff S Ω f hf hperm hA hD hsupp w.val).val = T (J0 w.val)
    exact fullProductDirichletCutoff_embedding S Ω f hf hperm hA hD hsupp w.val
  let s0 : H := s - P0 s
  have hCompatibility :=
    @fullProductSourceProjection_compatibility n m₁ Y₁ m₂ Y₂ S hb₁ hb₂ T K ‹K.HasOrthogonalProjection› hK s
  have hs : P0 s0 = 0 := hCompatibility.1
  have hCutSource : T s0 - P (T s0) = T s - P (T s) := hCompatibility.2.1
  have hFullSource : inner ℂ s0 (J (U t)) = inner ℂ s (J (U t)) := hCompatibility.2.2 (U t)
  have hRes (w : Q) : ‖BD w.val (F (U t)) - inner ℂ (JD w.val) (T t)‖ ≤ εCut * ‖JD w.val‖ * ‖t‖ := by
    have hz : P (JD w.val) = 0 := LinearMap.mem_ker.mp w.property
    have hForce : inner ℂ (JD w.val) (T (t - P0 t)) = inner ℂ (JD w.val) (T t) :=
      fullProductSourceProjection_test_cutoff m₁ Y₁ m₂ Y₂ S hb₁ hb₂ T K hK t (JD w.val) hz
    exact (congrArg (fun z : ℂ => ‖BD w.val (F (U t)) - z‖) hForce.symm).le.trans (hCutRes t w.val.val)
  have hLft (x : H) : JD (M x) = P x := hM x
  have hLow (w : Q) : ‖BD w.val (M (JD (F (U t))))‖ ≤ εLow * ‖JD w.val‖ * ‖t‖ := hLowRes t w.val.val
  have hPair := norm_localizedInversePairing_sub_le_of_physicalBound
    (E := Q0) (D := DGraph) (H := H) (g := g) (gR := gR) (εCut := εCut) (εLow := εLow)
    J JD BD U F T P M UR hgR hεCut hεLow hPhys hGapR hSolveR hCut
    (fun x y => (ambientCutoffPhysical_inner f hf hA x y).symm)
    hTNorm hPId K.inner_starProjection_left_eq_right hLft s0 t hRes hLow
  have hSource := norm_localizedSourceDefects_le P P0 T hPNorm hTNorm hproj s0 hs
  have hPairSource := congrArg₂ (fun a b : ℂ => ‖a - b‖)
    (congrArg (fun x : H => inner ℂ x (JD (UR (T t)).val)) hCutSource.symm) hFullSource.symm
  exact hPairSource.le.trans (hPair.trans (mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_right hSource (inv_nonneg.mpr hg.le)) _) (norm_nonneg _)))

end Isomerization
