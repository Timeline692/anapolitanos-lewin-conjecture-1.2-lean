import Isomerization.AssignmentBodyMultipole
import Isomerization.ClosedFragmentRotation

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

variable {n a b : ℕ}

/-- Independent orthogonal changes on the two sets of electron coordinates. -/
def bodyFrameRotatePositions (a b : ℕ) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    Positions a × Positions b ≃ᵐ Positions a × Positions b :=
  (rotatePositions a A).toHomeomorph.toMeasurableEquiv.prodCongr
    (rotatePositions b B).toHomeomorph.toMeasurableEquiv

theorem measurePreserving_bodyFrameRotatePositions (a b : ℕ) (A B : Spatial ≃ₗᵢ[ℝ] Spatial) :
    MeasurePreserving (bodyFrameRotatePositions a b A B) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_rotatePositions a A).prod (measurePreserving_rotatePositions b B)

/-- A normalized fragment ground minimizer is transported by the actual
closed-form rotation. -/
theorem isClosedFragmentGroundMinimizer_rotateClosedForm
    (m : Molecule) (Y : Configuration m) (A : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : sobolevGraphClosure n) (hu : IsClosedFragmentGroundMinimizer m Y n u) :
    IsClosedFragmentGroundMinimizer m (rotateConfiguration m A Y) n (rotateClosedForm n A u) := by
  have hmass : closedMass u = 1 := by
    rw [closedMass_eq_norm_sq_formEmbedding, hu.1, one_pow]
  have hmass' : closedMass (rotateClosedForm n A u) = 1 :=
    (closedMass_rotateClosedForm n A u).trans hmass
  refine ⟨?_, ?_⟩
  · rw [formEmbedding_rotateClosedForm, (rotateFermionL2 n A).norm_map]
    exact hu.1
  · rw [← closedFragmentEnergyForm_eq_trialEnergy_of_mass_one _ _ _ _ _ hmass',
      closedFragmentEnergyForm_rotate m Y A,
      closedFragmentEnergyForm_eq_trialEnergy_of_mass_one _ _ _ _ _ hmass,
      fragmentGroundEnergy_rotate m Y A]
    exact hu.2

private theorem rotateClosedForm_value_rotate_ae (A : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : sobolevGraphClosure n) (s : Spins n) :
    (fun x => (rotateClosedForm n A u).val (s, none) (rotatePositions n A x)) =ᵐ[volume]
      fun x => u.val (s, none) x := by
  have h := rotateFermionL2_ae n A (formEmbedding n u) s
  rw [← formEmbedding_rotateClosedForm n A u] at h
  have h' := (measurePreserving_rotatePositions n A).quasiMeasurePreserving.ae h
  filter_upwards [h'] with x hx
  change (rotateClosedForm n A u).val (s, none) (rotatePositions n A x) =
    u.val (s, none) (rotatePositions n A.symm (rotatePositions n A x)) at hx
  have he : rotatePositions n A.symm (rotatePositions n A x) = x := by
    funext j
    simp
  simpa only [he] using hx

theorem bodyFrameProductSumValue_rotate_ae {ι : Type*} [Fintype ι] (S : Finset (Fin n))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (u : ι → sobolevGraphClosure S.card)
    (v : ι → sobolevGraphClosure (n - S.card)) (z : ι → ℂ) (s : Spins n) :
    let X := Positions S.card × Positions (n - S.card)
    (fun p : X => bodyFrameProductSumValue S (fun i => rotateClosedForm S.card A (u i))
      (fun i => rotateClosedForm (n - S.card) B (v i)) z s
      (bodyFrameRotatePositions S.card (n - S.card) A B p)) =ᵐ[volume]
      bodyFrameProductSumValue S u v z s := by
  let t := electronicClusterSpinSplit S s
  let X := Positions S.card × Positions (n - S.card)
  have hl (i : ι) : (fun p : X => (rotateClosedForm S.card A (u i)).val (t.1, none)
      (rotatePositions S.card A p.1)) =ᵐ[volume] fun p => (u i).val (t.1, none) p.1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (rotateClosedForm_value_rotate_ae A (u i) t.1)
  have hr (i : ι) : (fun p : X => (rotateClosedForm (n - S.card) B (v i)).val (t.2, none)
      (rotatePositions (n - S.card) B p.2)) =ᵐ[volume] fun p => (v i).val (t.2, none) p.2 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (rotateClosedForm_value_rotate_ae B (v i) t.2)
  filter_upwards [ae_all_iff.mpr hl, ae_all_iff.mpr hr] with p hp hp'
  unfold bodyFrameProductSumValue
  refine Finset.sum_congr rfl fun i _ => ?_
  change z i * ((rotateClosedForm S.card A (u i)).val (t.1, none) (rotatePositions S.card A p.1) *
    (rotateClosedForm (n - S.card) B (v i)).val (t.2, none) (rotatePositions (n - S.card) B p.2)) =
    z i * ((u i).val (t.1, none) p.1 * (v i).val (t.2, none) p.2)
  exact congrArg₂ (fun x y : ℂ => z i * (x * y)) (hp i) (hp' i)

/-- Keep the fragment frames fixed and apply each spatial rotation to its
own charge positions when evaluating the pair kernel. -/
def bodyFrameRotatedCrossKernelSum (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) {a b : ℕ} (K : Spatial → ℝ)
    (p : Positions a × Positions b) : ℝ :=
  signedChargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
    (fun i => A (bodyFrameChargePosition m ν false Z₁ p.1 i))
    (fun j => B (bodyFrameChargePosition m ν true Z₂ p.2 j)) K

theorem bodyFrameChargePosition_rotate (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) (A : Spatial ≃ₗᵢ[ℝ] Spatial)
    (p : Positions a) (j : FragmentChargeIndex m ν d a) :
    bodyFrameChargePosition m ν d (rotateConfiguration (nuclearFragment m ν d) A Z)
      (rotatePositions a A p) j = A (bodyFrameChargePosition m ν d Z p j) := by
  cases j <;> rfl

theorem bodyFrameCrossKernelSum_rotate (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (K : Spatial → ℝ) (p : Positions a × Positions b) :
    bodyFrameCrossKernelSum m ν (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) K (bodyFrameRotatePositions a b A B p) =
        bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ A B K p := by
  change signedChargeCrossSum _ _
    (bodyFrameChargePosition m ν false (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotatePositions a A p.1))
    (bodyFrameChargePosition m ν true (rotateConfiguration (nuclearFragment m ν true) B Z₂)
      (rotatePositions b B p.2)) K = _
  unfold bodyFrameRotatedCrossKernelSum
  rw [funext (bodyFrameChargePosition_rotate m ν false Z₁ A p.1),
    funext (bodyFrameChargePosition_rotate m ν true Z₂ B p.2)]

set_option maxHeartbeats 1200000 in
/-- Exact mixed kernel covariance under independent fragment rotations,
including equivalence of integrability in the two descriptions. -/
theorem bodyFrameProductKernelEntry_rotate {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (s : Spins n) (K : Spatial → ℝ) :
    let X := Positions S.card × Positions (n - S.card)
    let u' := fun i => rotateClosedForm S.card A (u i)
    let v' := fun i => rotateClosedForm (n - S.card) B (v i)
    let f (p : X) := (bodyFrameCrossKernelSum m ν (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) K p : ℂ) *
      conj (bodyFrameProductSumValue S u' v' z s p) * bodyFrameProductSumValue S u' v' z' s p
    let g (p : X) := (bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ A B K p : ℂ) *
      conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
    (Integrable f ↔ Integrable g) ∧ (∫ p, f p) = ∫ p, g p := by
  dsimp only
  let X := Positions S.card × Positions (n - S.card)
  let D := bodyFrameRotatePositions S.card (n - S.card) A B
  have hD := measurePreserving_bodyFrameRotatePositions S.card (n - S.card) A B
  let u' (i : ι) := rotateClosedForm S.card A (u i)
  let v' (i : ι) := rotateClosedForm (n - S.card) B (v i)
  let f (p : X) := (bodyFrameCrossKernelSum m ν (rotateConfiguration (nuclearFragment m ν false) A Z₁)
    (rotateConfiguration (nuclearFragment m ν true) B Z₂) K p : ℂ) *
      conj (bodyFrameProductSumValue S u' v' z s p) * bodyFrameProductSumValue S u' v' z' s p
  let g (p : X) := (bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ A B K p : ℂ) *
    conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p
  have h : (fun p => f (D p)) =ᵐ[volume] g := by
    filter_upwards [bodyFrameProductSumValue_rotate_ae S A B u v z s,
      bodyFrameProductSumValue_rotate_ae S A B u v z' s] with p hz hz'
    change bodyFrameProductSumValue S u' v' z s (D p) = _ at hz
    change bodyFrameProductSumValue S u' v' z' s (D p) = _ at hz'
    simp only [f, g, hz, hz', D, bodyFrameCrossKernelSum_rotate]
  change (Integrable f ↔ Integrable g) ∧ (∫ p, f p) = ∫ p, g p
  have hi : Integrable (fun p => f (D p)) ↔ Integrable f :=
    hD.integrable_comp_emb D.measurableEmbedding (g := f)
  exact ⟨hi.symm.trans (integrable_congr h),
    (hD.integral_comp D.measurableEmbedding f).symm.trans (integral_congr_ae h)⟩

/-- The transported multipole matrix, with all quantities integrated in the
original fragment frames and only the kernel depending on the rotations. -/
theorem bodyFrameMultipoleMatrixCoefficient_rotate {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (A B : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (k : Fin 6) :
    bodyFrameMultipoleMatrixCoefficient m ν (rotateConfiguration (nuclearFragment m ν false) A Z₁)
      (rotateConfiguration (nuclearFragment m ν true) B Z₂) S
      (fun i => rotateClosedForm S.card A (u i)) (fun i => rotateClosedForm (n - S.card) B (v i)) z z' e k =
    ∑ s : Spins n, ∫ p : Positions S.card × Positions (n - S.card),
      (bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ A B (fun w => coulombMultipoleCoeff e w k) p : ℂ) *
        conj (bodyFrameProductSumValue S u v z s p) * bodyFrameProductSumValue S u v z' s p := by
  unfold bodyFrameMultipoleMatrixCoefficient
  exact Finset.sum_congr rfl fun s _ =>
    (bodyFrameProductKernelEntry_rotate m ν Z₁ Z₂ S A B u v z z' s (fun w => coulombMultipoleCoeff e w k)).2

private theorem chargeDipole_comp_rotate {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Spatial) (A : Spatial ≃ₗᵢ[ℝ] Spatial) :
    chargeDipole q (fun i => A (x i)) = A (chargeDipole q x) := by
  simp only [chargeDipole, map_sum, map_smul]

theorem bodyFrameChargeDipole_eq (m : Molecule) (ν : Fin m.nuclei → Bool) (d : Bool)
    (Z : Configuration (nuclearFragment m ν d)) (p : Positions a) :
    chargeDipole (fragmentPointCharge m ν d) (bodyFrameChargePosition m ν d Z p) =
      fragmentShapeDipole m ν d Z - ∑ i, p i := by
  simp [chargeDipole, Fintype.sum_sum_type, fragmentPointCharge, bodyFrameChargePosition,
    fragmentShapeDipole, sub_eq_add_neg, ← Finset.sum_neg_distrib]

/-- The leading neutral term rotates the two dipoles independently in
their reference frames. -/
theorem bodyFrameRotatedCrossKernelSum_dipole (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (p : Positions a × Positions b)
    (ha : a = (nuclearFragment m ν false).electrons) (hb : b = (nuclearFragment m ν true).electrons) :
    bodyFrameRotatedCrossKernelSum m ν Z₁ Z₂ A B (fun w => coulombMultipoleCoeff e w 2) p =
      dipoleDipoleCoefficient e
        (A (fragmentShapeDipole m ν false Z₁ - ∑ i, p.1 i))
        (B (fragmentShapeDipole m ν true Z₂ - ∑ j, p.2 j)) := by
  let q := fragmentPointCharge m ν false (n := a)
  let q' := fragmentPointCharge m ν true (n := b)
  have hq : (∑ i, q i) = 0 := by
    dsimp only [q]
    rw [fragmentPointCharge_sum, ha, sub_self]
  have hq' : (∑ i, q' i) = 0 := by
    dsimp only [q']
    rw [fragmentPointCharge_sum, hb, sub_self]
  rw [← bodyFrameChargeDipole_eq m ν false Z₁ p.1, ← bodyFrameChargeDipole_eq m ν true Z₂ p.2,
    ← chargeDipole_comp_rotate _ _ A, ← chargeDipole_comp_rotate _ _ B]
  simp only [bodyFrameRotatedCrossKernelSum, signedChargeCrossSum, coulombMultipoleCoeff_two]
  exact (neutral_chargeCrossSum_leading q q' (fun i => A (bodyFrameChargePosition m ν false Z₁ p.1 i))
    (fun j => B (bodyFrameChargePosition m ν true Z₂ p.2 j)) e hq hq').2.2

end Isomerization
