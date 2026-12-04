import Isomerization.DipoleBodyTensor
import Isomerization.NeutralDispersionBodyFrame

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

local notation "Direction" => {e : Spatial // ‖e‖ = 1}

private theorem sum_spinor_ae {n : ℕ} {κ : Type*} [Fintype κ]
    (f : κ → FermionAmbientL2 n) (s : Spins n) (g : κ → Positions n → ℂ)
    (h : ∀ k, (f k s : Positions n → ℂ) =ᵐ[volume] g k) :
    ((∑ k, f k) s : Positions n → ℂ) =ᵐ[volume] fun x => ∑ k, g k x := by
  classical
  have hSum (t : Finset κ) : ((∑ k ∈ t, f k) s : Positions n → ℂ) =ᵐ[volume]
      fun x => ∑ k ∈ t, g k x := by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, PiLp.zero_apply] using
        (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Positions n))))
    | @insert a t hat ih =>
      simp only [Finset.sum_insert hat, PiLp.add_apply]
      filter_upwards [Lp.coeFn_add (f a s) ((∑ k ∈ t, f k) s), h a, ih] with x hAdd ha ht
      rw [hAdd, Pi.add_apply, ha, ht]
  exact hSum Finset.univ

set_option maxHeartbeats 3400000 in
/-- From actual body-frame sources at all orthogonal orientations, the fixed
Cartesian components give one jointly continuous source at all proper rotations,
separation directions, and coefficient vectors. -/
theorem continuous_bodyFrameRotatedDipoleSource
    {n : ℕ} {ι : Type*} [Fintype ι] (S : Finset (Fin n)) (d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (W : (Spatial ≃ₗᵢ[ℝ] Spatial) → (Spatial ≃ₗᵢ[ℝ] Spatial) → Direction →
      PiLp 2 (fun _ : ι => ℂ) →L[ℂ] FermionAmbientL2 n)
    (hW : ∀ A B e z s, (W A B e z s : Positions n → ℂ) =ᵐ[volume]
      bodyFrameRotatedDipoleSourceSpinor S A B e.val d₁ d₂ u v (fun i => z i) s) :
    Continuous (fun p : SpatialSO3 × SpatialSO3 × Direction × PiLp 2 (fun _ : ι => ℂ) =>
      W (SpatialSO3.toIsometry p.1) (SpatialSO3.toIsometry p.2.1) p.2.2.1 p.2.2.2) := by
  let e₀ : Direction := ⟨dipoleDirectionAxis 0, norm_dipoleDirectionAxis 0⟩
  let X := SpatialSO3 × SpatialSO3 × Direction × PiLp 2 (fun _ : ι => ℂ)
  let C (i j : Fin 3) : PiLp 2 (fun _ : ι => ℂ) →L[ℂ] FermionAmbientL2 n :=
    (-1 / 4 : ℂ) • (W (dipoleBodyCoordinateSwap i) (dipoleBodyCoordinateSwap j) e₀ +
      W (dipoleBodyCoordinateSwap i) ((dipoleBodyCoordinateSwap j).trans dipoleBodyHalfTurn) e₀)
  let L (x : Positions n) := d₁ - ∑ i, (electronicClusterFinSplit S x).1 i
  let R (x : Positions n) := d₂ - ∑ j, (electronicClusterFinSplit S x).2 j
  let G (z : PiLp 2 (fun _ : ι => ℂ)) (s : Spins n) (x : Positions n) :=
    bodyFrameProductSumValue S u v (fun i => z i) s (electronicClusterFinSplit S x)
  have hC (i j : Fin 3) (z : PiLp 2 (fun _ : ι => ℂ)) (s : Spins n) :
      (C i j z s : Positions n → ℂ) =ᵐ[volume] fun x => (L x i * R x j) • G z s x := by
    let a := W (dipoleBodyCoordinateSwap i) (dipoleBodyCoordinateSwap j) e₀ z
    let b := W (dipoleBodyCoordinateSwap i) ((dipoleBodyCoordinateSwap j).trans dipoleBodyHalfTurn) e₀ z
    change ((((-1 / 4 : ℂ) • (a + b)) s) : Positions n → ℂ) =ᵐ[volume] _
    simp only [PiLp.smul_apply, PiLp.add_apply]
    filter_upwards [Lp.coeFn_smul (-1 / 4 : ℂ) (a s + b s), Lp.coeFn_add (a s) (b s),
      hW (dipoleBodyCoordinateSwap i) (dipoleBodyCoordinateSwap j) e₀ z s,
      hW (dipoleBodyCoordinateSwap i) ((dipoleBodyCoordinateSwap j).trans dipoleBodyHalfTurn) e₀ z s]
      with x hScalar hAdd ha hb
    rw [hScalar, Pi.smul_apply, hAdd, Pi.add_apply, ha, hb]
    let c₁ := dipoleDipoleCoefficient e₀.val (dipoleBodyCoordinateSwap i (L x)) (dipoleBodyCoordinateSwap j (R x))
    let c₂ := dipoleDipoleCoefficient e₀.val (dipoleBodyCoordinateSwap i (L x))
      (dipoleBodyHalfTurn (dipoleBodyCoordinateSwap j (R x)))
    change (-1 / 4 : ℂ) • (c₁ • G z s x + c₂ • G z s x) = (L x i * R x j) • G z s x
    have hCoeff : c₁ + c₂ = -4 * L x i * R x j := dipoleDipoleCoefficient_add_halfTurn_swap (L x) (R x) i j
    simp only [Complex.real_smul, smul_eq_mul, ← add_mul, ← Complex.ofReal_add, hCoeff]
    push_cast
    ring
  let K (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Direction) (i j : Fin 3) :=
    dipoleDipoleCoefficient e.val (A (dipoleDirectionAxis i)) (B (dipoleDirectionAxis j))
  have hTensor (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Direction) (z : PiLp 2 (fun _ : ι => ℂ)) :
      W A B e z = ∑ i, ∑ j, (K A B e i j : ℂ) • C i j z := by
    apply PiLp.ext
    intro s
    apply Lp.ext
    have hTerm (i j : Fin 3) : (((K A B e i j : ℂ) • C i j z) s : Positions n → ℂ) =ᵐ[volume]
        fun x => (K A B e i j : ℂ) * ((L x i * R x j : ℝ) : ℂ) * G z s x := by
      simp only [PiLp.smul_apply]
      filter_upwards [Lp.coeFn_smul (K A B e i j : ℂ) (C i j z s), hC i j z s] with x hScale hCoeff
      rw [hScale, Pi.smul_apply, hCoeff, Complex.real_smul, smul_eq_mul, mul_assoc]
    have hSum := sum_spinor_ae (fun i : Fin 3 => ∑ j : Fin 3, (K A B e i j : ℂ) • C i j z) s _
      (fun i => sum_spinor_ae (fun j : Fin 3 => (K A B e i j : ℂ) • C i j z) s _ (hTerm i))
    filter_upwards [hW A B e z s, hSum] with x hx hSumx
    rw [hx, hSumx]
    change dipoleDipoleCoefficient e.val (A (L x)) (B (R x)) • G z s x = _
    rw [dipoleDipoleCoefficient_body_tensor]
    simp only [Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, K]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hAxis (i : Fin 3) : Continuous (fun A : SpatialSO3 => SpatialSO3.toIsometry A (dipoleDirectionAxis i)) := by
    let a : UnitSpatialSphere := ⟨dipoleDirectionAxis i, by
      simpa only [Metric.mem_sphere, dist_zero_right] using norm_dipoleDirectionAxis i⟩
    exact continuous_subtype_val.comp (SpatialSO3.continuous_axis a)
  have hE : Continuous (fun p : X => p.2.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hK (i j : Fin 3) : Continuous (fun p : X => K (SpatialSO3.toIsometry p.1)
      (SpatialSO3.toIsometry p.2.1) p.2.2.1 i j) := by
    let a := (hAxis i).comp (continuous_fst : Continuous (fun p : X => p.1))
    let b := (hAxis j).comp (continuous_fst.comp continuous_snd : Continuous (fun p : X => p.2.1))
    unfold K dipoleDipoleCoefficient
    exact (a.inner b).sub ((continuous_const.mul (hE.inner a)).mul (hE.inner b))
  simp_rw [hTensor]
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (Complex.continuous_ofReal.comp (hK i j)).smul
      ((C i j).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

set_option maxHeartbeats 8500000 in
/-- The actual independently rotated dispersion models are represented by a
single continuous field in the rotations, direction, and ground coefficients.
Its value agrees with the physical dispersion for every placement because the
same body-frame source can be paired with a fixed reduced inverse. -/
theorem exists_continuous_assignmentDispersion_bodyTensor
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    (D : (Spatial ≃ₗᵢ[ℝ] Spatial) → (Spatial ≃ₗᵢ[ℝ] Spatial) →
      (Bool → Spatial) → Direction → PiLp 2 (fun _ : ι => ℂ) → ℂ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    let hb₁ := fragmentBindingCondition_of_le_charge m₁ Z₁ h₁
    let hb₂ := fragmentBindingCondition_of_le_charge m₂ Z₂ h₂
    let S₀ := fullProductGroundComplementFormDomain m₁ Z₁ m₂ Z₂ S hb₁ hb₂
    (∀ A B, AssignmentNeutralDispersionModel m ν σ (rotateConfiguration m₁ A Z₁)
        (rotateConfiguration m₂ B Z₂) h₁ h₂ (fun i => rotateClosedForm S.card A (u i))
        (fun i => rotateClosedForm (n - S.card) B (v i)) (D A B)) →
    ∀ U : FermionAmbientL2 n →L[ℂ] S₀,
      AssignmentReferenceWeakInverse m₁ Z₁ m₂ Z₂ S hb₁ hb₂ (fullProductGroundEnergy m₁ Z₁ m₂ Z₂ S) U →
      ∃ F : SpatialSO3 × SpatialSO3 × Direction × PiLp 2 (fun _ : ι => ℂ) → ℂ,
        Continuous F ∧ ∀ c A B e z, F (A, B, e, z) = D (SpatialSO3.toIsometry A) (SpatialSO3.toIsometry B) c e z := by
  intro S m₁ m₂ hb₁ hb₂ S₀ hD U hU
  choose W hW hPair using fun A B e =>
    AssignmentNeutralDispersionModel.exists_bodyFrame_source_pairing A B e (hD A B) U hU
  let X := SpatialSO3 × SpatialSO3 × Direction × PiLp 2 (fun _ : ι => ℂ)
  let J := (fullProductAmbientEmbedding S).comp S₀.subtypeL
  let f (p : X) := W (SpatialSO3.toIsometry p.1) (SpatialSO3.toIsometry p.2.1) p.2.2.1 p.2.2.2
  have hF : Continuous f := continuous_bodyFrameRotatedDipoleSource S
    (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v W hW
  refine ⟨fun p => inner ℂ (f p) (J (U (f p))), hF.inner (J.continuous.comp (U.continuous.comp hF)), ?_⟩
  intro c A B e z
  exact (hPair (SpatialSO3.toIsometry A) (SpatialSO3.toIsometry B) e c z).symm

end Isomerization
