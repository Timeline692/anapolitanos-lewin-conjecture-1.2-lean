import Isomerization.GroundDipoleDirectionField
import Isomerization.GroundDispersionSquareRoot

open Set
open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

private theorem continuous_dipoleDirectionPairing {n : ℕ} {ι : Type*} [Fintype ι]
    (W : {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) →L[ℂ] FermionAmbientL2 n)
    (T : FermionAmbientL2 n →L[ℂ] FermionAmbientL2 n) :
    Continuous (fun p : {e : Spatial // ‖e‖ = 1} × PiLp 2 (fun _ : ι => ℂ) =>
      inner ℂ (assignmentDipoleQuadraticField W p.2 p.1.val)
        (T (assignmentDipoleQuadraticField W p.2 p.1.val))) := by
  have hMap : Continuous (fun p : {e : Spatial // ‖e‖ = 1} × PiLp 2 (fun _ : ι => ℂ) =>
      (p.1.val, p.2)) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hF := (continuous_assignmentDipoleQuadraticField_prod W).comp hMap
  exact Continuous.inner (𝕜 := ℂ) hF (T.continuous.comp hF)

section Assignment

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
  {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
  {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
  {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
  {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
  {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}

local notation "H₀" => FermionAmbientL2 n
local notation "Directions" => {e : Spatial // ‖e‖ = 1}

variable {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}

set_option maxHeartbeats 2400000 in
/-- Applying the positive square root of the fixed physical reduced inverse
to the dipole source yields a trace-free Hilbert-valued quadratic whose
squared norm is the true dispersion coefficient. -/
theorem AssignmentNeutralDispersionModel.exists_harmonicDispersionCoefficients
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D) :
    ∃ A B : PiLp 2 (fun _ : ι => ℂ) → Fin 3 → H₀, (∀ z, ∑ i, A z i = 0) ∧
      ∀ c (e : Directions) z, D c e z = (‖dipoleDirectionQuadratic (A z) (B z) e.val‖ ^ 2 : ℝ) := by
  obtain ⟨W, T, hW, hT, hPair⟩ :=
    @AssignmentNeutralDispersionModel.exists_fixedDipoleQuadraticPairing n ι _ m ν σ Z₁ Z₂ h₁ h₂ u v D hD
  obtain ⟨L, _, _, hInner, _⟩ := exists_positive_squareRoot_pairing T hT
  let S := electronicRegionIndices (some ∘ σ) false
  obtain ⟨A, B, hA, hQuad⟩ :=
    assignmentDipoleQuadraticField_linear_image_coefficients S (0 : Positions n)
      (fragmentShapeDipole m ν false Z₁) (fragmentShapeDipole m ν true Z₂) u v W hW (L.restrictScalars ℝ)
  refine ⟨A, B, hA, ?_⟩
  intro c e z
  let f : H₀ := assignmentDipoleQuadraticField W z e.val
  have h : L f = dipoleDirectionQuadratic (A z) (B z) e.val := hQuad z e.val
  calc
    D c e z = inner ℂ f (T f) := hPair c e z
    _ = inner ℂ (L f) (L f) := (hInner f f).symm
    _ = (‖dipoleDirectionQuadratic (A z) (B z) e.val‖ ^ 2 : ℝ) := by
      rw [h, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl

/-- Unit normalization of a nonzero physical separation vector. -/
def dispersionSeparationDirection (x : Spatial) (hx : x ≠ 0) : Directions :=
  ⟨‖x‖⁻¹ • x, by
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']⟩

set_option maxHeartbeats 3000000 in
/-- At fixed oriented body frames, the harmonic exterior field has degree
-3. Its squared norm is the exact exterior order-six dispersion term. -/
theorem AssignmentNeutralDispersionModel.exists_harmonicExteriorDispersionField
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D) :
    ∃ Z : PiLp 2 (fun _ : ι => ℂ) → Spatial → H₀,
      (∀ z, ContDiffOn ℝ 2 (Z z) {x | x ≠ 0}) ∧
      (∀ z x (t : ℝ), 0 < t → Z z (t • x) = t ^ (-3 : ℤ) • Z z x) ∧
      (∀ z x, x ≠ 0 → fderiv ℝ (Z z) x x = (-3 : ℝ) • Z z x) ∧
      (∀ z x, x ≠ 0 →
        ∑ i, fderiv ℝ (fderiv ℝ (Z z)) x (dipoleDirectionAxis i) (dipoleDirectionAxis i) = 0) ∧
      ∀ c z x (hx : x ≠ 0), (D c (dispersionSeparationDirection x hx) z).re = ‖x‖ ^ 6 * ‖Z z x‖ ^ 2 := by
  letI : InnerProductSpace ℝ H₀ := InnerProductSpace.complexToReal
  obtain ⟨A, B, hA, hValue⟩ :=
    @AssignmentNeutralDispersionModel.exists_harmonicDispersionCoefficients n ι _ m ν σ Z₁ Z₂ h₁ h₂ u v D hD
  let Q (z : PiLp 2 (fun _ : ι => ℂ)) := dipoleDirectionQuadratic (A z) (B z)
  have hC (z : PiLp 2 (fun _ : ι => ℂ)) : ContDiffOn ℝ 2 (Q z) {x | x ≠ 0} :=
    (contDiff_dipoleDirectionQuadratic (A z) (B z)).contDiffOn
  have hHom (z : PiLp 2 (fun _ : ι => ℂ)) (x : Spatial) (t : ℝ) (_ : 0 < t) :
      Q z (t • x) = t ^ (2 : ℕ) • Q z x :=
    dipoleDirectionQuadratic_smul (A z) (B z) x t
  refine ⟨fun z => exteriorQuadraticDispersionField (Q z), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun z => contDiffOn_exteriorQuadraticDispersionField _ (hC z)
  · exact fun z x _ ht => exteriorQuadraticDispersionField_smul _ (hHom z) x ht
  · exact fun z _ hx => exteriorQuadraticDispersionField_euler _ (hC z) (hHom z) hx
  · intro z x hx
    exact exteriorQuadraticDispersionField_harmonic _ (hC z) (hHom z) hx
      (laplacian_dipoleDirectionQuadratic_ambient (A z) (B z) (hA z) x)
  · intro c z x hx
    let e := dispersionSeparationDirection x hx
    rw [hValue c e z, Complex.ofReal_re]
    have hScaled := exteriorQuadraticDispersionField_scaled_norm_sq (Q z) (hHom z) hx
    change ‖x‖ ^ (6 : ℕ) * ‖exteriorQuadraticDispersionField (Q z) x‖ ^ 2 =
      ‖exteriorQuadraticDispersionField (Q z) e.val‖ ^ 2 at hScaled
    change ‖x‖ ^ (6 : ℕ) * ‖exteriorQuadraticDispersionField (Q z) x‖ ^ 2 =
      ‖‖e.val‖ ^ (-5 : ℤ) • Q z e.val‖ ^ 2 at hScaled
    simpa only [e.property, one_zpow, one_smul] using hScaled.symm

set_option maxHeartbeats 1600000 in
/-- The physical dispersion is jointly continuous in the unit direction and
ground-space coefficients at fixed fragment orientations. -/
theorem AssignmentNeutralDispersionModel.continuous_direction_coefficients
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D) (c : Bool → Spatial) :
    Continuous (fun p : Directions × PiLp 2 (fun _ : ι => ℂ) => D c p.1 p.2) := by
  obtain ⟨W, T, _, _, hPair⟩ :=
    @AssignmentNeutralDispersionModel.exists_fixedDipoleQuadraticPairing n ι _ m ν σ Z₁ Z₂ h₁ h₂ u v D hD
  exact (continuous_dipoleDirectionPairing W T).congr (fun p => (hPair c p.1 p.2).symm)

end Assignment

end Isomerization
