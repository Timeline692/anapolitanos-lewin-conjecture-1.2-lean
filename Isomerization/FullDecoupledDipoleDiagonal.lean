import Isomerization.FullDecoupledScaledInverse
import Isomerization.GroundDipoleSourceTail

open MeasureTheory

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

set_option maxHeartbeats 900000 in
/-- At a fixed cell, apply the scaled-inverse bound directly to a physical
dipole source for each unit coefficient vector. -/
theorem exists_fullDecoupledGroundDipoleDiagonal_fixed
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (hb₁ : FragmentBindingCondition m₁ Y₁ S.card) (hb₂ : FragmentBindingCondition m₂ Y₂ (n - S.card))
    {g : ℝ} (hg : 0 < g) (hGap : BoundDecoupledFragmentProductGap m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g)
    (a b : Spatial) (Ω : Set (Positions n)) {R B D L : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hRB : 6 * B ≤ R)
    (hD : 0 ≤ D) (hL : 0 ≤ L)
    {ι : Type*} [Fintype ι] (d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    {A M : ℝ} :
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
    (∀ e : Spatial, ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
      ∃ w : H, (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
          groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
        ‖w‖ ≤ M ∧ ‖w - T w‖ ≤ A / R) →
    ∃ U : H →L[ℂ] Q0, ∃ UR : H →L[ℂ] Q,
      (∀ t (w : fullProductFormDomain S),
        fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (U t).val = inner ℂ (J0 w) (t - P0 t)) ∧
      (∀ t (w : Q), BD w.val (UR t).val = inner ℂ (JD w.val) t) ∧
      ‖(JD.comp Q.subtypeL).comp UR‖ ≤ (g / 2)⁻¹ ∧
      ∀ e : Spatial, ‖e‖ ≤ 1 → ∀ z : PiLp 2 (fun _ : ι => ℂ), ‖z‖ = 1 →
        ∃ w : H, (∀ s, (w s : Positions n → ℂ) =ᵐ[volume]
          groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s) ∧
          ‖w‖ ≤ M ∧ ‖w - T w‖ ≤ A / R ∧
          ‖inner ℂ (T w - P (T w)) (JD (UR (T w)).val) -
            inner ℂ w (J0 (U w).val)‖ ≤
          ((Cw / (g / 2)) * M + (3 * (A + B * M) + (3 * B) * M) * g⁻¹) * M / R := by
  dsimp only
  intro hsupp hslope hcurve hK hSource
  have hData := @exists_fullDecoupledScaledInversePairing n m₁ Y₁ m₂ Y₂ S hb₁ hb₂ g hg hGap
    a b Ω R B D L hR hB hRB hD hL hsupp hslope hcurve hK
  obtain ⟨U, UR, hU, hUR, hNorm, hPair⟩ := hData
  refine ⟨U, UR, ?_, ?_, ?_, ?_⟩
  · exact hU
  · exact hUR
  · exact hNorm
  intro e he z hz
  have hwData := hSource e he z hz
  let w := Classical.choose hwData
  have hwData' := Classical.choose_spec hwData
  have hw := hwData'.1
  have hwM := hwData'.2.1
  have hwA := hwData'.2.2
  refine ⟨w, hw, hwM, hwA, ?_⟩
  have hwM' : ‖w‖ ≤ M * 1 := (mul_one M).symm ▸ hwM
  have hwA' : ‖w - ambientScaledProductBallCutoff (fun i => if i ∈ S then a else b) R w‖ ≤
      (A / R) * 1 := (mul_one (A / R)).symm ▸ hwA
  have h := hPair w w (A := A) (M := M) (μ := 1) (ν := 1) hwM' hwM' hwA'
  exact h.trans_eq ((mul_one _).trans (mul_one _))

end Isomerization

#print axioms Isomerization.exists_fullDecoupledGroundDipoleDiagonal_fixed
