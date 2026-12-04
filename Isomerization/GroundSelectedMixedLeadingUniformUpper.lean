import Isomerization.GroundMixedLeadingUniformUpper

open scoped BigOperators

noncomputable section
namespace Isomerization

open SpatialSO3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
/-- A fixed rigid sixth-order expansion gives one true-energy upper bound
for all normalized product mixtures and their leading permanent orders. -/
theorem exists_selected_groundMixedProduct_leading_upper_rigid_uniform
    {n : ℕ} {i j : Type*} [Fintype i] [Fintype j]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Q : ∀ d, Configuration (nuclearFragment m ν d)) (C r₀ : ℝ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (hN₁ : S.card = m₁.electrons) (hN₂ : n - S.card = m₂.electrons)
      (_ : 0 < S.card) (_ : 0 < n - S.card) (_ : 0 ≤ C)
      (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card)),
      (∀ l, IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u l)) →
      (∀ l, IsClosedFragmentGroundMinimizer m₂ (Q true) (n - S.card) (v l)) →
      let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
      (∀ A B : Spatial ≃ₗᵢ[ℝ] Spatial,
        let ZA := rotateConfiguration m₁ A (Q false)
        let ZB := rotateConfiguration m₂ B (Q true)
        let uA (l : i × j) := rotateClosedForm S.card A (u l.1)
        let vB (l : i × j) := rotateClosedForm (n - S.card) B (v l.2)
        ∃ D, AssignmentNeutralDispersionModel m ν σ ZA ZB hN₁.le hN₂.le uA vB D ∧
          AssignmentNeutralExpansionBound m ν σ ZA ZB uA vB D (fun Y _ _ => groundEnergy m Y) C r₀) →
      ∃ C₂ ≥ 0, ∀ (ρ : GroundCoefficientMixture i) (τ : GroundCoefficientMixture j) (p q : ℕ) (k : Fin 4),
        p + q = k.val + 2 →
        (∀ e ∈ complexNullCone, ∀ d < p, ρ.axialMoment m ν false (Q false) u e d = 0) →
        (∀ e ∈ complexNullCone, ∀ d < q, τ.axialMoment m ν true (Q true) v e d = 0) →
        ∀ (A B : SpatialSO3) (e : UnitSpatialSphere) (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
          r₀ ≤ r → c true - c false = r • e.val →
          nuclearFragmentConfiguration m Y ν false =
            translate m₁ (c false) (rotateConfiguration m₁ A.toIsometry (Q false)) →
          nuclearFragmentConfiguration m Y ν true =
            translate m₂ (c true) (rotateConfiguration m₂ B.toIsometry (Q true)) →
          r ^ (k.val + 3) * (groundEnergy m Y - E₀) ≤
            mixedProductBodyFrameCoefficient m ν (Q false) (Q true) S u v
              (fun a l => ρ.coefficient a l) (fun b l => τ.coefficient b l)
              ρ.weight τ.weight k.succ.succ e (A, B) + C₂ / r := by
  classical
  intro S m₁ m₂ hN₁ hN₂ hn₁ hn₂ hC u v hu hv E₀ hExpansion
  let u₀ (l : i × j) := u l.1
  let v₀ (l : i × j) := v l.2
  obtain ⟨M, hM, hPermanent⟩ := exists_neutral_permanent_coefficients_abs_le_rigid_uniform
    m ν σ (Q false) (Q true) u₀ v₀ hn₁ hn₂ hN₁ hN₂ (fun l => hu l.1) (fun l => hv l.2)
  refine ⟨4 * M + C, by positivity, ?_⟩
  intro ρ τ p q k hpq hLeft hRight A B e Y c r hr hSep hY₁ hY₂
  let ZA := rotateConfiguration m₁ A.toIsometry (Q false)
  let ZB := rotateConfiguration m₂ B.toIsometry (Q true)
  let uA (l : i × j) := rotateClosedForm S.card A.toIsometry (u₀ l)
  let vB (l : i × j) := rotateClosedForm (n - S.card) B.toIsometry (v₀ l)
  let e' : {e : Spatial // ‖e‖ = 1} :=
    ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩
  let zw (ab : Fin ρ.size × Fin τ.size) : EuclideanSpace ℂ (i × j) :=
    WithLp.toLp 2 (fun l => ρ.coefficient ab.1 l.1 * τ.coefficient ab.2 l.2)
  let weights (ab : Fin ρ.size × Fin τ.size) := ρ.weight ab.1 * τ.weight ab.2
  have hNorm (ab : Fin ρ.size × Fin τ.size) : ‖zw ab‖ = 1 :=
    (norm_productCoefficient (ρ.coefficient ab.1) (τ.coefficient ab.2)).trans
      (by rw [ρ.norm_coefficient, τ.norm_coefficient, mul_one])
  have hWeight (ab : Fin ρ.size × Fin τ.size) : 0 ≤ weights ab :=
    mul_nonneg (ρ.weight_nonneg ab.1) (τ.weight_nonneg ab.2)
  have hSum : ∑ ab, weights ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [weights, ← Finset.mul_sum, τ.sum_weight, mul_one, ρ.sum_weight]
  have huA (l : i × j) : IsClosedFragmentGroundMinimizer m₁ ZA S.card (uA l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ (Q false) A.toIsometry _ (hu l.1)
  have hvB (l : i × j) : IsClosedFragmentGroundMinimizer m₂ ZB (n - S.card) (vB l) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ (Q true) B.toIsometry _ (hv l.2)
  have hP (ab : Fin ρ.size × Fin τ.size) (d : Fin 4) :
      neutralRayleighCoefficient m ν ZA ZB S uA vB e.val (zw ab) 0 d ≤ M := by
    simpa only [neutralRayleighCoefficient, Complex.zero_re, ite_self, sub_zero] using (le_abs_self _).trans
      (hPermanent A.toIsometry B.toIsometry Y c e.val e'.property.le hY₁ hY₂ (zw ab) (hNorm ab).le d)
  have hZero (d : Fin 4) (hdk : d < k) :
      (∑ ab, weights ab * neutralRayleighCoefficient m ν ZA ZB S uA vB e.val (zw ab) 0 d) = 0 := by
    have hd : d.val < k.val := hdk
    exact mixedProduct_neutralRayleighCoefficient_eq_zero_of_total_degree_lt
      m ν (Q false) (Q true) S A.toIsometry B.toIsometry u v
      ρ.weight τ.weight (fun a l => ρ.coefficient a l) (fun b l => τ.coefficient b l)
      hn₁ hn₂ hN₁.le hN₂.le hu hv d (by omega) hLeft hRight e.val e'.property
  obtain ⟨D, hD, hBound⟩ := hExpansion A.toIsometry B.toIsometry
  have hUpper := hBound.fixed_ensemble_upper_scaled_leading_order hD hn₁ hn₂ huA hvB e'
    zw hNorm weights hWeight hSum hM k hP hZero Y c r hr hSep hY₁ hY₂
  simpa only [E₀, ZA, ZB, m₁, m₂, fullProductGroundEnergy, fragmentGroundEnergy_rotate, uA, vB, u₀, v₀, zw, weights,
    mixedProductBodyFrameCoefficient, neutralRayleighCoefficient, Complex.zero_re, ite_self, sub_zero] using hUpper

end Isomerization
