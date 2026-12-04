import Isomerization.AssignmentNeutralUniformFifth
import Isomerization.GroundMixedCoefficientProductIntegral
import Isomerization.GroundMixedDispersionDominated

open scoped BigOperators

noncomputable section
namespace Isomerization

private theorem scale_permanent_series_at_leading_order
    (a : Fin 4 → ℝ) {r C M : ℝ} (hr : 1 ≤ r) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (k : Fin 4) (hZero : ∀ j < k, a j = 0) (hBound : ∀ j, a j ≤ M) :
    r ^ (k.val + 3) * ((∑ j, a j / r ^ (j.val + 3)) + C / r ^ 7) ≤
      a k + (4 * M + C) / r := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let N := r ^ (k.val + 3)
  have hN : 0 ≤ N := pow_nonneg hr₀.le _
  have hLater {x : ℝ} {d : ℕ} (hx : 0 ≤ x) (hd : k.val + 3 < d) :
      N * (x / r ^ d) ≤ x / r := by
    have hPower : N * r ≤ r ^ d := by
      dsimp only [N]
      rw [← pow_succ]
      exact pow_le_pow_right₀ hr (by omega)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (pow_pos hr₀ _) hr₀).2
    calc
      _ = x * (N * r) := by ring
      _ ≤ x * r ^ d := mul_le_mul_of_nonneg_left hPower hx
  have hTerm (j : Fin 4) (hjk : j ≠ k) : N * (a j / r ^ (j.val + 3)) ≤ M / r := by
    rcases lt_or_gt_of_ne hjk with h | h
    · simpa only [hZero j h, zero_div, mul_zero] using div_nonneg hM hr₀.le
    · have hIndex : k.val < j.val := h
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hBound j) (pow_nonneg hr₀.le _)) hN).trans
        (hLater hM (by omega))
  have hk : N * (a k / r ^ (k.val + 3)) = a k := by
    dsimp only [N]
    field_simp [hr₀.ne']
  have hTail :
      (∑ j ∈ Finset.univ.erase k, N * (a j / r ^ (j.val + 3))) ≤ 4 * M / r := by
    calc
      _ ≤ ∑ _ ∈ Finset.univ.erase k, M / r :=
        Finset.sum_le_sum fun j hj => hTerm j (Finset.mem_erase.mp hj).1
      _ = ((Finset.univ.erase k).card : ℝ) * (M / r) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (M / r) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hM hr₀.le)
        exact_mod_cast (show (Finset.univ.erase k).card ≤ 4 from
          (Finset.card_le_card (Finset.erase_subset k Finset.univ)).trans (by simp))
      _ = _ := by rw [mul_div_assoc]
  have hSeries : N * (∑ j, a j / r ^ (j.val + 3)) ≤ a k + 4 * M / r := by
    rw [Finset.mul_sum, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k), hk]
    exact (add_le_add_right hTail (a k)).trans_eq (add_comm _ _)
  have hErr : N * (C / r ^ 7) ≤ C / r := hLater hC (by have := k.isLt; omega)
  calc
    _ = N * (∑ j, a j / r ^ (j.val + 3)) + N * (C / r ^ 7) := mul_add _ _ _
    _ ≤ (a k + 4 * M / r) + C / r := add_le_add hSeries hErr
    _ = _ := by rw [add_div, add_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
/-- A normalized ensemble with cancellation before (k) gives a
scaled upper bound at order (k+3) using a common permanent bound
for the later terms. -/
theorem AssignmentNeutralExpansionBound.fixed_ensemble_upper_scaled_leading_order
    {n : ℕ} {ι β : Type*} [Fintype ι] [Fintype β]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    {energy : Configuration m → (Bool → Spatial) → ℝ → ℝ} {C r₀ M : ℝ}
    (hBound : AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v D energy C r₀)
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (e : {e : Spatial // ‖e‖ = 1}) (z : β → PiLp 2 (fun _ : ι => ℂ)) (hz : ∀ b, ‖z b‖ = 1)
    (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) (hSum : ∑ b, w b = 1) (hM : 0 ≤ M)
    (k : Fin 4) :
    let S := electronicRegionIndices (some ∘ σ) false
    let p (j : Fin 4) := ∑ b, w b * neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val (z b) 0 j
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁ (nuclearFragment m ν true) Z₂ S
    (∀ b j, neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val (z b) 0 j ≤ M) →
    (∀ j < k, p j = 0) → ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ),
      r₀ ≤ r → c true - c false = r • e.val →
      nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
      nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
      r ^ (k.val + 3) * (energy Y c r - E₀) ≤ p k + (4 * M + C) / r := by
  intro S p E₀ hP hZero Y c r hr hSep hY₁ hY₂
  have hUpper : energy Y c r - E₀ ≤ (∑ j : Fin 4, p j / r ^ (j.val + 3)) + C / r ^ 7 := by
    simpa only [ite_self, sub_zero] using
      hBound.fixed_ensemble_rayleigh_upper_series_of_dispersion_lower_bound
        hD hn₁ hn₂ hu hv e z hz w hw hSum (fun d b => hD.re_nonneg d e (z b)) Y c r hr hSep hY₁ hY₂
  have hMixedBound (j : Fin 4) : p j ≤ M := by
    calc
      _ ≤ ∑ b, w b * M := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hP b j) (hw b)
      _ = _ := by rw [← Finset.sum_mul, hSum, one_mul]
  have hr₁ := hBound.2.1.trans hr
  exact (mul_le_mul_of_nonneg_left hUpper (pow_nonneg (zero_le_one.trans hr₁) _)).trans
    (scale_permanent_series_at_leading_order p hr₁ hBound.1 hM k hZero hMixedBound)

open SpatialSO3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
/-- One physical Rayleigh estimate on the selected complete neutral
ground bases covers every leading permanent degree and all labelled
rigid orientations of a normalized product reference. -/
theorem exists_neutralMolecular_mixedProduct_leading_upper_rigid_uniform
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ σ : Fin m.electrons → Bool, clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      (let S := electronicRegionIndices (some ∘ σ) false
       let m₁ := nuclearFragment m ν false
       let m₂ := nuclearFragment m ν true
       ∃ (h₁ : S.card = m₁.electrons) (h₂ : m.electrons - S.card = m₂.electrons),
         let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
         let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
         let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
         let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
         let u := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
         let v := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
         let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
         ∃ C r₀ : ℝ, 0 ≤ C ∧ 1 ≤ r₀ ∧
           ∀ (ρ : GroundCoefficientMixture I) (τ : GroundCoefficientMixture J) (p q : ℕ) (k : Fin 4),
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
                   (fun a i => ρ.coefficient a i) (fun b j => τ.coefficient b j) ρ.weight τ.weight k.succ.succ e (A, B) +
                   C / r) := by
  classical
  obtain ⟨σ, hσ, h₁, h₂, C, r₀, hC, hr₀, hExpansion⟩ :=
    exists_neutralMolecular_sixthOrder_expansion_rigid_uniform m ν Q hNuc₁ hNuc₂ hStrict
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let u := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁
  let v := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂
  let u₀ (ij : I × J) := u ij.1
  let v₀ (ij : I × J) := v ij.2
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card :=
    h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hu (i : I) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u i) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ i
  have hv (j : J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (v j) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ j
  obtain ⟨M, hM, hPermanent⟩ := exists_neutral_permanent_coefficients_abs_le_rigid_uniform
    m ν σ (Q false) (Q true) u₀ v₀ hn₁ hn₂ h₁ h₂ (fun ij => hu ij.1) (fun ij => hv ij.2)
  refine ⟨σ, hσ, h₁, h₂, 4 * M + C, r₀, by positivity, hr₀, ?_⟩
  intro ρ τ p q k hpq hLeft hRight A B e Y c r hr hSep hY₁ hY₂
  let ZA := rotateConfiguration m₁ A.toIsometry (Q false)
  let ZB := rotateConfiguration m₂ B.toIsometry (Q true)
  let uA (ij : I × J) := rotateClosedForm S.card A.toIsometry (u₀ ij)
  let vB (ij : I × J) := rotateClosedForm (m.electrons - S.card) B.toIsometry (v₀ ij)
  let e' : {e : Spatial // ‖e‖ = 1} :=
    ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩
  let zw (ab : Fin ρ.size × Fin τ.size) : EuclideanSpace ℂ (I × J) :=
    WithLp.toLp 2 (fun ij => ρ.coefficient ab.1 ij.1 * τ.coefficient ab.2 ij.2)
  let weights (ab : Fin ρ.size × Fin τ.size) := ρ.weight ab.1 * τ.weight ab.2
  have hNorm (ab : Fin ρ.size × Fin τ.size) : ‖zw ab‖ = 1 :=
    (norm_productCoefficient (ρ.coefficient ab.1) (τ.coefficient ab.2)).trans
      (by rw [ρ.norm_coefficient, τ.norm_coefficient, mul_one])
  have hWeight (ab : Fin ρ.size × Fin τ.size) : 0 ≤ weights ab :=
    mul_nonneg (ρ.weight_nonneg ab.1) (τ.weight_nonneg ab.2)
  have hSum : ∑ ab, weights ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [weights, ← Finset.mul_sum, τ.sum_weight, mul_one, ρ.sum_weight]
  have huA (ij : I × J) : IsClosedFragmentGroundMinimizer m₁ ZA S.card (uA ij) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ (Q false) A.toIsometry _ (hu ij.1)
  have hvB (ij : I × J) : IsClosedFragmentGroundMinimizer m₂ ZB (m.electrons - S.card) (vB ij) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ (Q true) B.toIsometry _ (hv ij.2)
  have hP (ab : Fin ρ.size × Fin τ.size) (j : Fin 4) :
      neutralRayleighCoefficient m ν ZA ZB S uA vB e.val (zw ab) 0 j ≤ M := by
    simpa only [neutralRayleighCoefficient, Complex.zero_re, ite_self, sub_zero] using (le_abs_self _).trans
      (hPermanent A.toIsometry B.toIsometry Y c e.val e'.property.le hY₁ hY₂ (zw ab) (hNorm ab).le j)
  have hZero (j : Fin 4) (hjk : j < k) :
      (∑ ab, weights ab * neutralRayleighCoefficient m ν ZA ZB S uA vB e.val (zw ab) 0 j) = 0 := by
    have hj : j.val < k.val := hjk
    exact mixedProduct_neutralRayleighCoefficient_eq_zero_of_total_degree_lt
      m ν (Q false) (Q true) S A.toIsometry B.toIsometry u v
      ρ.weight τ.weight (fun a i => ρ.coefficient a i) (fun b j => τ.coefficient b j)
      hn₁ hn₂ h₁.le h₂.le hu hv j (by omega) hLeft hRight e.val e'.property
  obtain ⟨D, hD, hBound⟩ := hExpansion A.toIsometry B.toIsometry
  have hUpper := hBound.fixed_ensemble_upper_scaled_leading_order hD hn₁ hn₂ huA hvB e'
    zw hNorm weights hWeight hSum hM k hP hZero Y c r hr hSep hY₁ hY₂
  simpa only [ZA, ZB, fullProductGroundEnergy, fragmentGroundEnergy_rotate, uA, vB, u₀, v₀, zw, weights,
    mixedProductBodyFrameCoefficient, neutralRayleighCoefficient, Complex.zero_re, ite_self, sub_zero] using hUpper

end Isomerization
