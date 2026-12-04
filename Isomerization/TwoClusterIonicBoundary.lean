import Isomerization.BoundFragmentBallTrial
import Isomerization.NeutralCoulombSource
import Isomerization.ClusterProductTrial
import Isomerization.OptimalAllocationBinding
import Isomerization.TwoClusterNeutralBoundary

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace Isomerization

private theorem inverse_norm_sub_center_le (d z : Spatial) {r η : ℝ}
    (hr : 0 < r) (hη : 0 ≤ η) (hSmall : η ≤ 1 / 4) (hd : ‖d‖ = r) (hz : ‖z‖ ≤ 2 * η * r) :
    |‖d + z‖⁻¹ - r⁻¹| ≤ 4 * η / r := by
  have hDiff : |‖d + z‖ - r| ≤ ‖z‖ := by
    rw [← hd]
    simpa using abs_norm_sub_norm_le (d + z) d
  have hHalf : r / 2 ≤ ‖d + z‖ := by
    have h := neg_abs_le (‖d + z‖ - r)
    nlinarith only [h, hDiff, hz, mul_le_mul_of_nonneg_right hSmall hr.le]
  have hPos : 0 < ‖d + z‖ := (by positivity : 0 < r / 2).trans_le hHalf
  rw [inv_sub_inv hPos.ne' hr.ne', abs_div, abs_of_pos (mul_pos hPos hr), abs_sub_comm]
  calc
    _ ≤ (2 * η * r) / (r / 2 * r) :=
      div_le_div₀ (by positivity) (hDiff.trans hz) (by positivity) (mul_le_mul_of_nonneg_right hHalf hr.le)
    _ = _ := by field_simp; ring

open private abs_signedChargeCrossSum_sub_le_uniform from Isomerization.NeutralCoulombSource in
/-- With radii at most `η * r`, the actual signed cross Coulomb potential
differs from its monopole by at most the total absolute charge product
times `4 * η / r`. -/
theorem clusterCrossCoulomb_sub_monopole_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (x : Positions a) (y : Positions b) (c₁ c₂ : Spatial)
    {r η : ℝ} (hr : 0 < r) (hη : 0 ≤ η) (hSmall : η ≤ 1 / 4) (hSep : ‖c₂ - c₁‖ = r)
    (h₁ : ∀ i, ‖fragmentChargePosition m Y ν false x i - c₁‖ ≤ η * r)
    (h₂ : ∀ j, ‖fragmentChargePosition m Y ν true y j - c₂‖ ≤ η * r) :
    |clusterCrossCoulomb m Y ν x y -
      (((nuclearFragment m ν false).electrons : ℝ) - a) *
        (((nuclearFragment m ν true).electrons : ℝ) - b) / r| ≤
      (4 * η / r) * (((nuclearFragment m ν false).electrons : ℝ) + a) *
        (((nuclearFragment m ν true).electrons : ℝ) + b) := by
  let q : FragmentChargeIndex m ν false a → ℝ := fragmentPointCharge m ν false
  let p : FragmentChargeIndex m ν true b → ℝ := fragmentPointCharge m ν true
  let u i := fragmentChargePosition m Y ν false x i - c₁
  let v j := fragmentChargePosition m Y ν true y j - c₂
  have hConst : signedChargeCrossSum q p u v (fun _ => r⁻¹) =
      (((nuclearFragment m ν false).electrons : ℝ) - a) *
        (((nuclearFragment m ν true).electrons : ℝ) - b) / r := by
    have h := show signedChargeCrossSum q p u v (fun _ => r⁻¹) = (∑ i, q i) * (∑ j, p j) * r⁻¹ by
      simp only [signedChargeCrossSum, ← Finset.sum_mul, ← Finset.mul_sum]
    simpa only [q, p, fragmentPointCharge_sum, div_eq_mul_inv] using h
  have h := abs_signedChargeCrossSum_sub_le_uniform q p u v
    (fun z => ‖(c₂ - c₁) + z‖⁻¹) (fun _ => r⁻¹) (A := 4 * η / r) fun i j =>
      inverse_norm_sub_center_le _ _ hr hη hSmall hSep
        ((norm_sub_le (v j) (u i)).trans (by linarith only [h₁ i, h₂ j]))
  rw [hConst] at h
  rw [clusterCrossCoulomb_signedChargeCrossSum m Y ν x y c₁ c₂]
  simpa only [q, p, absChargeSum_fragmentPointCharge] using h

open private clusterCrossDensity clusterCrossDensity_integrable from Isomerization.ClusterProductEnergy in
private theorem clusterCrossFormExpectation_le_of_supported_pointwise {n : ℕ}
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (S : Finset (Fin n))
    (ψ : Spinor S.card) (u : Spinor (n - S.card)) (hψ : testState ψ) (hu : testState u)
    {C : ℝ} (h : ∀ s t x y, ψ s x ≠ 0 → u t y ≠ 0 → clusterCrossCoulomb m Y ν x y ≤ C) :
    clusterCrossFormExpectation m Y ν S ψ u ≤ C := by
  have hst (s : Spins S.card) (t : Spins (n - S.card)) :
      (∫ p, clusterCrossDensity m Y ν S ψ u s t p) ≤ C * ((∫ x, ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2) := by
    let W (p : Positions S.card × Positions (n - S.card)) := ‖ψ s p.1‖ ^ 2 * ‖u t p.2‖ ^ 2
    have hW : Integrable W := (continuous_compact_mass_integrable (hψ.2.1 s).1.continuous (hψ.2.1 s).2).mul_prod
      (continuous_compact_mass_integrable (hu.2.1 t).1.continuous (hu.2.1 t).2)
    rw [← integral_prod_mul (fun x => ‖ψ s x‖ ^ 2) (fun y => ‖u t y‖ ^ 2), ← integral_const_mul]
    refine integral_mono (clusterCrossDensity_integrable m Y ν S ψ u hψ.2.1 hu.2.1 s t)
      (hW.const_mul C) fun p => ?_
    change clusterCrossCoulomb m Y ν p.1 p.2 * W p ≤ C * W p
    by_cases h₁ : ψ s p.1 = 0
    · simp [W, h₁]
    by_cases h₂ : u t p.2 = 0
    · simp [W, h₂]
    exact mul_le_mul_of_nonneg_right (h s t p.1 p.2 h₁ h₂) (by dsimp only [W]; positivity)
  change (∑ s, ∑ t, ∫ p, clusterCrossDensity m Y ν S ψ u s t p) ≤ C
  calc
    _ ≤ ∑ s, ∑ t, C * ((∫ x, ‖ψ s x‖ ^ 2) * ∫ y, ‖u t y‖ ^ 2) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hst s t
    _ = C * (mass ψ * mass u) := by simp only [← Finset.mul_sum, ← Finset.sum_mul, mass]
    _ = C := by rw [hψ.2.2, hu.2.2, one_mul, mul_one]

set_option maxHeartbeats 7000000 in
/-- Two bound fragments with opposite nonzero charges have strict
variational binding on all sufficiently separated rigid translations.
The compound may have any total charge. -/
theorem exists_fragmentGroundEnergy_lt_ionicFragmentSum_on_separated_layouts {n : ℕ}
    (m : Molecule) (ν : Fin m.nuclei → Bool) (Z : ∀ b, Configuration (nuclearFragment m ν b))
    (S : Finset (Fin n))
    (hAttractive : (((nuclearFragment m ν false).electrons : ℝ) - S.card) *
      (((nuclearFragment m ν true).electrons : ℝ) - (n - S.card : ℕ)) < 0)
    (hBind₁ : FragmentBindingCondition (nuclearFragment m ν false) (Z false) S.card)
    (hBind₂ : FragmentBindingCondition (nuclearFragment m ν true) (Z true) (n - S.card)) :
    ∃ L : ℝ, ∀ (Y : Configuration m) (c : Bool → Spatial) (r : ℝ), L ≤ r →
      ‖c true - c false‖ = r →
      (∀ b, nuclearFragmentConfiguration m Y ν b = translate (nuclearFragment m ν b) (c b) (Z b)) →
      fragmentGroundEnergy m Y n <
        fragmentGroundEnergy (nuclearFragment m ν false) (Z false) S.card +
        fragmentGroundEnergy (nuclearFragment m ν true) (Z true) (n - S.card) := by
  obtain ⟨C₁, R₁, hC₁, hR₁, hTrial₁⟩ :=
    exists_supported_fragmentTrial_inverseSquare_of_binding _ (Z false) hBind₁
  obtain ⟨C₂, R₂, hC₂, hR₂, hTrial₂⟩ :=
    exists_supported_fragmentTrial_inverseSquare_of_binding _ (Z true) hBind₂
  let q₁ : ℝ := ((nuclearFragment m ν false).electrons : ℝ) - S.card
  let q₂ : ℝ := ((nuclearFragment m ν true).electrons : ℝ) - (n - S.card : ℕ)
  let γ : ℝ := -(q₁ * q₂) / 2
  have hγ : 0 < γ := by dsimp only [γ]; linarith only [hAttractive]
  let M : ℝ := (((nuclearFragment m ν false).electrons : ℝ) + S.card) *
    (((nuclearFragment m ν true).electrons : ℝ) + (n - S.card : ℕ))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let η : ℝ := min (1 / 4) (γ / (4 * (M + 1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηSmall : η ≤ 1 / 4 := min_le_left _ _
  have hηM : 4 * η * M ≤ γ := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (M + 1))).mp (min_le_right (1 / 4) (γ / (4 * (M + 1))))
    change η * (4 * (M + 1)) ≤ γ at h
    nlinarith only [h, hη]
  let B : ℝ := ∑ b : Bool, ∑ i : Fin (nuclearFragment m ν b).nuclei, ‖(Z b).val i‖
  let L := max (max 1 (B / η)) (max (4 * max R₁ R₂ / η) (16 * (C₁ + C₂) / (γ * η ^ 2)))
  refine ⟨L, fun Y c r hL hSep hY => ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le ((le_max_left 1 (B / η)).trans ((le_max_left _ _).trans hL))
  have hBr : B ≤ η * r := by
    have h := (div_le_iff₀ hη).mp ((le_max_right 1 (B / η)).trans ((le_max_left _ _).trans hL))
    simpa only [mul_comm r η] using h
  let R := η * r / 4
  have hR : max R₁ R₂ ≤ R := by
    have h := (div_le_iff₀ hη).mp ((le_max_left (4 * max R₁ R₂ / η) _).trans ((le_max_right _ _).trans hL))
    dsimp only [R]
    linarith only [h]
  have hRad b (i : Fin (nuclearFragment m ν b).nuclei) :
      ‖(nuclearFragmentConfiguration m Y ν b).val i - c b‖ ≤ η * r := by
    rw [hY b]
    change ‖(Z b).val i + c b - c b‖ ≤ _
    rw [add_sub_cancel_right]
    exact (Finset.single_le_sum (fun j _ => norm_nonneg ((Z b).val j)) (Finset.mem_univ i)).trans
      ((Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun j _ => norm_nonneg ((Z a).val j))
        (Finset.mem_univ b)).trans hBr)
  obtain ⟨ψ, hψ, hψSupp, hE₁⟩ := hTrial₁ R ((le_max_left _ _).trans hR) (c false)
  obtain ⟨u, hu, huSupp, hE₂⟩ := hTrial₂ R ((le_max_right _ _).trans hR) (c true)
  have hRadius : 4 * R = η * r := by dsimp only [R]; ring
  have hDisjoint : Disjoint (Metric.closedBall (c false) (η * r)) (Metric.closedBall (c true) (η * r)) := by
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have h := dist_triangle (c true) x (c false)
    rw [dist_eq_norm, hSep, dist_comm (c true) x] at h
    have h₁' := Metric.mem_closedBall.mp h₁
    have h₂' := Metric.mem_closedBall.mp h₂
    nlinarith only [h, h₁', h₂', mul_le_mul_of_nonneg_right hηSmall hr.le, hr]
  obtain ⟨w, hw, hForm, _⟩ := exists_clusterProduct_trial_energy_eq m Y S hψ hu
    Metric.isClosed_closedBall Metric.isClosed_closedBall hDisjoint
    (fun s x hx i => Metric.mem_closedBall.mpr (hRadius ▸ (hψSupp s x hx i).le))
    (fun t y hy j => Metric.mem_closedBall.mpr (hRadius ▸ (huSupp t y hy j).le))
  have hCross : clusterCrossFormExpectation m Y ν S ψ u ≤ -γ / r := by
    apply clusterCrossFormExpectation_le_of_supported_pointwise m Y ν S ψ u hψ hu
    intro s t x y hx hy
    have hLeft (i) : ‖fragmentChargePosition m Y ν false x i - c false‖ ≤ η * r := by
      rcases i with a | j
      · exact hRad false a
      · exact (dist_eq_norm (x j) (c false)).symm ▸ (hRadius ▸ (hψSupp s x hx j).le)
    have hRight (j) : ‖fragmentChargePosition m Y ν true y j - c true‖ ≤ η * r := by
      rcases j with a | k
      · exact hRad true a
      · exact (dist_eq_norm (y k) (c true)).symm ▸ (hRadius ▸ (huSupp t y hy k).le)
    have hAbs := clusterCrossCoulomb_sub_monopole_le m Y ν x y (c false) (c true)
      hr hη.le hηSmall hSep hLeft hRight
    have hErr : clusterCrossCoulomb m Y ν x y - q₁ * q₂ / r ≤ (4 * η * M) / r := by
      have h := (le_abs_self _).trans hAbs
      dsimp only [M]
      convert h using 1
      ring
    have hMonopole : q₁ * q₂ = -(2 * γ) := by dsimp only [γ]; ring
    rw [hMonopole, neg_div, mul_div_assoc] at hErr
    rw [neg_div]
    have hB := div_le_div_of_nonneg_right hηM hr.le
    linarith only [hErr, hB]
  have hRaw := unnormalizedFragmentEnergyForm_clusterProduct m Y ν S ψ u hψ.2.1 hu.2.1
  have hProduct : fragmentEnergyForm m Y n w =
      fragmentEnergyForm (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) S.card ψ +
      fragmentEnergyForm (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) (n - S.card) u +
      clusterCrossFormExpectation m Y ν S ψ u := by
    rw [hForm]
    simpa only [unnormalizedFragmentEnergyForm, fragmentEnergyForm, mass_clusterProduct,
      hψ.2.2, hu.2.2, mul_one, one_mul, add_sub_assoc] using hRaw
  have hBudget : C₁ / R ^ 2 + C₂ / R ^ 2 ≤ γ / r := by
    have hb := (div_le_iff₀ (by positivity : 0 < γ * η ^ 2)).mp
      ((le_max_right (4 * max R₁ R₂ / η) (16 * (C₁ + C₂) / (γ * η ^ 2))).trans ((le_max_right _ _).trans hL))
    rw [← add_div]
    apply (div_le_iff₀ (by positivity : 0 < R ^ 2)).mpr
    have hEq : γ / r * R ^ 2 = r * (γ * η ^ 2) / 16 := by
      dsimp only [R]
      field_simp
      ring
    rw [hEq]
    linarith only [hb]
  apply (fragmentGroundEnergy_le_trial m Y hw).trans_lt
  rw [hProduct, hY false, hY true]
  rw [neg_div] at hCross
  linarith only [hE₁, hE₂, hCross, hBudget]

open private nuclearFragmentConfiguration_relabel relabelFragmentShape_translate
  from Isomerization.TwoClusterNeutralBoundary in
set_option maxHeartbeats 7000000 in
/-- A nonneutral minimizing allocation yields strict-sublevel convergence
to the original labelled two-cluster boundary configuration. -/
theorem twoClusterBoundary_mem_strictClosure_of_ionic_allocation
    {m : Molecule} {i : Fin m.nuclei} (x : NuclearCompactification m i)
    (Q : ∀ b, Configuration (nuclearFragment m (nuclearClusterLabel x) b))
    (hQ : ∀ b j,
      x.val (nuclearFragmentEmbedding m (nuclearClusterLabel x) b j, b.out) = ↑((Q b).val j))
    (ξ : Bool ≃ NuclearClusterIndex x) (q : ElectronAllocation Bool m.electrons)
    (e : Spatial) (he : ‖e‖ = 1) :
    let ν := ξ.symm ∘ nuclearClusterLabel x
    let Z := relabelFragmentShape m (nuclearClusterLabel x) ξ Q
    (∑ b, fragmentGroundEnergy (nuclearFragment m ν b) (Z b) (q.val b)) =
        fragmentThreshold (nuclearFragment m ν) Z m.electrons →
    q.val false ≠ (nuclearFragment m ν false).electrons →
    x ∈ closure (nuclearEmbedding '' {Y : AnchoredConfiguration m i |
      groundEnergy m Y.val < fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons}) := by
  intro ν Z hMin hIonic
  have hOcc := q.property
  rw [Fintype.sum_bool] at hOcc
  let S : Finset (Fin m.electrons) := Finset.univ.map (Fin.castLEEmb (show q.val false ≤ m.electrons by omega))
  have hS₁ : S.card = q.val false := by simp [S]
  have hS₂ : m.electrons - S.card = q.val true := by omega
  let q₁ : ℝ := ((nuclearFragment m ν false).electrons : ℝ) - q.val false
  let q₂ : ℝ := ((nuclearFragment m ν true).electrons : ℝ) - q.val true
  have hNonzero : q₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hIonic.symm)
  have hCharge := sum_nuclearFragment_electrons m ν
  rw [Fintype.sum_bool] at hCharge
  have hOcc' : (q.val false : ℝ) + q.val true = m.electrons := by
    exact_mod_cast (show q.val false + q.val true = m.electrons by omega)
  have hCharge' : ((nuclearFragment m ν false).electrons : ℝ) + (nuclearFragment m ν true).electrons =
      m.electrons := by
    exact_mod_cast (show (nuclearFragment m ν false).electrons + (nuclearFragment m ν true).electrons =
      m.electrons by omega)
  have hOpposite : q₂ = -q₁ := by dsimp only [q₁, q₂]; linarith only [hOcc', hCharge']
  have hAttract : q₁ * q₂ < 0 := by
    rw [hOpposite, mul_neg, ← pow_two]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hNonzero)
  have hAttractive : (((nuclearFragment m ν false).electrons : ℝ) - S.card) *
      (((nuclearFragment m ν true).electrons : ℝ) - (m.electrons - S.card : ℕ)) < 0 := by
    rwa [hS₂, hS₁]
  have hTotal : m.electrons ≤ ∑ b, (nuclearFragment m ν b).electrons :=
    (sum_nuclearFragment_electrons m ν).ge
  have hBind₁ : FragmentBindingCondition (nuclearFragment m ν false) (Z false) S.card := by
    rw [hS₁]
    exact fragmentGroundEnergy_occupied_binding_of_optimalAllocation (nuclearFragment m ν) Z hTotal q hMin false
  have hBind₂ : FragmentBindingCondition (nuclearFragment m ν true) (Z true) (m.electrons - S.card) := by
    rw [hS₂]
    exact fragmentGroundEnergy_occupied_binding_of_optimalAllocation (nuclearFragment m ν) Z hTotal q hMin true
  obtain ⟨L, hBind⟩ := exists_fragmentGroundEnergy_lt_ionicFragmentSum_on_separated_layouts
    m ν Z S hAttractive hBind₁ hBind₂
  have hThreshold : fragmentGroundEnergy (nuclearFragment m ν false) (Z false) S.card +
      fragmentGroundEnergy (nuclearFragment m ν true) (Z true) (m.electrons - S.card) =
      fragmentThreshold (nuclearFragment m (nuclearClusterLabel x)) Q m.electrons := by
    rw [hS₂, hS₁]
    calc
      _ = ∑ b : Bool, fragmentGroundEnergy (nuclearFragment m ν b) (Z b) (q.val b) := by
        simp only [Fintype.sum_bool, add_comm]
      _ = fragmentThreshold (nuclearFragment m ν) Z m.electrons := hMin
      _ = _ := fragmentThreshold_relabel m (nuclearClusterLabel x) ξ Q m.electrons
  apply twoClusterBoundary_mem_strictClosure_of_rayBinding x Q hQ (ξ false) (ξ true)
    (fun h => Bool.false_ne_true (ξ.injective h)) (fun k => by
      obtain ⟨a, rfl⟩ := ξ.surjective k
      cases a <;> simp) e he (max L 1)
  intro Y c r hr hSep hShape
  have hrpos : 0 < r := zero_lt_one.trans_le ((le_max_right L 1).trans hr)
  have hY (b : Bool) : nuclearFragmentConfiguration m Y ν b =
      translate (nuclearFragment m ν b) (c (ξ b)) (Z b) := by
    calc
      _ = relabelFragmentShape m (nuclearClusterLabel x) ξ (nuclearFragmentConfiguration m Y (nuclearClusterLabel x)) b :=
        nuclearFragmentConfiguration_relabel m Y (nuclearClusterLabel x) ξ b
      _ = relabelFragmentShape m (nuclearClusterLabel x) ξ
          (fun a => translate (nuclearFragment m (nuclearClusterLabel x) a) (c a) (Q a)) b :=
        congrArg (fun W => relabelFragmentShape m (nuclearClusterLabel x) ξ W b) (funext hShape)
      _ = _ := relabelFragmentShape_translate m (nuclearClusterLabel x) ξ Q c b
  rw [← fragmentGroundEnergy_neutral, ← hThreshold]
  exact hBind Y (c ∘ ξ) r ((le_max_left L 1).trans hr)
    (by simp only [Function.comp_apply, hSep, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hrpos]) hY

end Isomerization
