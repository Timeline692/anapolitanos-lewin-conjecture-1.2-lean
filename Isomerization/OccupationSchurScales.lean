import Isomerization.OccupationGroundEnergyShift
import Isomerization.OccupationDipoleSchurBridge

open scoped InnerProductSpace

noncomputable section
namespace Isomerization

/-- A single choice of scales gives a physical gap between the assignment
cells and lets the cutoff radius follow the cluster separation. -/
theorem clusterAssignment_tenth_geometry (c : Bool → Spatial) (e : Spatial) {r : ℝ}
    (hr : 0 < r) (he : ‖e‖ = 1) (hsep : c true - c false = r • e) :
    0 < r / 10 ∧ 0 < r / 2 ∧
    (Pairwise fun a b => 2 * (r / 10) + r / 2 ≤ dist (c a) (c b)) ∧
    (Pairwise fun a b => 4 * (r / 10) ≤ dist (c a) (c b)) ∧
    (4 / 5 : ℝ) * r ≤ 8 * (r / 10) := by
  have htf : dist (c true) (c false) = r := by
    rw [dist_eq_norm, hsep, norm_smul, Real.norm_eq_abs, abs_of_pos hr, he, mul_one]
  have hsep' : Pairwise fun a b => r ≤ dist (c a) (c b) := by
    intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · rw [dist_comm, htf]
    · rw [htf]
    · exact (hab rfl).elim
  refine ⟨by positivity, by positivity, ?_, ?_, by ring_nf; rfl⟩
  · intro a b hab
    exact (show 2 * (r / 10) + r / 2 ≤ r by linarith only [hr]).trans (hsep' hab)
  · intro a b hab
    exact (show 4 * (r / 10) ≤ r by linarith only [hr]).trans (hsep' hab)

/-- At the actual occupation threshold, the cross term plus the energy
shift is small on the same large-distance scale used in the Schur bound. -/
theorem clusterPerturbation_trueEnergy_tenth_le
    {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {r : ℝ} (hr : 0 < r) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * (r / 10) + r / 2 ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * (r / 10) ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 10)
    (u₀ : sobolevGraphClosure n)
    (hu₀ : u₀ ∈ closedDirichletFormDomain (clusterOccupationSector (r / 10) c q))
    (hm₀ : closedMass u₀ = 1) {A g : ℝ} (hA : 0 ≤ A) (hg : 0 < g)
    (hTrial : (occupationDecoupledAtEnergyPair m Y ν (by positivity : 0 < r / 2) c q hsep hY
      (clusterOccupationThreshold m Y ν q) u₀ u₀).re ≤ A / r) :
    let I := 2 * ((n : ℝ) + (m.electrons : ℝ)) ^ 2 + A
    let shift := closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c q) -
      clusterOccupationThreshold m Y ν q
    let δ := clusterCrossNormBound m n (r / 2) + |shift|
    0 ≤ δ ∧ δ ≤ I * r⁻¹ ∧ (2 * I / g ≤ r → δ ≤ g / 2) := by
  let K := ((n : ℝ) + (m.electrons : ℝ)) ^ 2
  let I := 2 * K + A
  let shift := closedDirichletGroundEnergy m Y (clusterOccupationSector (r / 10) c q) -
    clusterOccupationThreshold m Y ν q
  let δ := clusterCrossNormBound m n (r / 2) + |shift|
  have hShift : |shift| ≤ (K + A) / r :=
    abs_closedDirichletGroundEnergy_sub_clusterOccupationThreshold_le_inv_distance
      m Y ν (by positivity) (by positivity) hr (by ring_nf; rfl) c q hsep hFour hY u₀ hu₀ hm₀ hA hTrial
  have hCross : clusterCrossNormBound m n (r / 2) = K / r := by
    unfold clusterCrossNormBound
    have h : 2 * (r / 2) = r := by ring
    exact congrArg (fun d : ℝ => K / d) h
  have hNonneg : 0 ≤ δ := add_nonneg (hCross.symm ▸ div_nonneg (sq_nonneg _) hr.le) (abs_nonneg _)
  have hRate : δ ≤ I * r⁻¹ := calc
    δ ≤ K / r + (K + A) / r := add_le_add hCross.le hShift
    _ = I * r⁻¹ := by rw [← add_div, div_eq_mul_inv]; ring
  refine ⟨hNonneg, hRate, ?_⟩
  intro hlarge
  apply hRate.trans
  change I / r ≤ g / 2
  apply (div_le_iff₀ hr).2
  have h := (div_le_iff₀ hg).mp hlarge
  linarith only [h]

/-- The exponential kinetic cutoff residual is fourth order in the
physical distance once the cutoff radius grows at least proportionally. -/
theorem scaledCutoff_kineticResidual_le_inv_fourth
    {a M r R τ : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hr : 0 < r)
    (hτ : 0 < τ) (hscale : τ * r ≤ R) :
    M / R * Real.exp (-a * R) ≤ (6 * M / (a ^ 3 * τ ^ 4)) * r⁻¹ ^ 4 := by
  have hR : 0 < R := (mul_pos hτ hr).trans_le hscale
  have haR : 0 < a * R := mul_pos ha hR
  have hPow : (a * R) ^ 3 ≤ 6 * Real.exp (a * R) := by
    have h := Real.pow_div_factorial_le_exp (a * R) haR.le 3
    have h' : (a * R) ^ 3 / 6 ≤ Real.exp (a * R) := by
      simpa only [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] using h
    exact mul_comm (Real.exp (a * R)) 6 ▸ (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mp h'
  have hExp : Real.exp (-a * R) ≤ 6 / ((a * R) ^ 3) := by
    rw [neg_mul, Real.exp_neg]
    apply (le_div_iff₀ (pow_pos haR 3)).2
    have h := mul_le_mul_of_nonneg_left hPow (inv_nonneg.mpr (Real.exp_pos (a * R)).le)
    calc
      _ ≤ (Real.exp (a * R))⁻¹ * (6 * Real.exp (a * R)) := h
      _ = 6 := by field_simp [(Real.exp_pos (a * R)).ne']
  have hPowR := pow_le_pow_left₀ (mul_nonneg hτ.le hr.le) hscale 4
  calc
    _ ≤ M / R * (6 / ((a * R) ^ 3)) := mul_le_mul_of_nonneg_left hExp (div_nonneg hM hR.le)
    _ = (6 * M / a ^ 3) / R ^ 4 := by field_simp [ha.ne', hR.ne']
    _ ≤ (6 * M / a ^ 3) / (τ * r) ^ 4 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos hτ hr) _) hPowR
    _ = _ := by field_simp [ha.ne', hτ.ne', hr.ne']

end Isomerization
