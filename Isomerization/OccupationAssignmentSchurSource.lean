import Isomerization.OccupationAssignmentCrossDifference

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

private theorem inner_shift_sub_eq_of_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : H →L[ℂ] H) (shift : ℝ) (x y : H) (hxy : inner ℂ x y = 0) :
    inner ℂ x (V y - (shift : ℂ) • y) = inner ℂ x (V y) := by
  simp only [inner_sub_right, inner_smul_right, hxy, mul_zero, sub_zero]

variable {n : ℕ}

set_option maxHeartbeats 2700000 in
/-- In the actual assignment Schur coupling, the energy shift drops out by
physical orthogonality. The source is the sum of the kinetic cutoff residual
and the physical cross potential applied to the cutoff low state. -/
theorem occupationAssignmentInteracting_high_low_eq_physicalSource
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hFour : Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    (S : Finset (Fin n)) (hS : S = electronicRegionIndices (some ∘ σ) false)
    (E shift : ℝ) (w v : fullProductDirichletFormDomain S (clusterAssignmentCell R c σ))
    (K : Submodule ℂ (FermionAmbientL2 n)) (b : FermionAmbientL2 n) :
    let Ω := clusterAssignmentCell R c σ
    let JD := fullProductDirichletEmbedding S Ω
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
    let B₀ := fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
      (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
      (nuclearFragmentConfiguration m Y ν true) S Ω E
    JD v ∈ K → JD w ∈ Kᗮ → B₀ w v = inner ℂ (JD w) b →
      occupationAssignmentInteractingAtEnergyPair m Y hR c q hFour σ hσ S hS (E + shift) w v =
        inner ℂ (JD w) (b + V (JD v)) := by
  let Ω := clusterAssignmentCell R c σ
  let JD := fullProductDirichletEmbedding S Ω
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  let B₀ := fullDecoupledDirichletAtEnergyPair (nuclearFragment m ν false)
    (nuclearFragmentConfiguration m Y ν false) (nuclearFragment m ν true)
    (nuclearFragmentConfiguration m Y ν true) S Ω E
  let B := occupationAssignmentInteractingAtEnergyPair m Y hR c q hFour σ hσ S hS (E + shift)
  dsimp only
  intro hv hw hWeak
  have hOrth : inner ℂ (JD v) (JD w) = 0 := (Submodule.mem_orthogonal _ _).mp hw _ hv
  have hOrth' : inner ℂ (JD w) (JD v) = 0 := inner_eq_zero_symm.mp hOrth
  have hDiff := occupationAssignmentInteracting_sub_decoupled_apply m Y ν hR hd c q hsep hFour hY
    σ hσ S hS E shift w v
  change B w v - B₀ w v = inner ℂ (JD w) (V (JD v) - (shift : ℂ) • JD v) at hDiff
  have hDiff' := hDiff.trans (inner_shift_sub_eq_of_orthogonal V shift (JD w) (JD v) hOrth')
  change B w v = inner ℂ (JD w) (b + V (JD v))
  rw [inner_add_right, ← hWeak, ← hDiff']
  abel

/-- A small kinetic cutoff residual and the cross-interaction dipole error
give both source bounds needed for the neutral Schur correction. -/
theorem norm_schurSource_add_residual_dipole_bounds
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (b x s : H) {r A B M : ℝ} (hr : 1 ≤ r)
    (hb : ‖b‖ ≤ A * r⁻¹ ^ 4) (hM : ‖s‖ ≤ M)
    (hx : ‖x - ((r⁻¹ ^ 3 : ℝ) : ℂ) • s‖ ≤ B * r⁻¹ ^ 4) :
    ‖b + x - ((r⁻¹ ^ 3 : ℝ) : ℂ) • s‖ ≤ (A + B) * r⁻¹ ^ 4 ∧
    ‖b + x‖ ≤ (A + B + M) * r⁻¹ ^ 3 := by
  let q := r⁻¹
  let k : ℂ := ↑(q ^ 3)
  have hq : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hq₁ : q ≤ 1 := inv_le_one_of_one_le₀ hr
  have hdiff : ‖b + x - k • s‖ ≤ (A + B) * q ^ 4 := by
    rw [add_sub_assoc, add_mul]
    exact (norm_add_le _ _).trans (add_le_add hb hx)
  refine ⟨hdiff, ?_⟩
  have hC : 0 ≤ A + B := by
    have hpos : 0 < q ^ 4 := pow_pos (inv_pos.mpr (by linarith)) 4
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hdiff) hpos
  have hk : ‖k‖ = q ^ 3 := by
    simp only [k, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq 3)]
  have hPow : q ^ 4 ≤ q ^ 3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hq 3) hq₁
  calc
    ‖b + x‖ = ‖(b + x - k • s) + k • s‖ := by rw [sub_add_cancel]
    _ ≤ ‖b + x - k • s‖ + ‖k • s‖ := norm_add_le _ _
    _ ≤ (A + B) * q ^ 4 + q ^ 3 * M := by
      rw [norm_smul, hk]
      exact add_le_add hdiff (mul_le_mul_of_nonneg_left hM (pow_nonneg hq 3))
    _ ≤ (A + B) * q ^ 3 + q ^ 3 * M :=
      add_le_add_right (mul_le_mul_of_nonneg_left hPow hC) _
    _ = (A + B + M) * q ^ 3 := by ring

end Isomerization
