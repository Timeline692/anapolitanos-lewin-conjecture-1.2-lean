import Isomerization.AssignmentGroundTaylorMoment
import Isomerization.OccupationScaledCutoff

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

variable {n : ℕ}

/-- The bounded physical cross operator on a clipped assignment product is
the spin sum of the exact unprojected Coulomb integrals in split coordinates. -/
theorem ambientAssignmentCrossOperator_scaledCutoff_inner_eq
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (c : Bool → Spatial)
    (q : ElectronAllocation Bool n) (σ : Fin n → Bool) (hσ : clusterAssignmentAllocation σ = q)
    {ρ d R : ℝ} (hd : 0 < d) (hR : 0 < R) (hRρ : R / 8 ≤ ρ)
    (hsep : Pairwise fun a b => 2 * ρ + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ ρ) (u v : FermionAmbientL2 n) :
    let S := electronicRegionIndices (some ∘ σ) false
    let E := electronicClusterFinSplit S
    let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) R
    let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
    let F (p : Positions S.card × Positions (n - S.card)) :=
      scaledProductBallCutoff (fun _ => c false) R p.1 * scaledProductBallCutoff (fun _ => c true) R p.2
    inner ℂ (T u) (V (T v)) = ∑ s : Spins n, ∫ p,
      (clusterCrossCoulomb m Y ν p.1 p.2 : ℂ) *
        conj (F p • u s (E.symm p)) * (F p • v s (E.symm p)) := by
  dsimp only
  let S := electronicRegionIndices (some ∘ σ) false
  let E := electronicClusterFinSplit S
  let c' (i : Fin n) := if i ∈ S then c false else c true
  let χ := scaledProductBallCutoff c' R
  let T := ambientScaledProductBallCutoff c' R
  let V := ambientAssignmentCrossOperator m Y ν hd c q hsep hY
  let g (s : Spins n) (x : Positions n) := (clusterCrossCoulomb m Y ν (E x).1 (E x).2 : ℂ) *
    conj (χ x • u s x) * (χ x • v s x)
  have hdis := pairwise_disjoint_clusterClosedBalls ρ c fun i j hij => by linarith only [hsep hij, hd]
  change inner ℂ (T u) (V (T v)) = _
  simp only [PiLp.inner_apply, MeasureTheory.L2.inner_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  calc
    _ = ∫ x, g s x := by
      refine integral_congr_ae ?_
      filter_upwards [ambientScaledProductBallCutoff_ae c' R u s, ambientScaledProductBallCutoff_ae c' R v s,
        ambientAssignmentCrossOperator_ae m Y ν hd c q hsep hY (T v) s] with x hu hv hV
      rw [RCLike.inner_apply', hV, hu, hv]
      change conj (χ x • u s x) * (clusterSectorCrossPotential m Y ν ρ c q x • (χ x • v s x)) = g s x
      by_cases hχ : χ x = 0
      · simp [g, hχ]
      have hx := scaledProductBallCutoff_nonzero_mem_assignment c σ S rfl hR hRρ x hχ
      have hx' := clusterSectorCrossPotential_bool_eq_clusterCrossCoulomb m Y ν ρ c q hdis σ hσ hx
      change clusterSectorCrossPotential m Y ν ρ c q x = clusterCrossCoulomb m Y ν (E x).1 (E x).2 at hx'
      rw [hx']
      simp only [Complex.real_smul, g]
      ring
    _ = ∫ p, g s (E.symm p) :=
      ((measurePreserving_electronicClusterFinSplit S).symm.integral_comp E.symm.measurableEmbedding (g s)).symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        simp only [g, χ, c', E, scaledProductBallCutoff_split S (c false) (c true) R,
          MeasurableEquiv.apply_symm_apply]
        all_goals rfl

private theorem scaledCutoff_fragmentChargeSupport (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c : Bool → Spatial) {B R r : ℝ}
    (hR : 0 < R) (hRr : R / 8 ≤ r / 10) (hBr : B ≤ r / 10)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B)
    (side : Bool) {a : ℕ} (p : Positions a)
    (hp : scaledProductBallCutoff (fun _ => c side) R p ≠ 0) :
    ∀ i, ‖fragmentChargePosition m Y ν side p i - c side‖ ≤ r / 10 := by
  intro i
  rw [← dist_eq_norm]
  cases i with
  | inl j =>
    change dist ((nuclearFragmentConfiguration m Y ν side).val j) (c side) ≤ r / 10
    simpa only [nuclearFragmentConfiguration_apply, nuclearFragmentEmbedding_label] using
      (hY (nuclearFragmentEmbedding m ν side j)).trans hBr
  | inr i => exact ((scaledProductBallCutoff_nonzero _ p hR hp i).le).trans hRr

private theorem exp_neg_sep_le_inv_seventh {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Real.exp (-(t * r)) ≤ ((Nat.factorial 7 : ℝ) / t ^ 7) / r ^ 7 := by
  rw [Real.exp_neg]
  have h := Real.pow_div_factorial_le_exp (t * r) (mul_nonneg ht.le hr.le) 7
  calc
    _ ≤ ((t * r) ^ 7 / (Nat.factorial 7 : ℝ))⁻¹ := inv_anti₀ (by positivity) h
    _ = _ := by rw [mul_pow]; field_simp

def assignmentCrossTaylorErrorConst (m : Molecule) (ν : Fin m.nuclei → Bool)
    (a b : ℕ) (B N τ H : ℝ) : ℝ :=
  let A := clusterCrossSixthMomentFactor m ν a b
  let D := 60 * A * ((Nat.factorial 5 : ℝ) / (τ / 2) ^ 5) * Real.exp ((τ / 2) * (1 + 2 * B))
  let E₀ := (Nat.factorial 7 : ℝ) / ((τ / 2) / 10) ^ 7
  64 * 1522 * (A * N ^ 2) + E₀ * (D * H)

theorem assignmentCrossTaylorErrorConst_nonneg (m : Molecule) (ν : Fin m.nuclei → Bool)
    (a b : ℕ) (B N τ H : ℝ) (hτ : 0 < τ) (hH : 0 ≤ H) :
    0 ≤ assignmentCrossTaylorErrorConst m ν a b B N τ H := by
  have h := clusterCrossSixthMomentFactor_nonneg m ν a b
  unfold assignmentCrossTaylorErrorConst
  positivity

/-- The split exponential moment of a spinor around the two assigned centres. -/
def AssignmentSplitExponentialMomentLE (S : Finset (Fin n)) (c : Bool → Spatial)
    (τ H : ℝ) (z : FermionAmbientL2 n) : Prop :=
  let E := electronicClusterFinSplit S
  let w (p : Positions S.card × Positions (n - S.card)) :=
    Real.exp (2 * τ * max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖)
  (∀ s : Spins n, Integrable (fun p => w p * ‖z s (E.symm p)‖ ^ 2)) ∧
    (∑ s : Spins n, ∫ p, w p * ‖z s (E.symm p)‖ ^ 2) ≤ H

set_option maxHeartbeats 1900000 in
/-- Only the two common moment bounds and the common nuclear radius enter the
cutoff Coulomb approximation constant. -/
theorem assignment_cutoff_cross_sub_uncutTaylor_le_of_moments
    (m : Molecule) (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (hn : 0 < n)
    (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) {B N τ H r : ℝ}
    (hB : 0 ≤ B) (hτ : 0 < τ) (hH : 0 ≤ H) (hr : 1 ≤ r) (hBr : 10 * B ≤ r)
    (he : ‖e‖ = 1) (hc : c true - c false = r • e)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (z z' : FermionAmbientL2 n)
    (hz₆ : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖z s x‖ ^ 2))
    (hz'₆ : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖z' s x‖ ^ 2))
    (hz : Real.sqrt (assignmentPhysicalSixthMoment hn c B z) ≤ N)
    (hz' : Real.sqrt (assignmentPhysicalSixthMoment hn c B z') ≤ N)
    (hzExp : AssignmentSplitExponentialMomentLE S c τ H z)
    (hz'Exp : AssignmentSplitExponentialMomentLE S c τ H z') :
    let E := electronicClusterFinSplit S
    let X := Positions S.card × Positions (n - S.card)
    let R := 4 * r / 5
    let F (p : X) := scaledProductBallCutoff (fun _ => c false) R p.1 *
      scaledProductBallCutoff (fun _ => c true) R p.2
    let V (p : X) := clusterCrossCoulomb m Y ν p.1 p.2
    let P (p : X) := clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2
    let K (s : Spins n) (p : X) := (V p : ℂ) * conj (F p • z s (E.symm p)) * (F p • z' s (E.symm p))
    let L (s : Spins n) (p : X) := (P p : ℂ) * conj (z s (E.symm p)) * z' s (E.symm p)
    (∀ s, Integrable (K s)) ∧ (∀ s, Integrable (L s)) ∧
      ‖(∑ s, ∫ p, K s p) - ∑ s, ∫ p, L s p‖ ≤ assignmentCrossTaylorErrorConst m ν S.card (n - S.card) B N τ H / r ^ 7 := by
  let expMoment := AssignmentSplitExponentialMomentLE S c τ H
  let A := clusterCrossSixthMomentFactor m ν S.card (n - S.card)
  let D := 60 * A * ((Nat.factorial 5 : ℝ) / (τ / 2) ^ 5) * Real.exp ((τ / 2) * (1 + 2 * B))
  let E₀ := (Nat.factorial 7 : ℝ) / ((τ / 2) / 10) ^ 7
  have hA : 0 ≤ A := clusterCrossSixthMomentFactor_nonneg _ _ _ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  dsimp only
  let R := 4 * r / 5
  let X := Positions S.card × Positions (n - S.card)
  let E := electronicClusterFinSplit S
  let F (p : X) := scaledProductBallCutoff (fun _ => c false) R p.1 *
    scaledProductBallCutoff (fun _ => c true) R p.2
  let V (p : X) := clusterCrossCoulomb m Y ν p.1 p.2
  let P (p : X) := clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2
  let G (p : X) := clusterCrossMomentEnvelope6 m Y ν (c false) (c true) p
  let W (p : X) := Real.exp (2 * (τ / 2) * max ‖p.1 - fun _ => c false‖ ‖p.2 - fun _ => c true‖) * |P p|
  let f (U : FermionAmbientL2 n) (s : Spins n) (p : X) := U s (E.symm p)
  let K (s : Spins n) (p : X) := (V p : ℂ) * conj (F p • f z s p) * (F p • f z' s p)
  let L (s : Spins n) (p : X) := (P p : ℂ) * conj (f z s p) * f z' s p
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hR : 0 < R := by dsimp [R]; positivity
  have hRr : R / 8 ≤ r / 10 := by dsimp [R]; linarith
  have hsep : r ≤ dist (c false) (c true) := by
    rw [dist_comm, dist_eq_norm, hc, norm_smul, he, Real.norm_of_nonneg hr₀.le, mul_one]
  have hSupport (p : X) (hp : F p ≠ 0) :
      (∀ i, ‖fragmentChargePosition m Y ν false p.1 i - c false‖ ≤ r / 10) ∧
      (∀ j, ‖fragmentChargePosition m Y ν true p.2 j - c true‖ ≤ r / 10) := by
    have hBr' : B ≤ r / 10 := by linarith only [hBr]
    exact ⟨scaledCutoff_fragmentChargeSupport m Y ν c hR hRr hBr' hY false p.1
      (left_ne_zero_of_mul hp), scaledCutoff_fragmentChargeSupport m Y ν c hR hRr hBr' hY true p.2
      (right_ne_zero_of_mul hp)⟩
  have hM (q : FermionAmbientL2 n)
      (hi : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖q s x‖ ^ 2))
      (hq : Real.sqrt (assignmentPhysicalSixthMoment hn c B q) ≤ N) :
      (∀ s : Spins n, Integrable (fun p => G p * ‖F p • f q s p‖ ^ 2)) ∧
      (∑ s : Spins n, ∫ p, G p * ‖F p • f q s p‖ ^ 2) ≤ A * N ^ 2 := by
    obtain ⟨hi', hbound⟩ := clusterCrossMomentEnvelope6_scaledCutoff_le_assignmentPhysicalSixthMoment
      m Y ν S hn c hY hR hRr hsep q hi
    have hnonneg : 0 ≤ assignmentPhysicalSixthMoment hn c B q :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun x =>
        mul_nonneg (pow_nonneg (farthestClusterDistance_nonneg c x hn) _) (sq_nonneg _))
    have hq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq 2
    rw [Real.sq_sqrt hnonneg] at hq'
    exact ⟨hi', hbound.trans (mul_le_mul_of_nonneg_left hq' hA)⟩
  have hT (q : FermionAmbientL2 n) (hq : expMoment q) :
      (∀ s : Spins n, Integrable (fun p => W p * ‖f q s p‖ ^ 2)) ∧
      (∑ s : Spins n, ∫ p, W p * ‖f q s p‖ ^ 2) ≤ D * H := by
    obtain ⟨hi, hbound⟩ := hq
    obtain ⟨hi', hbound'⟩ := clusterCrossTaylor_splitMoment_of_exponentialMoment m Y ν S c hB hτ hr
      hY e he.le q hi
    exact ⟨hi', hbound'.trans (mul_le_mul_of_nonneg_left hbound hD)⟩
  have hf (q : FermionAmbientL2 n) (s : Spins n) : AEStronglyMeasurable (f q s) :=
    (Lp.aestronglyMeasurable (q s)).comp_quasiMeasurePreserving
      (measurePreserving_electronicClusterFinSplit S).symm.quasiMeasurePreserving
  have hMz := hM z hz₆ hz
  have hMz' := hM z' hz'₆ hz'
  have hTz := hT z hzExp
  have hTz' := hT z' hz'Exp
  have hmatrix (s : Spins n) := clusterCrossCoulomb_scaledCutoff_sub_uncutTaylor_matrix_le
    m Y ν (c false) (c true) e hr₀ hR (by positivity : 0 ≤ τ / 2) he hc (f z s) (f z' s)
    (hf z s) (hf z' s) hSupport (hMz.1 s) (hMz'.1 s) (hTz.1 s) (hTz'.1 s)
  refine ⟨fun s => (hmatrix s).1, fun s => (hmatrix s).2.1, ?_⟩
  change ‖(∑ s, ∫ p, K s p) - ∑ s, ∫ p, L s p‖ ≤ _
  unfold assignmentCrossTaylorErrorConst
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ (Finset.univ : Finset (Spins n))) => (hmatrix s).2.2)
  refine hsum.trans ?_
  let M₆ (q : FermionAmbientL2 n) := ∑ s : Spins n, ∫ p, G p * ‖F p • f q s p‖ ^ 2
  let MExp (q : FermionAmbientL2 n) := ∑ s : Spins n, ∫ p, W p * ‖f q s p‖ ^ 2
  have hM₆ : (M₆ z + M₆ z') / 2 ≤ A * N ^ 2 := by
    have h := hMz.2
    have h' := hMz'.2
    change M₆ z ≤ _ at h
    change M₆ z' ≤ _ at h'
    linarith only [h, h']
  have hMExp : (MExp z + MExp z') / 2 ≤ D * H := by
    have h := hTz.2
    have h' := hTz'.2
    change MExp z ≤ _ at h
    change MExp z' ≤ _ at h'
    linarith only [h, h']
  have hRate : Real.exp (-(τ / 2) * R / 8) ≤ E₀ / r ^ 7 := by
    rw [show -(τ / 2) * R / 8 = -(((τ / 2) / 10) * r) by dsimp [R]; ring]
    exact exp_neg_sep_le_inv_seventh hr₀ (by positivity)
  calc
    _ = (64 * 1522 / r ^ 7) * ((M₆ z + M₆ z') / 2) +
        Real.exp (-(τ / 2) * R / 8) * ((MExp z + MExp z') / 2) := by
      simp only [M₆, MExp, G, F, W, P, div_eq_mul_inv, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      all_goals rfl
    _ ≤ (64 * 1522 / r ^ 7) * (A * N ^ 2) + (E₀ / r ^ 7) * (D * H) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hM₆ (by positivity))
        ((mul_le_mul_of_nonneg_left hMExp (Real.exp_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hRate (by positivity)))
    _ = _ := by change _ = (64 * 1522 * (A * N ^ 2) + E₀ * (D * H)) / r ^ 7; ring

set_option maxHeartbeats 3500000 in
/-- The exact spin-summed cutoff Coulomb matrix differs from the uncut
sixth-order multipole matrix by a uniform inverse-seventh-order error on
the whole product ground space. The fragments are exact translates of
fixed reference shapes. -/
theorem exists_assignmentGroundProductSum_cutoff_cross_sub_uncutTaylor_le
    {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) (hn : 0 < n) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card →
      S.card ≤ (nuclearFragment m ν false).electrons →
      n - S.card ≤ (nuclearFragment m ν true).electrons →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i)) →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) →
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) {r : ℝ},
          1 ≤ r → 10 * sourceScale m ν Z₁ Z₂ ≤ r → ‖e‖ = 1 → c true - c false = r • e →
          nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁ →
          nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂ →
          ∀ (z z' : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
          let E := electronicClusterFinSplit S
          let X := Positions S.card × Positions (n - S.card)
          let R := 4 * r / 5
          let F (p : X) := scaledProductBallCutoff (fun _ => c false) R p.1 *
            scaledProductBallCutoff (fun _ => c true) R p.2
          let V (p : X) := clusterCrossCoulomb m Y ν p.1 p.2
          let P (p : X) := clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2
          let U (s : Spins n) (p : X) := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v s
            (E.symm p)
          let U' (s : Spins n) (p : X) := assignmentGroundProductSum σ c Finset.univ (fun i => z' i) u v s
            (E.symm p)
          let K (s : Spins n) (p : X) := (V p : ℂ) * conj (F p • U s p) * (F p • U' s p)
          let L (s : Spins n) (p : X) := (P p : ℂ) * conj (U s p) * U' s p
          (∀ s, Integrable (K s)) ∧ (∀ s, Integrable (L s)) ∧
          ‖(∑ s, ∫ p, K s p) - ∑ s, ∫ p, L s p‖ ≤ M / r ^ 7 := by
  dsimp only
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let S := electronicRegionIndices (some ∘ σ) false
  let B := sourceScale m ν Z₁ Z₂
  intro u v h₁ h₂ hZ₁ hZ₂ hu hv
  obtain ⟨N, hN, hSixth⟩ :=
    exists_assignmentPhysicalSixthMoment_productSum_uniform m₁ Z₁ m₂ Z₂ σ B u v hn h₁ h₂ hZ₁ hZ₂ hu hv
  obtain ⟨τ, H, hτ, hH, hExp⟩ :=
    exists_assignmentGroundProductSum_splitExponentialMoment m₁ Z₁ m₂ Z₂ σ S rfl u v h₁ h₂ hZ₁ hZ₂ hu hv
  refine ⟨assignmentCrossTaylorErrorConst m ν S.card (n - S.card) B N τ H,
    assignmentCrossTaylorErrorConst_nonneg _ _ _ _ _ _ _ _ hτ hH, ?_⟩
  intro Y c e r hr hBr he hc hY₁ hY₂ z z' hz hz'
  have hi (w : PiLp 2 (fun _ : ι => ℂ)) :=
    integrable_assignmentGroundProductSum_sixthMoment m₁ Z₁ m₂ Z₂ σ c Finset.univ
      (fun i => w i) u v hn h₁ h₂ hZ₁ hZ₂ (fun i _ => hu i) (fun i _ => hv i)
  exact assignment_cutoff_cross_sub_uncutTaylor_le_of_moments m ν S hn Y c e
    (sourceScale_pos m ν Z₁ Z₂).le hτ hH hr hBr he hc
    (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂) _ _ (hi z) (hi z')
    (hSixth c z hz) (hSixth c z' hz') (hExp c z hz) (hExp c z' hz')

set_option maxHeartbeats 1800000 in
/-- The low-block comparison in the geometric scales of the occupation
decomposition, expressed with its physical cross operator. -/
theorem exists_assignmentGroundProductSum_physical_cross_sub_uncutTaylor_le
    {ι : Type*} [Fintype ι] (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false))
    (Z₂ : Configuration (nuclearFragment m ν true))
    (σ : Fin n → Bool) (hn : 0 < n) :
    let S := electronicRegionIndices (some ∘ σ) false
    ∀ (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card)),
      0 < S.card → 0 < n - S.card →
      S.card ≤ (nuclearFragment m ν false).electrons →
      n - S.card ≤ (nuclearFragment m ν true).electrons →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i)) →
      (∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) →
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ (Y : Configuration m) (c : Bool → Spatial) (e : Spatial) {r : ℝ}
          (hr : 10 * sourceScale m ν Z₁ Z₂ ≤ r) (he : ‖e‖ = 1) (hc : c true - c false = r • e)
          (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
          (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
          (z z' : PiLp 2 (fun _ : ι => ℂ)), ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 →
          let E := electronicClusterFinSplit S
          let X := Positions S.card × Positions (n - S.card)
          let T := ambientScaledProductBallCutoff (fun i => if i ∈ S then c false else c true) (4 * r / 5)
          let V := ambientAssignmentCrossOperator m Y ν (half_pos_of_sourceScale_le m ν Z₁ Z₂ hr) c
            (clusterAssignmentAllocation σ) (pairwise_separation_of_sourceScale_le m ν Z₁ Z₂ c e hr he hc)
            (fun j => (dist_le_sourceScale m Y ν Z₁ Z₂ c hY₁ hY₂ j).trans (sourceScale_le_tenth m ν Z₁ Z₂ hr))
          let P (p : X) := clusterCrossKernelSum m Y ν (c false) (c true) (coulombFarFieldTaylor r e) p.1 p.2
          let U := assignmentGroundProductSum σ c Finset.univ (fun i => z i) u v
          let U' := assignmentGroundProductSum σ c Finset.univ (fun i => z' i) u v
          ‖inner ℂ (T U) (V (T U')) -
            ∑ s : Spins n, ∫ p, (P p : ℂ) * conj (U s (E.symm p)) * U' s (E.symm p)‖ ≤ M / r ^ 7 := by
  dsimp only
  intro u v h₁ h₂ hZ₁ hZ₂ hu hv
  obtain ⟨M, hM, hCross⟩ := exists_assignmentGroundProductSum_cutoff_cross_sub_uncutTaylor_le
    m ν Z₁ Z₂ σ hn u v h₁ h₂ hZ₁ hZ₂ hu hv
  refine ⟨M, hM, fun Y c e r hr he hc hY₁ hY₂ z z' hz hz' => ?_⟩
  have hr₁ : 1 ≤ r := by
    have h := half_le_sourceScale m ν Z₁ Z₂
    linarith only [h, hr]
  have hR : 0 < 4 * r / 5 := by linarith only [hr₁]
  have hRadius : (4 * r / 5) / 8 ≤ r / 10 := by linarith
  rw [ambientAssignmentCrossOperator_scaledCutoff_inner_eq m Y ν c _ σ rfl
    (half_pos_of_sourceScale_le m ν Z₁ Z₂ hr) hR hRadius]
  exact (hCross Y c e hr₁ hr he hc hY₁ hY₂ z z' hz hz').2.2

end Isomerization
