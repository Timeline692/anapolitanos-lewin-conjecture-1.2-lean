import Isomerization.NeutralCoulombSource
import Isomerization.AssignedClusterMoments
import Isomerization.ClusterOccupationForm
import Isomerization.ClusterOccupationLower
import Isomerization.ClosedJetIntegrals

open Filter MeasureTheory Metric Set
open scoped BigOperators InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The number entering the neutral two-fragment source estimate. -/
def neutralOccupationSourceConstant (m : Molecule) (ν : Fin m.nuclei → Bool) : ℝ :=
  48 * ((nuclearFragment m ν false).electrons : ℝ) * (nuclearFragment m ν true).electrons

private theorem dist_bool_centres_eq (c : Bool → Spatial) {r : ℝ} (hr : 0 < r) (e : Spatial)
    (he : ‖e‖ = 1) (hsep : c true - c false = r • e) : dist (c false) (c true) = r := by
  rw [dist_comm, dist_eq_norm, hsep, norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]

private theorem neutralOccupation_disjoint_closedBalls (c : Bool → Spatial) {R r : ℝ}
    (hr : 0 < r) (hNear : R ≤ r / 10) (e : Spatial) (he : ‖e‖ = 1)
    (hsep : c true - c false = r • e) :
    Pairwise fun a b => Disjoint (closedBall (c a) R) (closedBall (c b) R) := by
  have hdist := dist_bool_centres_eq c hr e he hsep
  apply pairwise_disjoint_clusterClosedBalls
  intro a b hab
  cases a <;> cases b <;> simp_all [dist_comm (c true) (c false)] <;> linarith only [hNear, hr, hdist]

/-- On the exact neutral assignment cell, both the physical source estimate
and the dipole approximation use the same nearest-centre radius. -/
theorem clusterSectorCrossPotential_neutral_bounds_on_assignment (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (hn : 0 < n) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r : ℝ} (hr : 0 < r) (hNear : R ≤ r / 10) (hBR : B ≤ R)
    (e : Spatial) (he : ‖e‖ = 1) (hsep : c true - c false = r • e)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (σ : Fin n → Bool)
    (hσ : clusterAssignmentAllocation σ = q) {x : Positions n} (hx : x ∈ clusterAssignmentCell R c σ) :
    let S := electronicRegionIndices (some ∘ σ) false
    let z := electronicClusterFinSplit S x
    let w := max B (farthestClusterDistance c x hn)
    |clusterSectorCrossPotential m Y ν R c q x| ≤ (neutralOccupationSourceConstant m ν / r ^ 3) * w ^ 2 ∧
      |clusterSectorCrossPotential m Y ν R c q x - clusterCrossDipoleTerm m Y ν (c false) (c true) r e z.1 z.2| ≤
        (128 * ((nuclearFragment m ν false).electrons : ℝ) * (nuclearFragment m ν true).electrons / r ^ 4) * w ^ 3 := by
  let S := electronicRegionIndices (some ∘ σ) false
  let z := electronicClusterFinSplit S x
  let w := max B (farthestClusterDistance c x hn)
  have hdist := dist_bool_centres_eq c hr e he hsep
  have helectron (i : Fin n) : dist (x i) (c (σ i)) ≤ r / 10 ∧ dist (x i) (c (σ i)) ≤ w := by
    have hnear := (hx i).le.trans hNear
    have heq := nearestClusterDistance_eq_dist_of_assigned c (x i) (σ i) hdist.ge
      (by linarith only [hnear, hr.le])
    refine ⟨hnear, ?_⟩
    rw [← heq]
    exact (Finset.le_sup' (fun j => nearestClusterDistance c (x j)) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hnuc (a : Bool) (i : Fin (nuclearFragment m ν a).nuclei) :
      ‖(nuclearFragmentConfiguration m Y ν a).val i - c a‖ ≤ r / 10 ∧
        ‖(nuclearFragmentConfiguration m Y ν a).val i - c a‖ ≤ w := by
    have hnear : ‖(nuclearFragmentConfiguration m Y ν a).val i - c a‖ ≤ B := by
      rw [← dist_eq_norm, nuclearFragmentConfiguration_apply]
      simpa only [nuclearFragmentEmbedding_label] using hY (nuclearFragmentEmbedding m ν a i)
    exact ⟨hnear.trans (hBR.trans hNear), hnear.trans (le_max_left _ _)⟩
  have hS (i : Fin n) : i ∈ S ↔ σ i = false := by simp [S]
  have hleft (i : FragmentChargeIndex m ν false S.card) :
      ‖fragmentChargePosition m Y ν false z.1 i - c false‖ ≤ r / 10 ∧
        ‖fragmentChargePosition m Y ν false z.1 i - c false‖ ≤ w := by
    cases i with
    | inl i => exact hnuc false i
    | inr i =>
      let j := (clusterInsideIndex S).symm i
      have hs := electronicClusterFinSplit_left S x j
      rw [Equiv.apply_symm_apply] at hs
      have hj := (hS j).mp j.property
      change ‖z.1 i - c false‖ ≤ _ ∧ ‖z.1 i - c false‖ ≤ _
      rw [← dist_eq_norm, hs]
      simpa only [hj] using helectron (j : Fin n)
  have hright (i : FragmentChargeIndex m ν true (n - S.card)) :
      ‖fragmentChargePosition m Y ν true z.2 i - c true‖ ≤ r / 10 ∧
        ‖fragmentChargePosition m Y ν true z.2 i - c true‖ ≤ w := by
    cases i with
    | inl i => exact hnuc true i
    | inr i =>
      let j := (clusterOutsideIndex S).symm i
      have hs := electronicClusterFinSplit_right S x j
      rw [Equiv.apply_symm_apply] at hs
      have hj : σ j = true := by
        cases h : σ j
        · exact (j.property ((hS j).mpr h)).elim
        · rfl
      change ‖z.2 i - c true‖ ≤ _ ∧ ‖z.2 i - c true‖ ≤ _
      rw [← dist_eq_norm, hs]
      simpa only [hj] using helectron (j : Fin n)
  have ha : S.card = (nuclearFragment m ν false).electrons := by
    dsimp only [S]
    rw [electronicRegionIndices_some_comp_card, hσ, hneutral]
  have hb : n - S.card = (nuclearFragment m ν true).electrons := by
    have hc : Sᶜ = electronicRegionIndices (some ∘ σ) true := by
      ext i
      rw [Finset.mem_compl, hS, mem_electronicRegionIndices]
      cases h : σ i <;> simp [h]
    calc
      _ = Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]
      _ = _ := by rw [hc, electronicRegionIndices_some_comp_card, hσ, hneutral]
  have h := clusterSectorCrossPotential_bool_eq_clusterCrossCoulomb m Y ν R c q
    (neutralOccupation_disjoint_closedBalls c hr hNear e he hsep) σ hσ hx
  change clusterSectorCrossPotential m Y ν R c q x = clusterCrossCoulomb m Y ν z.1 z.2 at h
  change |clusterSectorCrossPotential m Y ν R c q x| ≤ _ ∧
    |clusterSectorCrossPotential m Y ν R c q x - clusterCrossDipoleTerm m Y ν (c false) (c true) r e z.1 z.2| ≤ _
  rw [h]
  exact neutral_clusterCrossCoulomb_source_and_dipole_error_le m Y ν z.1 z.2 _ _ e hr he hsep ha hb hleft hright

theorem clusterSectorCrossPotential_abs_le_neutral_radius (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (hn : 0 < n) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r : ℝ} (hr : 0 < r) (hNear : R ≤ r / 10) (hBR : B ≤ R)
    (e : Spatial) (he : ‖e‖ = 1) (hsep : c true - c false = r • e)
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B) (x : Positions n) :
    |clusterSectorCrossPotential m Y ν R c q x| ≤
      (neutralOccupationSourceConstant m ν / r ^ 3) * max B (farthestClusterDistance c x hn) ^ 2 := by
  by_cases hx : x ∈ clusterOccupationSector R c q
  · obtain ⟨σ, hσ, hx⟩ := (mem_clusterOccupationSector R c q x).mp hx
    exact (clusterSectorCrossPotential_neutral_bounds_on_assignment m Y ν hn c q hneutral
      hr hNear hBR e he hsep hY σ hσ hx).1
  · rw [clusterSectorCrossPotential_eq_zero_of_not_mem m Y ν R c q hx, abs_zero]
    unfold neutralOccupationSourceConstant
    positivity

private theorem fermionOccupationCrossOperator_norm_sq_eq (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {R d : ℝ} (hd : 0 < d) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b)) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ R)
    (u : FermionHilbertL2 n) :
    let f := clusterSectorCrossPotential m Y ν R c q
    let V := fermionOccupationCrossOperator m Y ν hd c q hsep hY
    (∀ s, Integrable (fun x => f x ^ 2 * ‖u.val s x‖ ^ 2)) ∧
      ‖V u‖ ^ 2 = ∑ s, ∫ x, f x ^ 2 * ‖u.val s x‖ ^ 2 := by
  let f := clusterSectorCrossPotential m Y ν R c q
  let V := fermionOccupationCrossOperator m Y ν hd c q hsep hY
  have hval (s : Spins n) : (fun x => ‖(V u).val s x‖ ^ 2) =ᵐ[volume] fun x => f x ^ 2 * ‖u.val s x‖ ^ 2 := by
    have hv : ((V u).val s : Positions n → ℂ) =ᵐ[volume] fun x => f x • u.val s x :=
      fermionBoundedMultiplier_ae _ _ _ _ u s
    filter_upwards [hv] with x hx
    rw [hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨fun s => (spinorL2_integrable_norm_sq ((V u).val s)).congr (hval s), ?_⟩
  change ‖(V u).val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun s _ => (spinorL2_norm_sq_eq_integral _).trans (integral_congr_ae (hval s))

/-- The actual physical interaction applied to a neutral localized state
is controlled by its mass and fourth spatial moment with inverse-cubic scale. -/
theorem norm_fermionOccupationCrossOperator_sq_le_neutral_fourthMoment
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (hn : 0 < n)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r d : ℝ} (hr : 0 < r) (hd : 0 < d) (hNear : R ≤ r / 10) (hBR : B ≤ R)
    (e : Spatial) (he : ‖e‖ = 1) (hdir : c true - c false = r • e)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B)
    (u : FermionHilbertL2 n)
    (hmoment : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 4 * ‖u.val s x‖ ^ 2)) :
    let hYR (j) := (hY j).trans hBR
    ‖fermionOccupationCrossOperator m Y ν hd c q hsep hYR u‖ ^ 2 ≤
      (neutralOccupationSourceConstant m ν / r ^ 3) ^ 2 *
        (B ^ 4 * ‖u‖ ^ 2 + ∑ s, ∫ x, farthestClusterDistance c x hn ^ 4 * ‖u.val s x‖ ^ 2) := by
  let ρ (x : Positions n) := farthestClusterDistance c x hn
  let K := neutralOccupationSourceConstant m ν / r ^ 3
  let f := clusterSectorCrossPotential m Y ν R c q
  let hYR (j) := (hY j).trans hBR
  let V := fermionOccupationCrossOperator m Y ν hd c q hsep hYR
  have hK : 0 ≤ K := by unfold K neutralOccupationSourceConstant; positivity
  obtain ⟨hi, heq⟩ := fermionOccupationCrossOperator_norm_sq_eq m Y ν hd c q hsep hYR u
  have hmass (s : Spins n) : Integrable (fun x => ‖u.val s x‖ ^ 2) := spinorL2_integrable_norm_sq _
  have hmaj (s : Spins n) : Integrable (fun x => K ^ 2 * (B ^ 4 * ‖u.val s x‖ ^ 2 + ρ x ^ 4 * ‖u.val s x‖ ^ 2)) :=
    (((hmass s).const_mul (B ^ 4)).add (hmoment s)).const_mul (K ^ 2)
  have hp (s : Spins n) (x : Positions n) :
      f x ^ 2 * ‖u.val s x‖ ^ 2 ≤ K ^ 2 * (B ^ 4 * ‖u.val s x‖ ^ 2 + ρ x ^ 4 * ‖u.val s x‖ ^ 2) := by
    have hpoint := clusterSectorCrossPotential_abs_le_neutral_radius m Y ν hn c q hneutral
      hr hNear hBR e he hdir hY x
    have hsq : f x ^ 2 ≤ (K * max B (ρ x) ^ 2) ^ 2 := by
      rw [← sq_abs (f x)]
      exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK (sq_nonneg _))).mpr hpoint
    have hpow : max B (ρ x) ^ 4 ≤ B ^ 4 + ρ x ^ 4 := by
      rcases le_total B (ρ x) with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    calc
      _ ≤ (K * max B (ρ x) ^ 2) ^ 2 * ‖u.val s x‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = K ^ 2 * (max B (ρ x) ^ 4 * ‖u.val s x‖ ^ 2) := by ring
      _ ≤ K ^ 2 * ((B ^ 4 + ρ x ^ 4) * ‖u.val s x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  change ‖V u‖ ^ 2 ≤ _
  rw [heq]
  calc
    _ ≤ ∑ s, ∫ x, K ^ 2 * (B ^ 4 * ‖u.val s x‖ ^ 2 + ρ x ^ 4 * ‖u.val s x‖ ^ 2) :=
      Finset.sum_le_sum fun s _ => integral_mono (hi s) (hmaj s) (hp s)
    _ = K ^ 2 * (B ^ 4 * ‖u‖ ^ 2 + ∑ s, ∫ x, ρ x ^ 4 * ‖u.val s x‖ ^ 2) := by
      have he (s : Spins n) :
          (∫ x, B ^ 4 * ‖u.val s x‖ ^ 2 + ρ x ^ 4 * ‖u.val s x‖ ^ 2) =
            B ^ 4 * ‖u.val s‖ ^ 2 + ∫ x, ρ x ^ 4 * ‖u.val s x‖ ^ 2 := by
        rw [integral_add ((hmass s).const_mul _) (hmoment s), integral_const_mul, ← spinorL2_norm_sq_eq_integral]
      change _ = K ^ 2 * (B ^ 4 * ‖u.val‖ ^ 2 + _)
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [integral_const_mul, he, ← Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := rfl

/-- The inverse-cubic bound in physical Hilbert norm. -/
theorem norm_fermionOccupationCrossOperator_le_neutral_fourthMoment
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (hn : 0 < n)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r d : ℝ} (hr : 0 < r) (hd : 0 < d) (hNear : R ≤ r / 10) (hBR : B ≤ R)
    (e : Spatial) (he : ‖e‖ = 1) (hdir : c true - c false = r • e)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B)
    (u : FermionHilbertL2 n)
    (hmoment : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 4 * ‖u.val s x‖ ^ 2)) :
    let hYR (j) := (hY j).trans hBR
    ‖fermionOccupationCrossOperator m Y ν hd c q hsep hYR u‖ ≤
      (neutralOccupationSourceConstant m ν / r ^ 3) *
        Real.sqrt (B ^ 4 * ‖u‖ ^ 2 + ∑ s, ∫ x, farthestClusterDistance c x hn ^ 4 * ‖u.val s x‖ ^ 2) := by
  let M := B ^ 4 * ‖u‖ ^ 2 + ∑ s, ∫ x, farthestClusterDistance c x hn ^ 4 * ‖u.val s x‖ ^ 2
  let A := neutralOccupationSourceConstant m ν / r ^ 3
  have hM : 0 ≤ M := add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (Finset.sum_nonneg fun s _ => integral_nonneg fun x => mul_nonneg (by positivity) (sq_nonneg _))
  have hA : 0 ≤ A := by unfold A neutralOccupationSourceConstant; positivity
  change ‖fermionOccupationCrossOperator m Y ν hd c q hsep (fun j => (hY j).trans hBR) u‖ ≤ A * Real.sqrt M
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hM]
  exact norm_fermionOccupationCrossOperator_sq_le_neutral_fourthMoment m Y ν hn c q hneutral
    hr hd hNear hBR e he hdir hsep hY u hmoment

/-- An inverse difference of order one contributes order seven when paired
with the actual neutral cross sources on both sides. -/
theorem norm_occupationNeutralSchurPairing_sub_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (hn : 0 < n) (c : Bool → Spatial) (q : ElectronAllocation Bool n)
    (hneutral : ∀ a, q.val a = (nuclearFragment m ν a).electrons)
    {B R r d : ℝ} (hr : 0 < r) (hd : 0 < d) (hNear : R ≤ r / 10) (hBR : B ≤ R)
    (e : Spatial) (he : ‖e‖ = 1) (hdir : c true - c false = r • e)
    (hsep : Pairwise fun a b => 2 * R + d ≤ dist (c a) (c b))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ B)
    (u v : FermionHilbertL2 n)
    (hu : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 4 * ‖u.val s x‖ ^ 2))
    (hv : ∀ s, Integrable (fun x => farthestClusterDistance c x hn ^ 4 * ‖v.val s x‖ ^ 2))
    (G G₀ : FermionHilbertL2 n →L[ℂ] FermionHilbertL2 n) {D : ℝ} (hG : ‖G - G₀‖ ≤ D / r) :
    let V := fermionOccupationCrossOperator m Y ν hd c q hsep (fun j => (hY j).trans hBR)
    let M (g : FermionHilbertL2 n) := B ^ 4 * ‖g‖ ^ 2 +
      ∑ s, ∫ x, farthestClusterDistance c x hn ^ 4 * ‖g.val s x‖ ^ 2
    ‖inner ℂ (V u) (G (V v)) - inner ℂ (V u) (G₀ (V v))‖ ≤
      D * (neutralOccupationSourceConstant m ν) ^ 2 * Real.sqrt (M u) * Real.sqrt (M v) / r ^ 7 := by
  let V := fermionOccupationCrossOperator m Y ν hd c q hsep (fun j => (hY j).trans hBR)
  let M (g : FermionHilbertL2 n) := B ^ 4 * ‖g‖ ^ 2 +
    ∑ s, ∫ x, farthestClusterDistance c x hn ^ 4 * ‖g.val s x‖ ^ 2
  let A := neutralOccupationSourceConstant m ν / r ^ 3
  have hU : ‖V u‖ ≤ A * Real.sqrt (M u) :=
    norm_fermionOccupationCrossOperator_le_neutral_fourthMoment m Y ν hn c q hneutral
      hr hd hNear hBR e he hdir hsep hY u hu
  have hV : ‖V v‖ ≤ A * Real.sqrt (M v) :=
    norm_fermionOccupationCrossOperator_le_neutral_fourthMoment m Y ν hn c q hneutral
      hr hd hNear hBR e he hdir hsep hY v hv
  change ‖inner ℂ (V u) (G (V v)) - inner ℂ (V u) (G₀ (V v))‖ ≤ _
  rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply]
  calc
    _ ≤ ‖V u‖ * ‖(G - G₀) (V v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖V u‖ * (‖G - G₀‖ * ‖V v‖) :=
      mul_le_mul_of_nonneg_left ((G - G₀).le_opNorm (V v)) (norm_nonneg _)
    _ ≤ (A * Real.sqrt (M u)) * ((D / r) * (A * Real.sqrt (M v))) :=
      mul_le_mul hU (mul_le_mul hG hV (norm_nonneg _) ((G - G₀).opNorm_nonneg.trans hG))
        (mul_nonneg (G - G₀).opNorm_nonneg (norm_nonneg _)) ((norm_nonneg _).trans hU)
    _ = _ := by dsimp only [A]; field_simp [hr.ne']; ring

end Isomerization
