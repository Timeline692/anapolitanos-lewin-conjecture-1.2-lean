import Isomerization.PhysicalMultipoleMatrix
import Isomerization.SmoothClusterDistance

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace Isomerization

private def fragmentNuclearRadiusMoment6 (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (side : Bool) (c : Spatial) : ℝ :=
  chargeRadiusMoment6 (fun i : Fin (nuclearFragment m ν side).nuclei =>
    ((nuclearFragment m ν side).charge i : ℝ))
    (fun i => (nuclearFragmentConfiguration m Y ν side).val i - c)

private theorem fragmentChargeRadiusMoment6_split (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (side : Bool) {a : ℕ} (c : Spatial) (x : Positions a) :
    chargeRadiusMoment6 (fragmentPointCharge m ν side)
        (fun i => fragmentChargePosition m Y ν side x i - c) =
      fragmentNuclearRadiusMoment6 m Y ν side c + ∑ i, dist (x i) c ^ 6 := by
  simp [chargeRadiusMoment6, fragmentNuclearRadiusMoment6, Fintype.sum_sum_type,
    fragmentPointCharge, fragmentChargePosition, dist_eq_norm]

/-- The nuclear contribution to the cross-fragment sixth-moment envelope. -/
def clusterCrossNuclearMoment6 (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c₁ c₂ : Spatial) (a b : ℕ) : ℝ :=
  fragmentNuclearRadiusMoment6 m Y ν false c₁ * ((nuclearFragment m ν true).electrons + (b : ℝ)) +
    ((nuclearFragment m ν false).electrons + (a : ℝ)) * fragmentNuclearRadiusMoment6 m Y ν true c₂

/-- Coefficient of a common pointwise electron radius to the sixth power. -/
def clusterCrossElectronFactor (m : Molecule) (ν : Fin m.nuclei → Bool) (a b : ℕ) : ℝ :=
  (a : ℝ) * ((nuclearFragment m ν true).electrons + (b : ℝ)) +
    ((nuclearFragment m ν false).electrons + (a : ℝ)) * (b : ℝ)

theorem clusterCrossMomentEnvelope6_le_of_electron_dist (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c₁ c₂ : Spatial) {a b : ℕ} (z : Positions a × Positions b)
    {w : ℝ} (h₁ : ∀ i, dist (z.1 i) c₁ ≤ w) (h₂ : ∀ j, dist (z.2 j) c₂ ≤ w) :
    clusterCrossMomentEnvelope6 m Y ν c₁ c₂ z ≤
      clusterCrossNuclearMoment6 m Y ν c₁ c₂ a b + clusterCrossElectronFactor m ν a b * w ^ 6 := by
  have hleft : (∑ i, dist (z.1 i) c₁ ^ 6) ≤ (a : ℝ) * w ^ 6 := by
    calc
      _ ≤ ∑ _ : Fin a, w ^ 6 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h₁ i) 6
      _ = _ := by simp
  have hright : (∑ j, dist (z.2 j) c₂ ^ 6) ≤ (b : ℝ) * w ^ 6 := by
    calc
      _ ≤ ∑ _ : Fin b, w ^ 6 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (h₂ j) 6
      _ = _ := by simp
  unfold clusterCrossMomentEnvelope6
  simp only [fragmentChargeRadiusMoment6_split, absChargeSum_fragmentPointCharge]
  calc
    _ ≤ (fragmentNuclearRadiusMoment6 m Y ν false c₁ + (a : ℝ) * w ^ 6) *
          ((nuclearFragment m ν true).electrons + (b : ℝ)) +
        ((nuclearFragment m ν false).electrons + (a : ℝ)) *
          (fragmentNuclearRadiusMoment6 m Y ν true c₂ + (b : ℝ) * w ^ 6) :=
      add_le_add (mul_le_mul_of_nonneg_right (add_le_add_left hleft _) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add_left hright _) (by positivity))
    _ = _ := by unfold clusterCrossNuclearMoment6 clusterCrossElectronFactor; ring

/-- A point within half the separation of its assigned centre has that centre
as a nearest centre. -/
theorem nearestClusterDistance_eq_dist_of_assigned (c : Bool → Spatial) (z : Spatial)
    (side : Bool) {r : ℝ} (hsep : r ≤ dist (c false) (c true))
    (hz : 2 * dist z (c side) ≤ r) :
    nearestClusterDistance c z = dist z (c side) := by
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ side)) ?_
  apply Finset.le_inf'
  intro other _
  by_cases h : other = side
  · subst other
    exact le_rfl
  have hcentres : r ≤ dist (c side) (c other) := by
    cases side <;> cases other <;> simp_all only [not_false_eq_true, not_true_eq_false,
      Bool.false_eq_true, Bool.true_eq_false, dist_comm (c true) (c false)]
  have htriangle := dist_triangle (c side) z (c other)
  rw [dist_comm (c side) z] at htriangle
  linarith

/-- On separated assigned support balls the physical cross-moment envelope is
bounded by the nuclear part and the sixth power of the farthest-nearest
electron distance in the original full configuration. -/
theorem clusterCrossMomentEnvelope6_le_of_assigned_balls {n : ℕ} (m : Molecule)
    (Y : Configuration m) (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (hn : 0 < n)
    (c : Bool → Spatial) (x : Positions n) {r : ℝ} (hr : 0 ≤ r)
    (hsep : r ≤ dist (c false) (c true))
    (hleft : ∀ i : S, dist (x i) (c false) ≤ r / 10)
    (hright : ∀ i : {i : Fin n // i ∉ S}, dist (x i) (c true) ≤ r / 10) :
    clusterCrossMomentEnvelope6 m Y ν (c false) (c true) (electronicClusterFinSplit S x) ≤
      clusterCrossNuclearMoment6 m Y ν (c false) (c true) S.card (n - S.card) +
        clusterCrossElectronFactor m ν S.card (n - S.card) * farthestClusterDistance c x hn ^ 6 := by
  have hfar (i : Fin n) : nearestClusterDistance c (x i) ≤ farthestClusterDistance c x hn :=
    Finset.le_sup' (fun j => nearestClusterDistance c (x j)) (Finset.mem_univ i)
  apply clusterCrossMomentEnvelope6_le_of_electron_dist
  · intro j
    let i := (clusterInsideIndex S).symm j
    have hsplit := electronicClusterFinSplit_left S x i
    rw [(clusterInsideIndex S).apply_symm_apply j] at hsplit
    rw [hsplit, ← nearestClusterDistance_eq_dist_of_assigned c (x i) false hsep
      (by linarith only [hleft i, hr])]
    exact hfar i
  · intro j
    let i := (clusterOutsideIndex S).symm j
    have hsplit := electronicClusterFinSplit_right S x i
    rw [(clusterOutsideIndex S).apply_symm_apply j] at hsplit
    rw [hsplit, ← nearestClusterDistance_eq_dist_of_assigned c (x i) true hsep
      (by linarith only [hright i, hr])]
    exact hfar i

theorem continuous_clusterCrossMomentEnvelope6 (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (c₁ c₂ : Spatial) {a b : ℕ} :
    Continuous (clusterCrossMomentEnvelope6 m Y ν (a := a) (b := b) c₁ c₂) := by
  have hmom (side : Bool) (c : Spatial) (k : ℕ) :
      Continuous (fun x : Positions k => chargeRadiusMoment6 (fragmentPointCharge m ν side)
        (fun i => fragmentChargePosition m Y ν side x i - c)) := by
    unfold chargeRadiusMoment6
    exact continuous_finset_sum _ fun i _ => continuous_const.mul
      ((((continuous_fragmentChargePosition m Y ν side i).sub continuous_const).norm).pow 6)
  unfold clusterCrossMomentEnvelope6
  exact (((hmom false c₁ a).comp continuous_fst).mul continuous_const).add
    (continuous_const.mul ((hmom true c₂ b).comp continuous_snd))

/-- An integrable sixth moment in full electron coordinates supplies the
weighted moment in the split physical interaction estimate. -/
theorem integrable_clusterCrossMomentEnvelope6_of_assigned_balls {n : ℕ} (m : Molecule)
    (Y : Configuration m) (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (hn : 0 < n)
    (c : Bool → Spatial) {r : ℝ} (hr : 0 ≤ r) (hsep : r ≤ dist (c false) (c true))
    (ψ : Positions n → ℂ) (hψ : AEStronglyMeasurable ψ)
    (hmass : Integrable (fun x => ‖ψ x‖ ^ 2))
    (hmoment : Integrable (fun x => farthestClusterDistance c x hn ^ 6 * ‖ψ x‖ ^ 2))
    (hsupp : ∀ᵐ x, ψ x ≠ 0 →
      (∀ i : S, dist (x i) (c false) ≤ r / 10) ∧
      (∀ i : {i : Fin n // i ∉ S}, dist (x i) (c true) ≤ r / 10)) :
    let W := clusterCrossMomentEnvelope6 m Y ν (a := S.card) (b := n - S.card) (c false) (c true)
    let e := electronicClusterFinSplit S
    Integrable (fun z => W z * ‖ψ (e.symm z)‖ ^ 2) ∧
      (∫ z, W z * ‖ψ (e.symm z)‖ ^ 2) ≤
        clusterCrossNuclearMoment6 m Y ν (c false) (c true) S.card (n - S.card) *
          (∫ x, ‖ψ x‖ ^ 2) +
        clusterCrossElectronFactor m ν S.card (n - S.card) *
          (∫ x, farthestClusterDistance c x hn ^ 6 * ‖ψ x‖ ^ 2) := by
  let W := clusterCrossMomentEnvelope6 m Y ν (a := S.card) (b := n - S.card) (c false) (c true)
  let e := electronicClusterFinSplit S
  let C := clusterCrossNuclearMoment6 m Y ν (c false) (c true) S.card (n - S.card)
  let D := clusterCrossElectronFactor m ν S.card (n - S.card)
  let F (x : Positions n) := W (e x) * ‖ψ x‖ ^ 2
  let G (x : Positions n) := C * ‖ψ x‖ ^ 2 + D * (farthestClusterDistance c x hn ^ 6 * ‖ψ x‖ ^ 2)
  have hG : Integrable G := (hmass.const_mul C).add (hmoment.const_mul D)
  have hFm : AEStronglyMeasurable F :=
    ((continuous_clusterCrossMomentEnvelope6 m Y ν (c false) (c true)).measurable.comp
      e.measurable).aestronglyMeasurable.mul (hψ.norm.pow 2)
  have hnonneg (x : Positions n) : 0 ≤ F x :=
    mul_nonneg (clusterCrossMomentEnvelope6_nonneg m Y ν _ _ (e x)) (sq_nonneg _)
  have hpoint : ∀ᵐ x, F x ≤ G x := by
    filter_upwards [hsupp] with x hx
    by_cases h : ψ x = 0
    · simp [F, G, h]
    · obtain ⟨hleft, hright⟩ := hx h
      calc
        F x ≤ (C + D * farthestClusterDistance c x hn ^ 6) * ‖ψ x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (clusterCrossMomentEnvelope6_le_of_assigned_balls m Y ν S hn c x hr hsep hleft hright)
            (sq_nonneg _)
        _ = G x := by unfold G; ring
  have hF : Integrable F := hG.mono' hFm (hpoint.mono fun x hx => by
    rwa [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)])
  have hsplit : (fun z => F (e.symm z)) = fun z => W z * ‖ψ (e.symm z)‖ ^ 2 := by
    funext z
    simp [F]
  refine ⟨hsplit ▸ (integrable_electronicClusterFinSplit_iff S F).mpr hF, ?_⟩
  change (∫ z, W z * ‖ψ (e.symm z)‖ ^ 2) ≤ _
  calc
    _ = ∫ x, F x := by
      rw [← hsplit]
      exact (measurePreserving_electronicClusterFinSplit S).symm.integral_comp
        e.symm.measurableEmbedding F
    _ ≤ ∫ x, G x := integral_mono_ae hF hG hpoint
    _ = _ := by
      change (∫ x, C * ‖ψ x‖ ^ 2 + D * (farthestClusterDistance c x hn ^ 6 * ‖ψ x‖ ^ 2)) = _
      rw [integral_add (hmass.const_mul C) (hmoment.const_mul D), integral_const_mul, integral_const_mul]

end Isomerization
