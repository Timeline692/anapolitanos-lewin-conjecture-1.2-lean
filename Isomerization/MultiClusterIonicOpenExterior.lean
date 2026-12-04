import Isomerization.ExteriorBallMeanComponent
import Isomerization.MultiClusterIonicFieldMean

open Filter MeasureTheory Metric Set
open scoped BigOperators

noncomputable section
namespace Isomerization

private theorem continuousAt_weighted_invDistance_of_gap
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (pole : P → Spatial) (hpole : Measurable pole) (w : P → ℝ) (hw : Integrable w μ)
    (z : Spatial) {ε : ℝ} (hε : 0 < ε)
    (hSupport : ∀ᵐ x ∂μ, w x ≠ 0 → 2 * ε ≤ dist z (pole x)) :
    ContinuousAt (fun y => ∫ x, w x * invDistance y (pole x) ∂μ) z := by
  refine continuousAt_of_dominated
    (Eventually.of_forall fun y => hw.aestronglyMeasurable.mul
      ((measurable_const.dist hpole).inv.aestronglyMeasurable)) ?_ (hw.norm.mul_const ε⁻¹) ?_
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with y hy
    filter_upwards [hSupport] with x hx
    by_cases hw0 : w x = 0
    · simp [hw0]
    have hTriangle := dist_triangle z y (pole x)
    rw [dist_comm z y] at hTriangle
    have hLower : ε ≤ dist y (pole x) := by
      linarith only [hTriangle, mem_ball.mp hy, hx hw0]
    change ‖w x * (dist y (pole x))⁻¹‖ ≤ ‖w x‖ * ε⁻¹
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr dist_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_div] using one_div_le_one_div_of_le hε hLower) (norm_nonneg _)
  · filter_upwards [hSupport] with x hx
    by_cases hw0 : w x = 0
    · simpa only [hw0, zero_mul] using
        (continuousAt_const : ContinuousAt (fun _ : Spatial => (0 : ℝ)) z)
    have h : dist z (pole x) ≠ 0 := ne_of_gt ((by positivity : 0 < 2 * ε).trans_le (hx hw0))
    exact continuousAt_const.mul ((continuous_id.dist continuous_const).continuousAt.inv₀ h)

/-- The physical displacement exterior of the other centres, measured
from the initial position of the moved fragment. The obstacle radius
includes both particles' possible offsets. -/
def ionicShiftExterior {ι : Type*} (c : ι → Spatial) (a : ι) (r : ℝ) : Set Spatial :=
  labelledBallExterior (fun b : {b : ι // b ≠ a} => c b.val - c a) (fun _ => 2 * r)

set_option maxHeartbeats 3000000 in
/-- The exact physical field of a correlated representative is continuous
on its open exterior and has the local ball mean needed for the strict
sublevel component argument. -/
theorem representativeIonicShiftField_continuousOn_and_localBallMean
    {ι : Type*} [Fintype ι] [Nontrivial ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {n : ℕ} (σ : Fin n → ι) (a : ι) (q : ElectronAllocation ι n)
    {r : ℝ} (c : ι → Spatial) (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (u : closedDirichletFormDomain (clusterOccupationSector r c q)) :
    let Ω := ionicShiftExterior c a r
    let F := representativeIonicShiftField m Y ν σ a q
      (occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val))
    ContinuousOn F Ω ∧
      ∀ z ∈ Ω, ∃ η > 0, ∀ R > 0, R < η →
        (∫ y in ball z R, F y) = (volume : Measure Spatial).real (ball z R) * F z := by
  intro Ω F
  classical
  let I := assignedCoulombParticleIndices m ν σ a
  let v := occupationAssignmentPhysicalComponent r c σ (formEmbedding n u.val)
  let p (i : Fin m.nuclei ⊕ Fin n) := moleculeCoulombPosition m Y i (n := n)
  let l (i : Fin m.nuclei ⊕ Fin n) := i.elim ν σ
  let w := moleculeCoulombParticleCharge m n
  have hΩ (z : Spatial) (hz : z ∈ Ω) (b : ι) (hb : b ≠ a) : 2 * r < dist z (c b - c a) :=
    hz ⟨b, hb⟩
  constructor
  · intro z hz
    have hTerm (s : Spins n) (i : Fin m.nuclei ⊕ Fin n) (hi : i ∈ I)
        (j : Fin m.nuclei ⊕ Fin n) (hj : j ∈ Iᶜ) :
        ContinuousAt (fun y => (w i * w j) * ∫ x, ‖v s x‖ ^ 2 * invDistance y (p j x - p i x)) z := by
      have hi' : l i = a := (mem_assignedCoulombParticleIndices m ν σ a i).mp hi
      have hj' : l j ≠ a := fun h => (Finset.mem_compl.mp hj)
        ((mem_assignedCoulombParticleIndices m ν σ a j).mpr h)
      let ε := (dist z (c (l j) - c a) - 2 * r) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr (hΩ z hz (l j) hj'))
      have hOff : ∀ᵐ x : Positions n ∂volume, x ∉ clusterAssignmentCell r c σ → v s x = 0 :=
        (occupationAssignmentPhysicalComponent_ae r c σ (formEmbedding n u.val) s).mono fun x hx hx' =>
          hx.trans (indicator_of_notMem hx' _)
      have hPoint (x : Positions n) (h : x ∈ clusterAssignmentCell r c σ)
          (k : Fin m.nuclei ⊕ Fin n) : dist (p k x) (c (l k)) ≤ r := by
        cases k with
        | inl k => exact hY k
        | inr k => exact (h k).le
      have hPole : ∀ᵐ x : Positions n ∂volume, ‖v s x‖ ^ 2 ≠ 0 →
          2 * ε ≤ dist z (p j x - p i x) := by
        filter_upwards [hOff] with x hx hMass
        have hx' : x ∈ clusterAssignmentCell r c σ := by
          by_contra h
          exact hMass (by simp [hx h])
        have hiR := hPoint x hx' i
        have hjR := hPoint x hx' j
        have hClose : dist (p j x - p i x) (c (l j) - c a) ≤ 2 * r := by
          rw [dist_eq_norm, show p j x - p i x - (c (l j) - c a) =
            (p j x - c (l j)) - (p i x - c a) by abel]
          rw [hi', dist_eq_norm] at hiR
          rw [dist_eq_norm] at hjR
          exact (norm_sub_le _ _).trans (by linarith only [hiR, hjR])
        dsimp only [ε]
        linarith only [hClose, dist_triangle z (p j x - p i x) (c (l j) - c a)]
      have hMeas (k : Fin m.nuclei ⊕ Fin n) : Measurable (p k) := by
        cases k with
        | inl k => exact measurable_const
        | inr k => exact measurable_pi_apply _
      exact continuousAt_const.mul (continuousAt_weighted_invDistance_of_gap volume
        (fun x => p j x - p i x) ((hMeas j).sub (hMeas i)) (fun x => ‖v s x‖ ^ 2)
        (spinorL2_integrable_norm_sq (v s)) z hε hPole)
    apply ContinuousAt.continuousWithinAt
    exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun s _ =>
      tendsto_finset_sum _ fun i hi => tendsto_finset_sum _ fun j hj => hTerm s i hi j hj)
  · intro z hz
    let J := {b : ι // b ≠ a}
    letI : Nonempty J := ⟨⟨(exists_ne a).choose, (exists_ne a).choose_spec⟩⟩
    let gap (b : J) := dist z (c b.val - c a) - 2 * r
    let δ := (Finset.univ : Finset J).inf' Finset.univ_nonempty gap
    have hδ : 0 < δ := by
      obtain ⟨b, _, hMin⟩ := (Finset.univ : Finset J).exists_mem_eq_inf' Finset.univ_nonempty gap
      change δ = gap b at hMin
      rw [hMin]
      exact sub_pos.mpr (hΩ z hz b.val b.property)
    refine ⟨δ / 2, half_pos hδ, fun R hR hSmall => ?_⟩
    have hSep (b : ι) (hb : b ≠ a) : R + δ / 2 + 2 * r ≤ dist z (c b - c a) := by
      have h := Finset.inf'_le gap (Finset.mem_univ (⟨b, hb⟩ : J))
      change δ ≤ dist z (c b - c a) - 2 * r at h
      linarith only [h, hSmall]
    exact integral_ball_representativeIonicShiftField_eq m Y ν σ a q c hY u z
      hR (half_pos hδ) hSep

end Isomerization
