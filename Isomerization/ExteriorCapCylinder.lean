import Isomerization.AngularSublevelLift
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Topology.Sequences

open Set Filter
open scoped Topology

namespace Isomerization

/-- A negative leading coefficient at an accumulation direction yields a
whole exterior cylinder in the component of the approaching entrances. -/
theorem exists_exterior_capCylinder_of_negative_leading
    {A X : Type*} [TopologicalSpace A] [LocPathConnectedSpace A] [TopologicalSpace X]
    {L : ℝ} (realize : Ici L × A → X) (hRealize : Continuous realize)
    (E : X → ℝ) (D C : ℝ) (J : Ici L × A → ℝ)
    {H : A → ℝ} (hH : Continuous H) {e₀ : A} (hNegative : H e₀ < 0)
    (k : ℕ) (hk : k ≤ 6)
    (hBound : ∀ (r : Ici L), 1 ≤ r.val → ∀ e,
      r.val ^ k * J (r, e) ≤ H e + C / r.val)
    (hEnergy : ∀ (r : Ici L) e, 1 ≤ r.val → E (realize (r, e)) - D ≤ J (r, e))
    (anchor : X)
    (hHit : ∀ V ∈ 𝓝 e₀, ∀ R : ℝ, ∃ q : Ici L × A,
      R < q.1.val ∧ q.2 ∈ V ∧ JoinedIn {z | E z < D} anchor (realize q)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, max L 1 ≤ R ∧ ∃ V : Set A,
      IsOpen V ∧ e₀ ∈ V ∧ IsPathConnected V ∧
      ∀ r : Ici L, R < r.val → ∀ e ∈ V,
        J (r, e) ≤ -(δ / r.val ^ 6) ∧ JoinedIn {z | E z < D} anchor (realize (r, e)) := by
  let δ := -H e₀ / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let U := {e | H e < -2 * δ}
  let V := pathComponentIn U e₀
  have he₀ : e₀ ∈ U := by change H e₀ < -2 * δ; dsimp [δ]; linarith
  have heV : e₀ ∈ V := mem_pathComponentIn_self he₀
  have hOpen : IsOpen V := (isOpen_lt hH continuous_const).pathComponentIn e₀
  have hPathV : IsPathConnected V := isPathConnected_pathComponentIn he₀
  let R := max (max L 1) (C / δ)
  have hBase : max L 1 ≤ R := le_max_left _ _
  have hRL : L ≤ R := (le_max_left _ _).trans hBase
  have hR₁ : 1 ≤ R := (le_max_right _ _).trans hBase
  have hJ (r : Ici L) (hr : R < r.val) (e : A) (he : e ∈ V) :
      J (r, e) ≤ -(δ / r.val ^ 6) := by
    have hr₁ := hR₁.trans hr.le
    have hrPos := zero_lt_one.trans_le hr₁
    have hError : C / r.val ≤ δ := by
      have hC := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hr.le)
      exact (div_le_iff₀ hrPos).mpr (by simpa only [mul_comm] using hC)
    have hLead : H e < -2 * δ := (pathComponentIn_subset he : e ∈ U)
    have hScaled : r.val ^ k * J (r, e) ≤ -δ :=
      (hBound r hr₁ e).trans (by linarith only [hLead, hError])
    have hRpow := pow_pos hrPos k
    have hDiv : J (r, e) ≤ -(δ / r.val ^ k) := by
      rw [← neg_div]
      exact (le_div_iff₀ hRpow).mpr (by simpa only [mul_comm] using hScaled)
    exact hDiv.trans (neg_le_neg
      (div_le_div_of_nonneg_left hδ.le hRpow (pow_le_pow_right₀ hr₁ hk)))
  have hStrict (r : Ici L) (hr : R < r.val) (e : A) (he : e ∈ V) :
      E (realize (r, e)) < D := by
    have hPos : 0 < δ / r.val ^ 6 :=
      div_pos hδ (pow_pos (zero_lt_one.trans_le (hR₁.trans hr.le)) _)
    linarith only [hEnergy r e (hR₁.trans hr.le), hJ r hr e he, hPos]
  obtain ⟨q, hqr, hqe, hq⟩ := hHit V (hOpen.mem_nhds heV) R
  have hRad : IsPathConnected {r : Ici L | R < r.val} :=
    ((convex_Ioi R).isPathConnected ⟨R + 1, by simp⟩).preimage_coe
      (fun x hx => hRL.trans (le_of_lt hx))
  refine ⟨δ, hδ, R, hBase, V, hOpen, heV, hPathV, fun r hr e he => ⟨hJ r hr e he, ?_⟩⟩
  have hRadial : JoinedIn {z | E z < D} (realize q) (realize (r, q.2)) := by
    refine ((hRad.joinedIn q.1 hqr r hr).map
      (hRealize.comp (continuous_id.prodMk continuous_const))).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hStrict t ht q.2 hqe
  have hAngular : JoinedIn {z | E z < D} (realize (r, q.2)) (realize (r, e)) := by
    refine ((hPathV.joinedIn q.2 hqe e he).map
      (hRealize.comp (continuous_const.prodMk continuous_id))).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hStrict r hr t ht
  exact hq.trans (hRadial.trans hAngular)

/-- Arbitrarily distant witnesses with a uniform negative leading margin
have a limiting direction whose every neighborhood is hit far out. -/
theorem exists_negative_accumulation_of_distant_directions
    {A X : Type*} [TopologicalSpace A] [FirstCountableTopology A] [CompactSpace A]
    [TopologicalSpace X] {L : ℝ} (realize : Ici L × A → X)
    (E : X → ℝ) (D : ℝ) {H : A → ℝ} (hH : Continuous H) {η : ℝ} (hη : 0 < η)
    (anchor : X) (hDistant : ∀ R : ℝ, ∃ q : Ici L × A,
      R < q.1.val ∧ H q.2 ≤ -η ∧ JoinedIn {z | E z < D} anchor (realize q)) :
    ∃ e₀, H e₀ < 0 ∧ ∀ V ∈ 𝓝 e₀, ∀ R : ℝ, ∃ q : Ici L × A,
      R < q.1.val ∧ q.2 ∈ V ∧ JoinedIn {z | E z < D} anchor (realize q) := by
  choose q hFar hNeg hPath using fun n : ℕ => hDistant n
  obtain ⟨e₀, σ, hσ, hLim⟩ := CompactSpace.tendsto_subseq (fun n => (q n).2)
  have hLimH : Tendsto (fun n => H (q (σ n)).2) atTop (𝓝 (H e₀)) :=
    hH.continuousAt.tendsto.comp hLim
  have hAt : H e₀ ≤ -η := isClosed_Iic.mem_of_tendsto hLimH
    (Eventually.of_forall fun n => hNeg (σ n))
  refine ⟨e₀, hAt.trans_lt (neg_lt_zero.mpr hη), fun V hV R => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLim.eventually hV)
  obtain ⟨M, hM⟩ := exists_nat_gt R
  let n := max N M
  have hIdx : M ≤ σ n := (le_max_right N M).trans (hσ.id_le n)
  have hR : R < (σ n : ℝ) := hM.trans_le (Nat.cast_le.mpr hIdx)
  exact ⟨q (σ n), hR.trans (hFar (σ n)), hN n (le_max_left N M), hPath (σ n)⟩

end Isomerization
