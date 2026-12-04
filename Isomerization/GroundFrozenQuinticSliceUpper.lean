import Isomerization.AssignmentNeutralUniformSixth
import Isomerization.RigidTwoClusterLayout

open Set

noncomputable section
namespace Isomerization

/-- The physical normalized sixth-order bound, on the frozen-frame
slice of the actual labelled rigid charts. -/
theorem AssignmentNeutralExpansionBound.groundEnergy_directionalLayout_frozen_sixth_upper
    {n : ℕ} {ι : Type*} [Fintype ι]
    {m : Molecule} {ν : Fin m.nuclei → Bool} {σ : Fin n → Bool}
    {Z₁ : Configuration (nuclearFragment m ν false)} {Z₂ : Configuration (nuclearFragment m ν true)}
    {h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons}
    {h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons}
    {u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card}
    {v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card)}
    {D : (Bool → Spatial) → {e : Spatial // ‖e‖ = 1} → PiLp 2 (fun _ : ι => ℂ) → ℂ}
    {C r₀ : ℝ} (hBound : AssignmentNeutralExpansionBound m ν σ Z₁ Z₂ u v D (fun Y _ _ => groundEnergy m Y) C r₀)
    (hD : AssignmentNeutralDispersionModel m ν σ Z₁ Z₂ h₁ h₂ u v D)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (z : PiLp 2 (fun _ : ι => ℂ)) (hz : ‖z‖ = 1)
    (Q : ∀ a, Configuration (nuclearFragment m ν a)) {L : ℝ} (hL : r₀ ≤ L)
    (Y : Ici L × (UnitSpatialSphere × (SpatialSO3 × SpatialSO3)) → Configuration m)
    (hLayout : ∀ p a, nuclearFragmentConfiguration m (Y p) ν a =
      translate (nuclearFragment m ν a) (twoClusterCentre p.2.1 p.1.val a)
        (rotateConfiguration (nuclearFragment m ν a) (twoClusterRotation p.2.2 a).toIsometry (Q a)))
    (U : SpatialSO3 × SpatialSO3)
    (hZ₁ : rotateConfiguration (nuclearFragment m ν false) U.1.toIsometry (Q false) = Z₁)
    (hZ₂ : rotateConfiguration (nuclearFragment m ν true) U.2.toIsometry (Q true) = Z₂) :
    let S := electronicRegionIndices (some ∘ σ) false
    let direction (e : UnitSpatialSphere) : {x : Spatial // ‖x‖ = 1} :=
      ⟨e.val, by simpa only [Metric.mem_sphere, dist_zero_right] using e.property⟩
    let a (e : UnitSpatialSphere) := neutralRayleighCoefficient m ν Z₁ Z₂ S u v e.val z
      (D (fun _ => 0) (direction e) z)
    let E₀ := fullProductGroundEnergy (nuclearFragment m ν false) Z₁
      (nuclearFragment m ν true) Z₂ S
    (∀ e k, k < 3 → a e k = 0) → ∀ r : Ici L, ∀ e : UnitSpatialSphere,
      r.val ^ 6 * (groundEnergy m (Y (r, (e, U))) - E₀) ≤ a e 3 + C / r.val := by
  intro S direction a E₀ hZero r e
  let c := twoClusterCentre e r.val
  have hSep : c true - c false = r.val • (direction e).val := by
    simp only [c, direction, twoClusterCentre, if_true, Bool.false_eq_true, if_false, sub_zero]
  have hY₁ := hLayout (r, (e, U)) false
  have hY₂ := hLayout (r, (e, U)) true
  simp only [twoClusterRotation, Bool.false_eq_true, if_false, hZ₁] at hY₁
  simp only [twoClusterRotation, if_true, hZ₂] at hY₂
  exact hBound.fixed_unit_rayleigh_upper_scaled_sixth_uniform_centers hD hn₁ hn₂ hu hv
    (direction e) z hz (hZero e) (Y (r, (e, U))) c r.val (hL.trans r.property) hSep hY₁ hY₂

end Isomerization
