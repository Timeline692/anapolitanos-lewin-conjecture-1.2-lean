import Isomerization.BufferedTrialShellWitness
import Isomerization.ExteriorAngularExpansion
import Isomerization.HarmonicBufferedExteriorCap

open Set Filter
open scoped Topology Matrix

noncomputable section
namespace Isomerization

/-- A compact family of harmonic Coulomb trial fields sends distant
buffered entrances to a common exterior cylinder after taking a
subsequence. The entry paths and the cylinder lie in one true energy
component, despite the change of trial parameter in the limit. -/
theorem exists_frozen_harmonic_capCylinder_of_distant_entries
    {X K H : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocPathConnectedSpace X]
    [TopologicalSpace K] [FirstCountableTopology K] [CompactSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (realize : K × Spatial → X) {E : X → ℝ} (hE : Continuous E) (D : ℝ)
    (P : K → Spatial → ℝ) (Q : K → Spatial → H) (C β b R₀ : ℝ)
    (hβ : 0 < β) (hMargin : 30 * β < 18 * b)
    (hP : ∀ p, ContDiffOn ℝ 2 (P p) {x | x ≠ 0})
    (hPTrace : ∀ p x, x ≠ 0 → (spatialHessianMatrix (P p) x).trace = 0)
    (hQ : ∀ p, ContDiffOn ℝ 2 (Q p) {x | x ≠ 0})
    (hHom : ∀ p (x : Spatial) (t : ℝ), 0 < t → Q p (t • x) = t ^ (2 : ℕ) • Q p x)
    (hH : ∀ p x, x ≠ 0 → ∑ i, fderiv ℝ (fderiv ℝ (Q p)) x
      (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0)
    (hB : ∀ p (e : UnitSpatialSphere), b ≤ ‖Q p e.val‖ ^ (2 : ℕ))
    (hRealize : ContinuousOn realize {q | R₀ < ‖q.2‖})
    (state : ℕ → K) (entrance : ℕ → X) (entry : ℕ → Spatial)
    (hFar : Tendsto (fun n => ‖entry n‖) atTop atTop)
    (hJoin : ∀ n, JoinedIn {z | E z < D} (entrance n) (realize (state n, entry n))) :
    let J (q : K × Spatial) := bufferedExteriorTrial (P q.1) (exteriorQuadraticDispersionField (Q q.1)) C 0 q.2
    ContinuousOn J {q | R₀ < ‖q.2‖} →
    (∀ q, R₀ < ‖q.2‖ → E (realize q) - D ≤ J q) →
    (∀ p, ∃ (F : UnitSpatialSphere → ℝ) (C₁ : ℝ) (k : ℕ),
      Continuous F ∧ 1 ≤ k ∧ k ≤ 6 ∧
      (k = 6 ∨ ∃ (p₀ : MvPolynomial (Fin 3) ℝ) (n : ℕ), p₀ ≠ 0 ∧ p₀.IsHomogeneous n ∧
        ∀ e : UnitSpatialSphere, F e = p₀.eval (fun i => e.val i)) ∧
      ∀ r, R₀ + 1 ≤ r → ∀ e : UnitSpatialSphere, |r ^ k * J (p, r • e.val) - F e| ≤ C₁ / r) →
    (∀ n, J (state n, entry n) + β / ‖entry n‖ ^ (6 : ℕ) < 0) →
    ∃ a : X, E a < D ∧ ∃ p₀ : K, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (state ∘ σ) atTop (𝓝 p₀) ∧
      (∀ n, JoinedIn {z | E z < D} a (entrance (σ n))) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ T : ℝ, max (R₀ + 1) 1 ≤ T ∧ ∃ V : Set UnitSpatialSphere,
        IsOpen V ∧ IsPathConnected V ∧ ∀ r > T, ∀ e ∈ V,
          J (p₀, r • e.val) ≤ -(δ / r ^ (6 : ℕ)) ∧
          JoinedIn {z | E z < D} a (realize (p₀, r • e.val)) := by
  intro J hJ hUpper hProfiles hEnter
  let s := bufferedExteriorTrialTraceRadius C β b (max R₀ 1)
  let ρ := s + 1
  have hStart : max R₀ 1 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hR₀s : R₀ ≤ s := (le_max_left _ _).trans hStart
  have hsρ : s < ρ := lt_add_one s
  have hR₀ρ : R₀ ≤ ρ := hR₀s.trans hsρ.le
  have hρ : 0 < ρ := zero_lt_one.trans ((le_max_right _ _).trans_lt (hStart.trans_lt hsρ))
  let Z (p : K) := exteriorQuadraticDispersionField (Q p)
  have hZ (p) := contDiffOn_exteriorQuadraticDispersionField (Q p) (hQ p)
  have hScaled (p : K) (x : Spatial) (hx : max R₀ 1 ≤ ‖x‖) : b ≤ ‖x‖ ^ (6 : ℕ) * ‖Z p x‖ ^ 2 := by
    have hr : 0 < ‖x‖ := zero_lt_one.trans_le ((le_max_right R₀ 1).trans hx)
    exact scaled_exteriorQuadraticDispersionField_lower_of_unit_bound (Q p) (hHom p) (hB p)
      (norm_pos_iff.mp hr)
  have hEq (p : K) : (fun y : Spatial => J (p, y) + β / ‖y‖ ^ (6 : ℕ)) =
      bufferedExteriorTrial (P p) (Z p) C β := by
    funext y
    simp only [J, Z, bufferedExteriorTrial_apply, zero_div, add_zero]
  have hF (p : K) :
      ContDiffOn ℝ 2 (fun y : Spatial => J (p, y) + β / ‖y‖ ^ (6 : ℕ)) {y | s < ‖y‖} := by
    rw [hEq]
    refine (contDiffOn_bufferedExteriorTrial (P p) (Z p) C β (hP p) (hZ p)).mono ?_
    exact fun _ hy => norm_pos_iff.mp (zero_lt_one.trans ((le_max_right _ _).trans_lt (hStart.trans_lt hy)))
  have hTrace (p : K) (y : Spatial) (hy : s < ‖y‖) :
      (spatialHessianMatrix (fun x : Spatial => J (p, x) + β / ‖x‖ ^ (6 : ℕ)) y).trace < 0 := by
    rw [hEq]
    exact bufferedExteriorTrial_negative_trace_of_radius_le (P p) (Z p) C β b (max R₀ 1)
      hMargin (hZ p) (fun _ hx₀ => (hP p).contDiffAt (isOpen_ne.mem_nhds hx₀)) (hPTrace p)
      (fun x hx₀ => exteriorQuadraticDispersionField_harmonic (Q p) (hQ p) (hHom p) hx₀ (hH p x hx₀))
      (fun _ hx₀ => exteriorQuadraticDispersionField_euler (Q p) (hQ p) (hHom p) hx₀) (hScaled p) hy.le
  have hOutside (p : K) (h : ℝ) (hh : h < 0) : ∃ R : ℝ, ∀ y, R ≤ ‖y‖ → h ≤ J (p, y) := by
    obtain ⟨F, C₁, k, hFcont, hk₁, _, _, hApprox⟩ := hProfiles p
    obtain ⟨R, hR, hCut⟩ := eventually_ge_of_uniform_scaled_inverse_power_bound
      (fun r (e : UnitSpatialSphere) => J (p, r • e.val)) F hFcont k hk₁ C₁ (R₀ + 1) h hh
      (fun r hr => hApprox r ((le_max_left _ _).trans hr))
    refine ⟨R, fun y hy => ?_⟩
    have hPos : 0 < ‖y‖ := zero_lt_one.trans_le ((le_max_right _ _).trans (hR.trans hy))
    let e : UnitSpatialSphere := ⟨‖y‖⁻¹ • y, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hPos, inv_mul_cancel₀ hPos.ne']⟩
    have hRec : ‖y‖ • e.val = y := smul_inv_smul₀ hPos.ne' y
    simpa only [hRec] using hCut ‖y‖ hy e
  obtain ⟨a, ha, p₀, σ, hσ, hLimit, hComp, hShell⟩ :=
    exists_frozenTrial_shellWitness_of_distant_entries realize J hE s ρ D β hsρ hρ hβ
      (hRealize.mono (fun _ h => hR₀s.trans_lt h)) (hJ.mono (fun _ h => hR₀s.trans_lt h))
      (fun q h => hUpper q (hR₀s.trans_lt h)) hF hTrace hOutside
      state entrance entry hFar hEnter hJoin
  have haD : E a < D := ha.trans_lt (sub_lt_self _ (div_pos hβ (pow_pos hρ _)))
  obtain ⟨F, C₁, k, hFcont, _, hk, hKind, hApprox⟩ := hProfiles p₀
  have hCont : ContinuousOn (fun y => realize (p₀, y)) {y : Spatial | ρ < ‖y‖} :=
    hRealize.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => hR₀ρ.trans_lt h)
  have hHalf : 0 < β / 2 := half_pos hβ
  have hHalfMargin : 30 * (β / 2) < 18 * b := by linarith only [hMargin, hβ]
  have hRadius : R₀ + 1 ≤ ρ + 1 := add_le_add_right hR₀ρ 1
  have hTwice : 2 * (β / 2) = β := by ring
  obtain ⟨δ, hδ, T, hT, V, hV, hConn, hCylinder⟩ :=
    exists_capCylinder_of_harmonicBufferedExteriorTrial (fun y => realize (p₀, y)) hE D a
      (P p₀) (Q p₀) C (β / 2) b ρ hHalf hHalfMargin (hP p₀) (hPTrace p₀) (hQ p₀)
      (hHom p₀) (hH p₀) (hB p₀) hCont (fun y h => hUpper (p₀, y) (hR₀ρ.trans_lt h))
      hFcont C₁ k hk hKind (fun r hr => hApprox r (hRadius.trans hr))
      (fun r hr => by simpa only [J, hTwice] using hShell r ((lt_add_one ρ).trans_le hr))
  exact ⟨a, haD, p₀, σ, hσ, hLimit, hComp, δ, hδ, T, (max_le_max_right _ hRadius).trans hT,
    V, hV, hConn, hCylinder⟩

end Isomerization
