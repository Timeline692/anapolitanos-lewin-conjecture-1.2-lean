import Isomerization.GroundFixedLeadingUniformUpper
import Isomerization.GroundMixedLowerMomentReferenceEntry
import Isomerization.GroundNeutralFrozenLabFrameReturn
import Isomerization.GroundMixedOctupoleQuadrupoleConnectivity

open MeasureTheory Metric Set

noncomputable section
set_option warningAsError true
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 13500 in
set_option maxHeartbeats 15000000 in
/-- Lift a lower quadratic or cubic entrance to a prescribed higher-order
mixed product reference, using the same selected rigid expansion along
both physical angular arcs. -/
theorem joinedIn_groundFrozenLower_mixedProductReference
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (haar : Measure SpatialSO3) [IsFiniteMeasure haar] [haar.IsMulLeftInvariant] [haar.IsOpenPosMeasure]
    {n : ℕ} {i j : Type*} [Fintype i] [Fintype j]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z : ∀ d, Configuration (nuclearFragment m ν d)) {L₀ L : ℝ} :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (hN₁ : S.card = m₁.electrons) (hN₂ : n - S.card = m₂.electrons)
      (_ : 0 < S.card) (_ : 0 < n - S.card)
      (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card)),
      (∀ l, IsClosedFragmentGroundMinimizer m₁ (Z false) _ (u l)) →
      (∀ l, IsClosedFragmentGroundMinimizer m₂ (Z true) _ (v l)) →
      ∀ (ρ : GroundCoefficientMixture i) (τ : GroundCoefficientMixture j)
        (p q : ℕ) (_ : 1 ≤ p) (_ : 1 ≤ q) (kRef : Fin 4) (_ : kRef.val < 3) (_ : p + q = kRef.val + 2),
        (∀ e ∈ complexNullCone, ∀ d < p, ρ.axialMoment m ν false (Z false) u e d = 0) →
        (∀ e ∈ complexNullCone, ∀ d < q, τ.axialMoment m ν true (Z true) v e d = 0) →
        (∃ e ∈ complexNullCone, ρ.axialMoment m ν false (Z false) u e p ≠ 0) →
        (∃ e ∈ complexNullCone, τ.axialMoment m ν true (Z true) v e q ≠ 0) →
        let u₀ (l : i × j) := u l.1
        let v₀ (l : i × j) := v l.2
        let E := fullProductGroundEnergy m₁ (Z false) m₂ (Z true) S
        ∀ (C r₀ : ℝ), 0 ≤ C →
          (∀ A B : Spatial ≃ₗᵢ[ℝ] Spatial,
            let ZA := rotateConfiguration m₁ A (Z false)
            let ZB := rotateConfiguration m₂ B (Z true)
            let uA (l : i × j) := rotateClosedForm S.card A (u₀ l)
            let vB (l : i × j) := rotateClosedForm (n - S.card) B (v₀ l)
            ∃ D, AssignmentNeutralDispersionModel m ν σ ZA ZB hN₁.le hN₂.le uA vB D ∧
              AssignmentNeutralExpansionBound m ν σ ZA ZB uA vB D (fun Q _ _ => groundEnergy m Q) C r₀) →
          ∀ (Y : Spatial → Configuration m),
            (∀ y, L₀ < ‖y‖ → ∀ d, nuclearFragmentConfiguration m (Y y) ν d =
              translate (nuclearFragment m ν d) (twoClusterRelativeCentre y d) (Z d)) →
            ∀ (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m), Continuous F →
              (∀ f d, nuclearFragmentConfiguration m (F f) ν d =
                translate (nuclearFragment m ν d) (twoClusterCentre f.2.1 f.1.val d)
                  (rotateConfiguration (nuclearFragment m ν d) (twoClusterRotation f.2.2 d).toIsometry (Z d))) →
              ∀ (a : Configuration m) (T : ℝ) (e₀ lab : UnitSpatialSphere)
                (k : Fin 4) (_ : k.val < 2) (_ : k < kRef)
                (ψ : EuclideanSpace ℂ (i × j)), ‖ψ‖ = 1 →
                (bodyFrameMultipoleMatrixCoefficient m ν (Z false) (Z true) S u₀ v₀
                  (fun l => ψ l) (fun l => ψ l) e₀.val k.succ.succ).re < 0 →
                (∀ r > T, JoinedIn {Q | groundEnergy m Q < E} a (Y (r • e₀.val))) →
                let H (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (d : Fin 6) :=
                  (bodyFrameMultipoleMatrixCoefficient m ν
                    (rotateConfiguration m₁ A (Z false)) (rotateConfiguration m₂ B (Z true)) S
                    (fun l => rotateClosedForm S.card A (u₀ l))
                    (fun l => rotateClosedForm (n - S.card) B (v₀ l))
                    (fun l => ψ l) (fun l => ψ l) e d).re
                (∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {e : Spatial // ‖e‖ = 1}) (d : Fin 4),
                  d < k → H A B e.val d.succ.succ = 0) →
                let P := mixedProductBodyFrameCoefficient m ν (Z false) (Z true) S u v
                  (fun s l => ρ.coefficient s l) (fun s l => τ.coefficient s l) ρ.weight τ.weight kRef.succ.succ lab
                IsPathConnected {U | P U < 0} →
                ∀ (C₂ : ℝ) (pRef : Frames) (rRef : Ici L), 1 ≤ rRef.val → P pRef < 0 →
                  P pRef + C₂ / rRef.val < 0 →
                  (∀ r : Ici L, 1 ≤ r.val → ∀ U,
                    r.val ^ (kRef.val + 3) * (groundEnergy m (F (r, (lab, U))) - E) ≤ P U + C₂ / r.val) →
                  JoinedIn {Q | groundEnergy m Q < E} a (F (rRef, (lab, pRef))) := by
  intro S m₁ m₂ hN₁ hN₂ hn₁ hn₂ u v hu hv ρ τ p q hp hq kRef hRefDegree hpq
    hLow₁ hLow₂ hLead₁ hLead₂ u₀ v₀ E C r₀ hC hExpansion Y hShape F hF hLayout
    a T e₀ lab k hk hlt ψ hψ hNeg hAnchor H hVanishing P hConnected C₂ pRef rRef hrRef hRefNeg hEnd hRefUpper
  have hu₀ (l : i × j) : IsClosedFragmentGroundMinimizer m₁ (Z false) _ (u₀ l) := hu l.1
  have hv₀ (l : i × j) : IsClosedFragmentGroundMinimizer m₂ (Z true) _ (v₀ l) := hv l.2
  let G (U : Frames) := H U.1.toIsometry U.2.toIsometry lab.val k.succ.succ
  have hDegree : k.succ.succ = 2 ∨ k.succ.succ = 3 := by
    have hCase : k.val = 0 ∨ k.val = 1 := by omega
    rcases hCase with h | h
    · exact Or.inl (Fin.ext (show k.val + 1 + 1 = 2 by omega))
    · exact Or.inr (Fin.ext (show k.val + 1 + 1 = 3 by omega))
  have he : ‖lab.val‖ = 1 := mem_sphere_zero_iff_norm.mp lab.property
  have hG : Continuous G := by
    dsimp only [G, H]
    rcases hDegree with h | h
    · rw [h]
      exact (bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground m ν (Z false)
        (Z true) S u₀ v₀ (fun l => ψ l) (fun l => ψ l) lab.val hn₁ hn₂ hN₁ hN₂ hu₀ hv₀).continuous_f
    · rw [h]
      exact (bodyFrameMultipoleMatrixCoefficient_third_flowEigenfunction_of_ground m ν (Z false)
        (Z true) S u₀ v₀ (fun l => ψ l) (fun l => ψ l) lab.val he hn₁ hn₂ hN₁ hN₂ hu₀ hv₀).continuous_f
  have hP : Continuous P :=
    (mixedProductGroundCoefficient_flowEigenfunction_of_axial m ν (Z false) (Z true) S u v
      (fun s l => ρ.coefficient s l) (fun s l => τ.coefficient s l) ρ.weight τ.weight lab
      hn₁ hn₂ hN₁ hN₂ hu hv hp hq kRef hRefDegree hpq hLow₁ hLow₂).continuous_f
  obtain ⟨A, hA⟩ := axis_surjective e₀ lab
  have hLab : A.toIsometry e₀.val = lab.val := congrArg Subtype.val hA
  have hStart : G (A, A) < 0 := by
    have hCov := bodyFrameMultipoleMatrixCoefficient_commonRotation m ν (Z false) (Z true) S
      1 1 A.toIsometry u₀ v₀ (fun l => ψ l) (fun l => ψ l) e₀.val k.succ.succ
    simp only [mul_one, hLab, rotateConfiguration_one, rotateClosedForm_one] at hCov
    exact (congrArg Complex.re hCov).trans_lt hNeg
  have hLower : k.succ.succ.val < p + q := by
    change k.val + 1 + 1 < p + q
    have hlt' : k.val < kRef.val := hlt
    omega
  obtain ⟨U, hLeft, hCross⟩ := exists_joinedIn_lowerGroundMoment_negative_mixedProductReference
    haar m ν (Z false) (Z true) S u v (fun s l => ρ.coefficient s l) (fun s l => τ.coefficient s l)
    ρ.weight τ.weight lab u₀ v₀ (fun l => ψ l) (fun l => ψ l) hn₁ hn₂ hN₁ hN₂ hu hv hu₀ hv₀
    k.succ.succ hDegree hp hq kRef hRefDegree hpq hLower hLow₁ hLow₂ hLead₁ hLead₂ (A, A) hStart
  have hRight := hConnected.joinedIn U hCross pRef hRefNeg
  obtain ⟨C₁, _, hUpper⟩ := exists_fixed_groundProduct_leading_upper_rigid_uniform m ν σ Z C r₀
    hN₁ hN₂ hn₁ hn₂ hC u₀ v₀ hu₀ hv₀ hExpansion
  have hBound₁ (r : Ici L) (hr : r₀ ≤ r.val) (_ : 1 ≤ r.val) (U : Frames) :
      r.val ^ (k.val + 3) * (groundEnergy m (F (r, (lab, U))) - E) ≤ G U + C₁ / r.val := by
    let c := twoClusterCentre lab r.val
    let e : {e : Spatial // ‖e‖ = 1} := ⟨lab.val, he⟩
    have hc : c true - c false = r.val • e.val := by simp [c, twoClusterCentre, e]
    exact hUpper ψ hψ k hVanishing U.1.toIsometry U.2.toIsometry e (F (r, (lab, U))) c r.val hr hc
      (hLayout (r, (lab, U)) false) (hLayout (r, (lab, U)) true)
  exact joinedIn_groundFrozenReference_of_labFrameArcs m ν Z Y hShape F hF hLayout
    E C₁ C₂ T r₀ (k.val + 3) (kRef.val + 3) a e₀ lab A hA pRef hG hP hLeft hRight
    hAnchor hBound₁ hRefUpper rRef hrRef hEnd

end Isomerization
