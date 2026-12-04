import Isomerization.GroundFixedLeadingUniformUpper
import Isomerization.GroundMixedCubicProductConnectivity
import Isomerization.GroundMixedLowerMomentReferenceEntry
import Isomerization.GroundNeutralFrozenLabFrameReturn

open MeasureTheory Metric Set

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 12500000 in
/-- A negative quadratic trial in the frozen cap reaches a prescribed
cubic quadrupole–dipole reference through the strict true-energy sublevel. -/
theorem joinedIn_groundFrozenDipole_quadrupoleDipoleReference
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
      ∀ (ρ : GroundCoefficientMixture i) (τ : GroundCoefficientMixture j),
        (∀ e ∈ complexNullCone, ∀ d < 2, ρ.axialMoment m ν false (Z false) u e d = 0) →
        (∃ e ∈ complexNullCone, ρ.axialMoment m ν false (Z false) u e 2 ≠ 0) →
        (∃ e ∈ complexNullCone, τ.axialMoment m ν true (Z true) v e 1 ≠ 0) →
        let u₀ (p : i × j) := u p.1
        let v₀ (p : i × j) := v p.2
        let E := fullProductGroundEnergy m₁ (Z false) m₂ (Z true) S
        ∀ (C r₀ : ℝ), 0 ≤ C →
          (∀ A B : Spatial ≃ₗᵢ[ℝ] Spatial,
            let ZA := rotateConfiguration m₁ A (Z false)
            let ZB := rotateConfiguration m₂ B (Z true)
            let uA (p : i × j) := rotateClosedForm S.card A (u₀ p)
            let vB (p : i × j) := rotateClosedForm (n - S.card) B (v₀ p)
            ∃ D, AssignmentNeutralDispersionModel m ν σ ZA ZB hN₁.le hN₂.le uA vB D ∧
              AssignmentNeutralExpansionBound m ν σ ZA ZB uA vB D (fun Q _ _ => groundEnergy m Q) C r₀) →
          ∀ (Y : Spatial → Configuration m),
            (∀ y, L₀ < ‖y‖ → ∀ d, nuclearFragmentConfiguration m (Y y) ν d =
              translate (nuclearFragment m ν d) (twoClusterRelativeCentre y d) (Z d)) →
            ∀ (F : Ici L × (UnitSpatialSphere × Frames) → Configuration m), Continuous F →
              (∀ p d, nuclearFragmentConfiguration m (F p) ν d =
                translate (nuclearFragment m ν d) (twoClusterCentre p.2.1 p.1.val d)
                  (rotateConfiguration (nuclearFragment m ν d)
                    (twoClusterRotation p.2.2 d).toIsometry (Z d))) →
              ∀ (a : Configuration m) (T : ℝ) (e₀ lab : UnitSpatialSphere)
                (ψ : EuclideanSpace ℂ (i × j)), ‖ψ‖ = 1 →
                (bodyFrameMultipoleMatrixCoefficient m ν (Z false) (Z true) S u₀ v₀
                  (fun l => ψ l) (fun l => ψ l) e₀.val 2).re < 0 →
                (∀ r > T, JoinedIn {Q | groundEnergy m Q < E} a (Y (r • e₀.val))) →
                let P := mixedProductBodyFrameCoefficient m ν (Z false) (Z true) S u v
                  (fun k l => ρ.coefficient k l) (fun k l => τ.coefficient k l) ρ.weight τ.weight 3 lab
                ∀ (C₂ : ℝ) (pRef : Frames) (rRef : Ici L), 1 ≤ rRef.val → P pRef < 0 →
                  P pRef + C₂ / rRef.val < 0 →
                  (∀ r : Ici L, 1 ≤ r.val → ∀ p,
                    r.val ^ (4 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E) ≤ P p + C₂ / r.val) →
                  JoinedIn {Q | groundEnergy m Q < E} a (F (rRef, (lab, pRef))) := by
  intro S m₁ m₂ hN₁ hN₂ hn₁ hn₂ u v hu hv ρ τ hLow hLead₁ hLead₂ u₀ v₀ E C r₀ hC hExpansion
    Y hShape F hF hLayout a T e₀ lab ψ hψ hNeg hAnchor P C₂ pRef rRef hrRef hRefNeg hEnd hRefUpper
  have hu₀ (l : i × j) : IsClosedFragmentGroundMinimizer m₁ (Z false) _ (u₀ l) := hu l.1
  have hv₀ (l : i × j) : IsClosedFragmentGroundMinimizer m₂ (Z true) _ (v₀ l) := hv l.2
  let H (p : Frames) := (bodyFrameMultipoleMatrixCoefficient m ν
    (rotateConfiguration m₁ p.1.toIsometry (Z false)) (rotateConfiguration m₂ p.2.toIsometry (Z true)) S
    (fun l => rotateClosedForm S.card p.1.toIsometry (u₀ l))
    (fun l => rotateClosedForm (n - S.card) p.2.toIsometry (v₀ l))
    (fun l => ψ l) (fun l => ψ l) lab.val 2).re
  have hH := (bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground
    m ν (Z false) (Z true) S u₀ v₀ (fun l => ψ l) (fun l => ψ l) lab.val
    hn₁ hn₂ hN₁ hN₂ hu₀ hv₀).continuous_f
  have hLow₂ (e : Fin 3 → ℂ) (_ : e ∈ complexNullCone) (d : ℕ) (hd : d < 1) :
      τ.axialMoment m ν true (Z true) v e d = 0 := by
    obtain rfl : d = 0 := by omega
    exact bodyFrameComplexAxialMixedMoment_zero_of_neutral m ν true (Z true) (LinearIsometryEquiv.refl ℝ Spatial)
      v τ.weight (fun k l => τ.coefficient k l) e hN₂
  obtain ⟨hP, hConnected⟩ := mixedProductGroundCubic_quadrupoleDipole_of_axial
    m ν (Z false) (Z true) S u v (fun k l => ρ.coefficient k l) (fun k l => τ.coefficient k l)
    ρ.weight τ.weight lab hn₁ hn₂ hN₁ hN₂ hu hv
    (fun e he => hLow e he 1 (by decide)) hLead₁ hLead₂
  obtain ⟨A, hA⟩ := axis_surjective e₀ lab
  have hLab : A.toIsometry e₀.val = lab.val := congrArg Subtype.val hA
  have hStart : H (A, A) < 0 := by
    have hCov := bodyFrameMultipoleMatrixCoefficient_commonRotation m ν (Z false) (Z true) S
      1 1 A.toIsometry u₀ v₀ (fun l => ψ l) (fun l => ψ l) e₀.val 2
    simp only [mul_one, hLab, rotateConfiguration_one, rotateClosedForm_one] at hCov
    exact (congrArg Complex.re hCov).trans_lt hNeg
  obtain ⟨p, hLeft, hCross⟩ := exists_joinedIn_lowerGroundMoment_negative_mixedProductReference
    haar m ν (Z false) (Z true) S u v (fun k l => ρ.coefficient k l) (fun k l => τ.coefficient k l)
    ρ.weight τ.weight lab u₀ v₀ (fun l => ψ l) (fun l => ψ l) hn₁ hn₂ hN₁ hN₂ hu hv hu₀ hv₀
    2 (Or.inl rfl) (p := 2) (q := 1) (by decide) (by decide) 1 (by decide) (by decide) (by decide)
    hLow hLow₂ hLead₁ hLead₂ (A, A) hStart
  have hRight := hConnected.joinedIn p hCross pRef hRefNeg
  obtain ⟨C₁, _, hUpper⟩ := exists_fixed_groundProduct_leading_upper_rigid_uniform m ν σ Z C r₀
    hN₁ hN₂ hn₁ hn₂ hC u₀ v₀ hu₀ hv₀ hExpansion
  have hBound₁ (r : Ici L) (hr : r₀ ≤ r.val) (_ : 1 ≤ r.val) (p : Frames) :
      r.val ^ (3 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E) ≤ H p + C₁ / r.val := by
    let c := twoClusterCentre lab r.val
    let e : {e : Spatial // ‖e‖ = 1} := ⟨lab.val, mem_sphere_zero_iff_norm.mp lab.property⟩
    have hc : c true - c false = r.val • e.val := by simp [c, twoClusterCentre, e]
    exact hUpper ψ hψ (0 : Fin 4) (fun _ _ _ k hk => (Fin.not_lt_zero k hk).elim)
      p.1.toIsometry p.2.toIsometry e (F (r, (lab, p))) c r.val hr hc
      (hLayout (r, (lab, p)) false) (hLayout (r, (lab, p)) true)
  exact joinedIn_groundFrozenReference_of_labFrameArcs m ν Z Y hShape F hF hLayout
    E C₁ C₂ T r₀ 3 4 a e₀ lab A hA pRef hH hP hLeft hRight
    hAnchor hBound₁ hRefUpper rRef hrRef hEnd

end Isomerization
