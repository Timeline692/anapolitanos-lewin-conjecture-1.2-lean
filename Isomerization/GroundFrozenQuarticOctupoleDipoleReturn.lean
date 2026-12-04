import Isomerization.GroundCompressedLowerMomentCancellation
import Isomerization.GroundFixedLeadingUniformUpper
import Isomerization.GroundLeftBasisCoulombCompression
import Isomerization.GroundMixedOctupoleDipoleEqualAngularReturn
import Isomerization.GroundNeutralFrozenLabFrameReturn

open MeasureTheory Metric Set
open scoped BigOperators Matrix Kronecker

noncomputable section
namespace Isomerization

open SpatialSO3

local notation "Frames" => SpatialSO3 × SpatialSO3

open private rotateConfiguration_one rotateClosedForm_one
  from Isomerization.GroundMixedOctupoleQuadrupoleConnectivity in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 14000000 in
/-- A normalized negative quartic trial in the twice-compressed cap family
reaches the prescribed octupole–dipole reference in the strict true-energy sublevel. -/
theorem joinedIn_groundFrozenQuartic_octupoleDipoleReference
    [MeasurableSpace SpatialSO3] [BorelSpace SpatialSO3]
    (haar : Measure SpatialSO3) [IsFiniteMeasure haar] [haar.IsMulLeftInvariant] [haar.IsOpenPosMeasure]
    {n : ℕ} {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    [DecidableEq i] [DecidableEq j] [DecidableEq k]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z : ∀ d, Configuration (nuclearFragment m ν d)) {L₀ L : ℝ} :
    let S := electronicRegionIndices (some ∘ σ) false
    let m₁ := nuclearFragment m ν false
    let m₂ := nuclearFragment m ν true
    ∀ (hN₁ : S.card = m₁.electrons) (hN₂ : n - S.card = m₂.electrons)
      (_ : 0 < S.card) (_ : 0 < n - S.card)
      (u : i → sobolevGraphClosure S.card) (v : j → sobolevGraphClosure (n - S.card))
      (uK : k → sobolevGraphClosure S.card) (W : Matrix i k ℂ),
      (∀ l, IsClosedFragmentGroundMinimizer m₁ (Z false) _ (u l)) →
      (∀ l, IsClosedFragmentGroundMinimizer m₂ (Z true) _ (v l)) →
      (∀ l, IsClosedFragmentGroundMinimizer m₁ (Z false) _ (uK l)) →
      Wᴴ * W = 1 → (∀ l, uK l = ∑ b, W b l • u b) →
      (∀ l, bodyFrameDipoleCartesianGroundMatrix m ν false (Z false) (LinearIsometryEquiv.refl ℝ Spatial)
        u l * W = 0) →
      (∀ l, Wᴴ * compressedFragmentQuadrupoleCoordinates (bodyFrameChargeQuadrupole m ν false (Z false))
        u l * W = 0) →
      ∀ (ρ : GroundCoefficientMixture i) (τ : GroundCoefficientMixture j),
        (∀ μ : GroundCoefficientMixture i,
          (∀ e ∈ complexNullCone, ∀ d < 3, μ.axialMoment m ν false (Z false) u e d = 0) →
          ∃ e ∈ complexNullCone, μ.axialMoment m ν false (Z false) u e 3 ≠ 0) →
        (∀ μ : GroundCoefficientMixture j,
          (∀ e ∈ complexNullCone, ∀ d < 1, μ.axialMoment m ν true (Z true) v e d = 0) →
          ∃ e ∈ complexNullCone, μ.axialMoment m ν true (Z true) v e 1 ≠ 0) →
        (∀ e ∈ complexNullCone, ∀ d < 3, ρ.axialMoment m ν false (Z false) u e d = 0) →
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
                (ψ : EuclideanSpace ℂ (k × j)), ‖ψ‖ = 1 →
                (bodyFrameMultipoleMatrixCoefficient m ν (Z false) (Z true) S
                  (fun l : k × j => uK l.1) (fun l : k × j => v l.2)
                  (fun l => ψ l) (fun l => ψ l) e₀.val 4).re < 0 →
                (∀ r > T, JoinedIn {Q | groundEnergy m Q < E} a (Y (r • e₀.val))) →
                let P := mixedProductBodyFrameCoefficient m ν (Z false) (Z true) S u v
                  (fun s l => ρ.coefficient s l) (fun s l => τ.coefficient s l) ρ.weight τ.weight 4 lab
                ∀ (C₂ : ℝ) (pRef : Frames) (rRef : Ici L), 1 ≤ rRef.val → P pRef < 0 →
                  P pRef + C₂ / rRef.val < 0 →
                  (∀ r : Ici L, 1 ≤ r.val → ∀ p,
                    r.val ^ (5 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E) ≤ P p + C₂ / r.val) →
                  JoinedIn {Q | groundEnergy m Q < E} a (F (rRef, (lab, pRef))) := by
  intro S m₁ m₂ hN₁ hN₂ hn₁ hn₂ u v uK W hu hv huK hW hFamily hDipole hQuadrupole ρ τ hMax₃ hMax₁ hLow
    u₀ v₀ E C r₀ hC hExpansion Y hShape F hF hLayout a T e₀ lab ψ hψ hNeg hAnchor
    P C₂ pRef rRef hrRef hRefNeg hEnd hRefUpper
  have hu₀ (l : i × j) : IsClosedFragmentGroundMinimizer m₁ (Z false) _ (u₀ l) := hu l.1
  have hv₀ (l : i × j) : IsClosedFragmentGroundMinimizer m₂ (Z true) _ (v₀ l) := hv l.2
  let ψA : EuclideanSpace ℂ (i × j) := WithLp.toLp 2 ((W ⊗ₖ (1 : Matrix j j ℂ)) *ᵥ (fun l => ψ l))
  have hψA : ‖ψA‖ = 1 := (norm_toLp_leftKronecker_mulVec W hW (fun l => ψ l)).trans hψ
  let comp (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (d : Fin 6) :=
    (bodyFrameMultipoleMatrixCoefficient m ν (rotateConfiguration m₁ A (Z false))
      (rotateConfiguration m₂ B (Z true)) S
      (fun l : k × j => rotateClosedForm S.card A (uK l.1))
      (fun l : k × j => rotateClosedForm (n - S.card) B (v l.2))
      (fun l => ψ l) (fun l => ψ l) e d).re
  let ambient (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (d : Fin 6) :=
    (bodyFrameMultipoleMatrixCoefficient m ν (rotateConfiguration m₁ A (Z false))
      (rotateConfiguration m₂ B (Z true)) S
      (fun l => rotateClosedForm S.card A (u₀ l))
      (fun l => rotateClosedForm (n - S.card) B (v₀ l))
      (fun l => ψA l) (fun l => ψA l) e d).re
  have hCoeff (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : Spatial) (he : ‖e‖ = 1) (d : Fin 6) :
      comp A B e d = ambient A B e d :=
    bodyFrameMultipoleMatrixCoefficient_real_eq_of_left_basisCombination
      m ν (Z false) (Z true) S A B u uK v W hFamily hn₁ hn₂ hN₁.le hN₂.le hu huK hv (fun l => ψ l) d e he
  have hVanishing (A B : Spatial ≃ₗᵢ[ℝ] Spatial) (e : {e : Spatial // ‖e‖ = 1})
      (d : Fin 4) (hd : d < 2) : ambient A B e.val d.succ.succ = 0 := by
    have hLt : d.val < 2 := hd
    have hDegree : (d.succ.succ : Fin 6).val ≤ 3 := by
      change d.val + 1 + 1 ≤ 3
      omega
    have hZero : comp A B e.val d.succ.succ = 0 :=
      bodyFrameMultipoleMatrixCoefficient_real_eq_zero_of_low_left_axial_matrices
        m ν (Z false) (Z true) S A B uK v hn₁ hn₂ hN₁.le hN₂ huK hv d.succ.succ (fun l => ψ l) e.val e.property
        (fun x hx l hl => bodyFrameComplexAxialGroundMatrix_below_three_eq_zero_of_lower_compressions
          m ν false (Z false) u uK W hn₁ hN₁ hu huK hFamily hDipole hQuadrupole
          (LinearIsometryEquiv.refl ℝ Spatial) x hx l (hl.trans_le hDegree))
    exact (hCoeff A B e.val e.property d.succ.succ).symm.trans hZero
  let H (p : Frames) := comp p.1.toIsometry p.2.toIsometry lab.val 4
  obtain ⟨A, hA⟩ := axis_surjective e₀ lab
  have hLab : A.toIsometry e₀.val = lab.val := congrArg Subtype.val hA
  have hStart : H (A, A) < 0 := by
    have hCov := bodyFrameMultipoleMatrixCoefficient_commonRotation m ν (Z false) (Z true) S
      1 1 A.toIsometry (fun l : k × j => uK l.1) (fun l : k × j => v l.2)
      (fun l => ψ l) (fun l => ψ l) e₀.val 4
    simp only [mul_one, hLab, rotateConfiguration_one, rotateClosedForm_one] at hCov
    exact (congrArg Complex.re hCov).trans_lt hNeg
  have hNonzero : (fun l => ψ l) ≠ 0 := by
    intro h
    have hZero : ψ = 0 := (WithLp.equiv 2 _).injective h
    exact zero_ne_one (by simpa only [hZero, norm_zero] using hψ)
  obtain ⟨hH, hP, p, hLeft, hRight⟩ := exists_joinedIn_groundMixedOctupoleDipoleReference_of_maximal_orders
    haar m ν (Z false) (Z true) S uK v u W (fun l => ψ l) hNonzero ρ τ lab hn₁ hn₂ hN₁ hN₂
      huK hv hu hW hFamily hDipole hQuadrupole hMax₃ hMax₁ hLow (A, A) pRef hStart hRefNeg
  obtain ⟨C₁, _, hUpper⟩ := exists_fixed_groundProduct_leading_upper_rigid_uniform m ν σ Z C r₀
    hN₁ hN₂ hn₁ hn₂ hC u₀ v₀ hu₀ hv₀ hExpansion
  have hBound₁ (r : Ici L) (hr : r₀ ≤ r.val) (_ : 1 ≤ r.val) (p : Frames) :
      r.val ^ (5 : ℕ) * (groundEnergy m (F (r, (lab, p))) - E) ≤ H p + C₁ / r.val := by
    let c := twoClusterCentre lab r.val
    let e : {e : Spatial // ‖e‖ = 1} := ⟨lab.val, mem_sphere_zero_iff_norm.mp lab.property⟩
    have hc : c true - c false = r.val • e.val := by simp [c, twoClusterCentre, e]
    have h := hUpper ψA hψA (2 : Fin 4) hVanishing
      p.1.toIsometry p.2.toIsometry e (F (r, (lab, p))) c r.val hr hc
      (hLayout (r, (lab, p)) false) (hLayout (r, (lab, p)) true)
    change _ ≤ ambient p.1.toIsometry p.2.toIsometry lab.val 4 + C₁ / r.val at h
    rw [← hCoeff p.1.toIsometry p.2.toIsometry lab.val e.property 4] at h
    exact h
  exact joinedIn_groundFrozenReference_of_labFrameArcs m ν Z Y hShape F hF hLayout
    E C₁ C₂ T r₀ 5 5 a e₀ lab A hA pRef hH hP hLeft hRight
    hAnchor hBound₁ hRefUpper rRef hrRef hEnd

end Isomerization
