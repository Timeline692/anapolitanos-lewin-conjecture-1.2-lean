import Isomerization.GroundExteriorCoulombHarmonic
import Isomerization.GroundNeutralAngularExpansion

noncomputable section
namespace Isomerization

/-- The leading profile of the actual rotated neutral trial is either
sixth order or a nonzero homogeneous real polynomial on the unit sphere.
The only separate angular continuity input is the real dispersion term. -/
theorem exists_rotatedNeutralRayleigh_homogeneous_profile
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (z : PiLp 2 (fun _ : ι => ℂ)) (dispersion : UnitSpatialSphere → ℂ) (C : ℝ)
    (hDisp : Continuous (fun e => (dispersion e).re)) :
    let Z₁' := rotateConfiguration (nuclearFragment m ν false) U₁ Z₁
    let Z₂' := rotateConfiguration (nuclearFragment m ν true) U₂ Z₂
    let u' (i : ι) := rotateClosedForm S.card U₁ (u i)
    let v' (i : ι) := rotateClosedForm (n - S.card) U₂ (v i)
    let J (r : ℝ) (e : UnitSpatialSphere) :=
      assignmentNeutralRayleighValue m ν Z₁' Z₂' S u' v' e.val r (fun _ => dispersion e) z + C * r⁻¹ ^ 7
    ∃ (F : UnitSpatialSphere → ℝ) (B : ℝ) (k : ℕ), Continuous F ∧ 1 ≤ k ∧ k ≤ 6 ∧
      (k = 6 ∨ ∃ (p : MvPolynomial (Fin 3) ℝ) (d : ℕ), p ≠ 0 ∧ p.IsHomogeneous d ∧
        ∀ e : UnitSpatialSphere, F e = p.eval (fun i => e.val i)) ∧
      ∀ r, 1 ≤ r → ∀ e, |r ^ k * J r e - F e| ≤ B / r := by
  intro Z₁' Z₂' u' v' J
  let A (j : Fin 4) (e : UnitSpatialSphere) :=
    neutralRayleighCoefficient m ν Z₁' Z₂' S u' v' e.val z (dispersion e) j
  let poly (j : Fin 4) :=
    bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S U₁ U₂ u v
      (fun i => z i) (fun i => z i) j.succ.succ
  have hEval (j : Fin 4) (e : UnitSpatialSphere) :
      A j e = (poly j).eval (fun i => e.val i) - if j = 3 then (dispersion e).re else 0 := by
    have h := bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S U₁ U₂ u v
      (fun i => z i) (fun i => z i) hn₁ hn₂ h₁ h₂ hu hv j.succ.succ e.val
      (mem_sphere_zero_iff_norm.mp e.property)
    simp only [bodyFrameGroundCoulombDirection] at h
    change (bodyFrameMultipoleMatrixCoefficient m ν Z₁' Z₂' S u' v'
      (fun i => z i) (fun i => z i) e.val j.succ.succ).re - (if j = 3 then (dispersion e).re else 0) =
        (poly j).eval (fun i => e.val i) - (if j = 3 then (dispersion e).re else 0)
    rw [h]
  have hA (j : Fin 4) : Continuous (A j) := by
    have hP : Continuous (fun e : UnitSpatialSphere => (poly j).eval (fun i => e.val i)) :=
      (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S U₁ U₂ u v
        (fun i => z i) (fun i => z i) j.succ.succ).continuous.comp continuous_subtype_val
    rw [funext (hEval j)]
    refine hP.sub ?_
    by_cases hj : j = 3
    · simpa only [hj, if_true] using hDisp
    · simp only [hj, if_false]
      exact continuous_const
  obtain ⟨k, _, hLeading, B, _, hApprox⟩ :=
    exists_assignmentNeutralRayleigh_normalized_angular_expansion m ν Z₁' Z₂' S u' v' z dispersion C hA
  refine ⟨A k, B, k.val + 3, hA k, by omega, by omega, ?_, hApprox⟩
  by_cases hk : k = 3
  · exact Or.inl (by rw [hk]; decide)
  · obtain ⟨e, he⟩ := hLeading.resolve_left hk
    have hPure (e₀ : UnitSpatialSphere) : A k e₀ = (poly k).eval (fun i => e₀.val i) := by
      simpa only [hk, if_false, sub_zero] using hEval k e₀
    refine Or.inr ⟨poly k, k.succ.succ.val, ?_,
      bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous m ν Z₁ Z₂ S U₁ U₂ u v
        (fun i => z i) (fun i => z i) k.succ.succ, hPure⟩
    intro hZero
    apply he
    change A k e = 0
    rw [hPure, hZero, map_zero]

end Isomerization
