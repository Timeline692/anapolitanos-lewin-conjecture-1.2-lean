import Isomerization.GroundNeutralHomogeneousProfile

noncomputable section
namespace Isomerization

private theorem leading_profile_rotateConfiguration_one (m : Molecule) (Z : Configuration m) :
    rotateConfiguration m 1 Z = Z := by
  apply Subtype.ext
  funext i
  rfl

private theorem leading_profile_rotateClosedForm_one (n : ℕ) (u : sobolevGraphClosure n) :
    rotateClosedForm n 1 u = u := by
  refine (formCoreToClosure_denseRange n).induction_on u
    (isClosed_eq (rotateClosedForm n 1).continuous continuous_id) ?_
  intro ψ
  rw [rotateClosedForm_core]
  congr 1

set_option maxHeartbeats 6500000 in
/-- The actual fixed-frame neutral trial admits a leading index and
profile with an exact uniform expansion. All lower physical permanent
coefficients vanish on the whole unit sphere. At order six the exact
profile includes the reduced-inverse term. -/
theorem exists_unrotatedNeutralRayleigh_profile_with_lower_vanishing
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (hn₁ : 0 < S.card) (hn₂ : 0 < n - S.card)
    (h₁ : S.card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (z : PiLp 2 (fun _ : ι => ℂ)) (dispersion : UnitSpatialSphere → ℂ) (C : ℝ)
    (hDisp : Continuous (fun e => (dispersion e).re)) :
    let H (j : Fin 4) (e : UnitSpatialSphere) :=
      (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z i) e.val j.succ.succ).re
    let F (j : Fin 4) (e : UnitSpatialSphere) := H j e - if j = 3 then (dispersion e).re else 0
    let J (r : ℝ) (e : UnitSpatialSphere) :=
      assignmentNeutralRayleighValue m ν Z₁ Z₂ S u v e.val r (fun _ => dispersion e) z + C * r⁻¹ ^ 7
    ∃ k : Fin 4, (∀ j < k, ∀ e, H j e = 0) ∧ Continuous (F k) ∧
      (k = 3 ∨ ∃ p : MvPolynomial (Fin 3) ℝ, p ≠ 0 ∧ p.IsHomogeneous (k.val + 2) ∧
        ∀ e : UnitSpatialSphere, F k e = p.eval (fun i => e.val i)) ∧
      ∃ B ≥ 0, ∀ r, 1 ≤ r → ∀ e, |r ^ (k.val + 3) * J r e - F k e| ≤ B / r := by
  intro H F J
  let poly (j : Fin 4) :=
    bodyFrameGroundCoulombHarmonicPolynomial m ν Z₁ Z₂ S 1 1 u v
      (fun i => z i) (fun i => z i) j.succ.succ
  have hEval (j : Fin 4) (e : UnitSpatialSphere) : H j e = (poly j).eval (fun i => e.val i) := by
    have h := bodyFrameGroundCoulombDirection_of_unit m ν Z₁ Z₂ S 1 1 u v
      (fun i => z i) (fun i => z i) hn₁ hn₂ h₁ h₂ hu hv j.succ.succ e.val
      (mem_sphere_zero_iff_norm.mp e.property)
    simpa only [H, poly, bodyFrameGroundCoulombDirection,
      leading_profile_rotateConfiguration_one, leading_profile_rotateClosedForm_one] using h.symm
  have hF (j : Fin 4) : Continuous (F j) := by
    have hP : Continuous (fun e : UnitSpatialSphere => (poly j).eval (fun i => e.val i)) :=
      (contDiff_bodyFrameGroundCoulombDirection m ν Z₁ Z₂ S 1 1 u v
        (fun i => z i) (fun i => z i) j.succ.succ).continuous.comp continuous_subtype_val
    change Continuous (fun e : UnitSpatialSphere => H j e - if j = 3 then (dispersion e).re else 0)
    simp_rw [hEval]
    refine hP.sub ?_
    by_cases hj : j = 3
    · simpa only [hj, if_true] using hDisp
    · simp only [hj, if_false]
      exact continuous_const
  obtain ⟨k, hLower, hLeading, B, hB, hApprox⟩ :=
    exists_assignmentNeutralRayleigh_normalized_angular_expansion m ν Z₁ Z₂ S u v z dispersion C hF
  refine ⟨k, ?_, hF k, ?_, B, hB, hApprox⟩
  · intro j hj e
    have hj₃ : j ≠ 3 := by omega
    simpa only [neutralRayleighCoefficient, H, hj₃, if_false, sub_zero] using hLower j hj e
  · by_cases hk : k = 3
    · exact Or.inl hk
    · obtain ⟨e, he⟩ := hLeading.resolve_left hk
      have hPure (e₀ : UnitSpatialSphere) : F k e₀ = (poly k).eval (fun i => e₀.val i) := by
        change H k e₀ - (if k = 3 then (dispersion e₀).re else 0) = _
        simp only [hk, if_false, sub_zero, hEval]
      refine Or.inr ⟨poly k, ?_, ?_, hPure⟩
      · intro hz
        apply he
        change F k e = 0
        rw [hPure, hz, map_zero]
      · exact bodyFrameGroundCoulombHarmonicPolynomial_isHomogeneous m ν Z₁ Z₂ S 1 1 u v
          (fun i => z i) (fun i => z i) k.succ.succ

end Isomerization
