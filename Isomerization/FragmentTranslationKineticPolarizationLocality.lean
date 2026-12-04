import Isomerization.FragmentTranslationKineticExterior
import Isomerization.FragmentTranslationClosedKineticDifferentiation
import Isomerization.ClosedFragmentTranslationCoulombAffineLine
import Isomerization.DirichletSupport

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem closedJet_add_sub_ae_eq_off_dirichlet {Ω : Set (Positions n)} (hΩ : IsClosed Ω)
    (u v : sobolevGraphClosure n) (hv : v ∈ closedDirichletFormDomain Ω) :
    ∀ᵐ x : Positions n ∂volume, x ∉ Ω →
      ∀ j : JetIndex n, (u + v).val j x = (u - v).val j x := by
  have hz : ∀ᵐ x : Positions n ∂volume, x ∉ Ω → ∀ j : JetIndex n, v.val j x = 0 :=
    (ae_restrict_iff' hΩ.measurableSet.compl).mp
      (ae_all_iff.mpr (closedDirichletFormDomain_jetEntry_ae_zero hΩ hv))
  have hA (j : JetIndex n) : ∀ᵐ x : Positions n ∂volume, (u + v).val j x = u.val j x + v.val j x :=
    Lp.coeFn_add (u.val j) (v.val j)
  have hS (j : JetIndex n) : ∀ᵐ x : Positions n ∂volume, (u - v).val j x = u.val j x - v.val j x :=
    Lp.coeFn_sub (u.val j) (v.val j)
  filter_upwards [hz, ae_all_iff.mpr hA, ae_all_iff.mpr hS] with x hx ha hs
  intro hOff j
  rw [ha j, hs j, hx hOff j, add_zero, sub_zero]

private theorem fragmentTranslationClosedMetricDensity_congr_jet_at (r : ℝ) (c y : ι → Spatial)
    (u v : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (x : Positions n)
    (h : ∀ j : JetIndex n, u.val j x = v.val j x) :
    fragmentTranslationClosedMetricDensity r c y u s i x =
      fragmentTranslationClosedMetricDensity r c y v s i x := by
  have hJet : fragmentTranslationReferenceJet r c y u s i x =
      fragmentTranslationReferenceJet r c y v s i x := funext fun j => by
    simp only [fragmentTranslationReferenceJet, h]
  simp only [fragmentTranslationClosedMetricDensity, hJet]

/-- The kinetic polarization against a state supported where every electron
is in a rigid core has zero first derivative along each small translation. -/
theorem exists_hasDerivAt_closedFragmentTranslationKinetic_polar_difference_of_rigid_support :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial)
      (Ω : Set (Positions n)) (u v : sobolevGraphClosure n),
      IsClosed Ω → v ∈ closedDirichletFormDomain Ω →
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      (∀ x ∈ Ω, ∀ i : Fin n, ∃ a, dist (x i) (c a) < r / 8) →
      ∀ t ∈ fragmentTranslationAffineLineDomain r C y h,
      HasDerivAt (fun q : ℝ => closedFragmentTranslationKineticExpectation r c (y + q • h) (u + v) -
        closedFragmentTranslationKineticExpectation r c (y + q • h) (u - v)) 0 t := by
  obtain ⟨C, hC, hK⟩ := exists_closedFragmentTranslationKinetic_integral_derivatives (ι := ι) (n := n)
  refine ⟨C, hC, ?_⟩
  intro r hr c y h Ω u v hΩ hv hSep hRigid t ht
  let F (w : sobolevGraphClosure n) (s : Spins n) (i : Fin n) (x : Positions n) (q : ℝ) :=
    fragmentTranslationClosedMetricDensity r c (y + q • h) w s i x
  have hAe (s : Spins n) (i : Fin n) :
      (fun x => deriv (F (u + v) s i x) t) =ᵐ[volume] fun x => deriv (F (u - v) s i x) t := by
    filter_upwards [closedJet_add_sub_ae_eq_off_dirichlet hΩ u v hv] with x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨a, ha⟩ := hRigid x hxΩ i
      have hconst (w : sobolevGraphClosure n) : F w s i x = fun _ =>
          fragmentTranslationClosedMetricDensity r c y w s i x := funext fun q =>
        fragmentTranslationClosedMetricDensity_eq_on_core r hr c (y + q • h) y hSep w s i x a ha
      simp only [hconst, deriv_const]
    · have hEq : F (u + v) s i x = F (u - v) s i x := funext fun q =>
        fragmentTranslationClosedMetricDensity_congr_jet_at r c (y + q • h) (u + v) (u - v) s i x (hx hxΩ)
      rw [hEq]
  have hEq : (∑ s : Spins n, ∑ i : Fin n, ∫ x, deriv (F (u + v) s i x) t) =
      ∑ s : Spins n, ∑ i : Fin n, ∫ x, deriv (F (u - v) s i x) t :=
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => integral_congr_ae (hAe s i)
  have hPlus := ((hK r hr c y h (u + v)).2 t ht).1
  have hMinus := ((hK r hr c y h (u - v)).2 t ht).1
  have hD := hPlus.sub hMinus
  change HasDerivAt _ ((∑ s : Spins n, ∑ i : Fin n, ∫ x, deriv (F (u + v) s i x) t) -
    ∑ s : Spins n, ∑ i : Fin n, ∫ x, deriv (F (u - v) s i x) t) t at hD
  rwa [hEq, sub_self] at hD

end Isomerization
