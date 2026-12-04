import Isomerization.FragmentTranslationKineticExterior
import Isomerization.FragmentTranslationClosedKineticDifferentiation
import Isomerization.DirichletSupport
import Isomerization.ClusterOccupationGeometry

open Filter MeasureTheory Set
open scoped BigOperators

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] {n : ℕ}

private theorem fragmentTranslationClosedMetricDensity_eq_zero_of_jet_zero
    (r : ℝ) (c y : ι → Spatial) (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (x : Positions n) (hx : ∀ j : JetIndex n, u.val j x = 0) :
    fragmentTranslationClosedMetricDensity r c y u s i x = 0 := by
  have hz : (WithLp.toLp 2 (fun _ : Fin 3 => (0 : ℝ)) : Spatial) = 0 := by
    ext k
    rfl
  simp only [fragmentTranslationClosedMetricDensity_eq_kineticQuadratic, hx,
    Complex.zero_re, Complex.zero_im, zero_div, zero_smul, sub_zero, hz,
    fragmentTranslationKineticQuadratic, map_zero, inner_zero_left, add_zero]

/-- If the entire weak jet is supported where each electron belongs to a
rigid core, the actual closed kinetic expectation is independent of all
fragment displacements. -/
theorem closedFragmentTranslationKineticExpectation_eq_of_ae_jet_supported
    (r : ℝ) (hr : 0 < r) (c y y' : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (u : sobolevGraphClosure n) {Ω : Set (Positions n)}
    (hRigid : ∀ x ∈ Ω, ∀ i : Fin n, ∃ a, dist (x i) (c a) < r / 8)
    (hJet : ∀ᵐ x : Positions n ∂volume, x ∉ Ω → ∀ j : JetIndex n, u.val j x = 0) :
    closedFragmentTranslationKineticExpectation r c y u =
      closedFragmentTranslationKineticExpectation r c y' u := by
  unfold closedFragmentTranslationKineticExpectation
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [hJet] with x hx
  by_cases hIn : x ∈ Ω
  · obtain ⟨a, ha⟩ := hRigid x hIn i
    exact fragmentTranslationClosedMetricDensity_eq_on_core r hr c y y' hSep u s i x a ha
  · exact (fragmentTranslationClosedMetricDensity_eq_zero_of_jet_zero r c y u s i x (hx hIn)).trans
      (fragmentTranslationClosedMetricDensity_eq_zero_of_jet_zero r c y' u s i x (hx hIn)).symm

/-- A closed Dirichlet state in a closed region contained in the rigid cores
has exactly constant frozen kinetic expectation under fragment translation. -/
theorem closedFragmentTranslationKineticExpectation_eq_of_mem_closedDirichletFormDomain
    (r : ℝ) (hr : 0 < r) (c y y' : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    {Ω : Set (Positions n)} (hΩ : IsClosed Ω)
    (hRigid : ∀ x ∈ Ω, ∀ i : Fin n, ∃ a, dist (x i) (c a) < r / 8)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain Ω) :
    closedFragmentTranslationKineticExpectation r c y u =
      closedFragmentTranslationKineticExpectation r c y' u :=
  closedFragmentTranslationKineticExpectation_eq_of_ae_jet_supported r hr c y y' hSep u hRigid
    ((ae_restrict_iff' hΩ.measurableSet.compl).mp
      (ae_all_iff.mpr (closedDirichletFormDomain_jetEntry_ae_zero hΩ hu)))

/-- Closed-ball occupation sectors of radius less than one eighth of the
separation are contained in rigid cores for every electron. -/
theorem closedFragmentTranslationKineticExpectation_eq_of_mem_closedOccupationSector
    (r : ℝ) (hr : 0 < r) (c y y' : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    {s : ℝ} (hs : s < r / 8) (q : ElectronAllocation ι n)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain (clusterOccupationClosedSector s c q)) :
    closedFragmentTranslationKineticExpectation r c y u =
      closedFragmentTranslationKineticExpectation r c y' u := by
  refine closedFragmentTranslationKineticExpectation_eq_of_mem_closedDirichletFormDomain r hr c y y'
    hSep (clusterOccupationClosedSector_isClosed s c q) ?_ hu
  intro x hx i
  obtain ⟨σ, _, hxσ⟩ := (mem_clusterOccupationClosedSector s c q x).mp hx
  exact ⟨σ i, (hxσ i).trans_lt hs⟩

/-- Exact kinetic constancy for the actual open occupation-sector Dirichlet
domain, with no smallness restriction on the displacement arguments. -/
theorem closedFragmentTranslationKineticExpectation_eq_of_mem_occupationSector
    (r : ℝ) (hr : 0 < r) (c y y' : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    {s : ℝ} (hs : s < r / 8) (q : ElectronAllocation ι n)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector s c q)) :
    closedFragmentTranslationKineticExpectation r c y u =
      closedFragmentTranslationKineticExpectation r c y' u := by
  apply closedFragmentTranslationKineticExpectation_eq_of_mem_closedOccupationSector r hr c y y' hSep hs q
  change u ∈ (closedDirichletFormDomain (clusterOccupationSector s c q) : Set (sobolevGraphClosure n)) at hu
  change u ∈ (closedDirichletFormDomain (clusterOccupationClosedSector s c q) : Set (sobolevGraphClosure n))
  rw [closedDirichletFormDomain_carrier] at hu ⊢
  have hSupport : {ψ : FermionFormCore n | ∀ σ x, ψ.val σ x ≠ 0 → x ∈ clusterOccupationSector s c q} ⊆
      {ψ : FermionFormCore n | ∀ σ x, ψ.val σ x ≠ 0 → x ∈ clusterOccupationClosedSector s c q} := by
    intro ψ hψ σ x hx
    exact clusterOccupationSector_subset_closedSector s c q (hψ σ x hx)
  exact closure_mono (image_mono hSupport) hu

/-- Every displacement line has zero frozen kinetic curvature in the
small occupation sector. -/
theorem iteratedDeriv_two_closedFragmentTranslationKineticExpectation_eq_zero_of_mem_occupationSector
    (r : ℝ) (hr : 0 < r) (c y h : ι → Spatial)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    {s : ℝ} (hs : s < r / 8) (q : ElectronAllocation ι n)
    {u : sobolevGraphClosure n} (hu : u ∈ closedDirichletFormDomain (clusterOccupationSector s c q)) (t : ℝ) :
    iteratedDeriv 2 (fun v : ℝ => closedFragmentTranslationKineticExpectation r c (y + v • h) u) t = 0 := by
  have hEq : (fun v : ℝ => closedFragmentTranslationKineticExpectation r c (y + v • h) u) =
      fun _ : ℝ => closedFragmentTranslationKineticExpectation r c y u :=
    funext fun v => closedFragmentTranslationKineticExpectation_eq_of_mem_occupationSector
      r hr c (y + v • h) y hSep hs q hu
  rw [hEq]
  simp [iteratedDeriv_succ]

end Isomerization
