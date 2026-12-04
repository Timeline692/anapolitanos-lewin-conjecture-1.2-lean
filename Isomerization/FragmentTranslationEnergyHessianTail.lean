import Isomerization.FragmentTranslationEnergyExpectation
import Isomerization.FragmentTranslationKineticHessianTail
import Isomerization.ClosedFragmentTranslationCoulombAffineSmoothness
import Isomerization.ClosedFragmentTranslationCoulombAffineTrace
import Isomerization.FragmentTranslationKineticExteriorTail

open Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

/-- Along any small displacement line the actual transported energy
expectation has two continuous derivatives. -/
theorem exists_contDiffOn_closedFragmentTranslationEnergyExpectation_affineLine (m : Molecule) :
    ∃ C : ℝ, 0 < C ∧ ∀ r > 0, ∀ (c y h : ι → Spatial)
      (Y : Configuration m) (u : sobolevGraphClosure m.electrons),
      ContDiffOn ℝ 2 (fun t : ℝ => closedFragmentTranslationEnergyExpectation m Y r c (y + t • h) u)
        (fragmentTranslationAffineLineDomain r C y h) := by
  obtain ⟨C₂, hC₂, hV⟩ := exists_contDiffOn_closedFragmentTranslationCoulombExpectation_affineLine
    (A := ι)
  obtain ⟨C₀, hC₀, hKin⟩ := exists_closedFragmentTranslationKinetic_integral_derivatives
    (ι := ι) (n := m.electrons)
  let C := max C₀ C₂
  refine ⟨C, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro r hr c y h Y u
  have hSub {D : ℝ} (hD : 0 < D) (hLe : D ≤ C) :
      fragmentTranslationAffineLineDomain r C y h ⊆ fragmentTranslationAffineLineDomain r D y h :=
    fun _ ht => ht.trans_le (div_le_div_of_nonneg_left hr.le (by positivity) (by linarith))
  exact ((hKin r hr c y h u).1.mono (hSub hC₀ (le_max_left _ _))).add
    ((hV r hr c y h m Y u).mono (hSub hC₂ (le_max_right _ _)))

private theorem fragmentBlockDisplacement_line (v w : FragmentDisplacements ι) (t : ℝ) :
    fragmentBlockDisplacement (v + t • w) = fragmentBlockDisplacement v + t • fragmentBlockDisplacement w := by
  funext a
  ext j
  rfl

/-- The Coulomb trace cancels exactly throughout the small displacement
domain. The full trace is therefore bounded by the exterior kinetic weight. -/
theorem exists_abs_sum_iteratedDeriv_two_closedFragmentTranslationEnergyExpectation_le_exteriorWeight
    (m : Molecule) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ r ≥ 1, ∀ (c : ι → Spatial) (Y : Configuration m)
      (u : sobolevGraphClosure m.electrons) (v : FragmentDisplacements ι),
      (∀ a b, a ≠ b → r ≤ dist (c a) (c b)) →
      (∑ a, ‖fragmentBlockDisplacement v a‖) < r / (2 * C) →
      |∑ k : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ =>
        closedFragmentTranslationEnergyExpectation m Y r c
          (fragmentBlockDisplacement (v + t • EuclideanSpace.basisFun (ι × Fin 3) ℝ k)) u) 0| ≤
        B * closedFragmentTranslationKineticExteriorWeight r c u := by
  obtain ⟨C₁, B, hC₁, hB, hTail⟩ :=
    exists_abs_sum_iteratedDeriv_two_closedFragmentTranslationKineticExpectation_le_exteriorWeight
      (ι := ι) (n := m.electrons)
  obtain ⟨C₂, hC₂, hKin⟩ :=
    exists_closedFragmentTranslationKinetic_integral_derivatives (ι := ι) (n := m.electrons)
  obtain ⟨C₃, hC₃, hPot⟩ :=
    exists_contDiffOn_closedFragmentTranslationCoulombExpectation_affineLine (A := ι)
  obtain ⟨C₄, hC₄, hTrace⟩ :=
    exists_sum_iteratedDeriv_two_closedFragmentTranslationCoulombExpectation_affineTrace (A := ι)
  let C := max C₁ (max C₂ (max C₃ C₄))
  refine ⟨C, B, hC₁.trans_le (le_max_left _ _), hB, ?_⟩
  intro r hr c Y u v hSep hv
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let y := fragmentBlockDisplacement v
  have hSmall {D : ℝ} (hD : 0 < D) (hLe : D ≤ C) : (∑ a, ‖y a‖) < r / (2 * D) :=
    hv.trans_le (div_le_div_of_nonneg_left hr₀.le (by positivity) (by linarith))
  have hv₁ := hSmall hC₁ (le_max_left _ _)
  have hv₂ := hSmall hC₂ ((le_max_left _ _).trans (le_max_right _ _))
  have hv₃ := hSmall hC₃ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hv₄ := hSmall hC₄ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let b := EuclideanSpace.basisFun (ι × Fin 3) ℝ
  let K (k : ι × Fin 3) (t : ℝ) :=
    closedFragmentTranslationKineticExpectation r c (fragmentBlockDisplacement (v + t • b k)) u
  let V (k : ι × Fin 3) (t : ℝ) :=
    closedFragmentTranslationCoulombExpectation m Y r c (fragmentBlockDisplacement (v + t • b k)) u
  have hMember {D : ℝ} (h : ι → Spatial) (hD : (∑ a, ‖y a‖) < r / (2 * D)) :
      (0 : ℝ) ∈ fragmentTranslationAffineLineDomain r D y h := by
    simpa only [fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero] using hD
  have hAdd (k : ι × Fin 3) :
      iteratedDeriv 2 (fun t : ℝ =>
        closedFragmentTranslationEnergyExpectation m Y r c (fragmentBlockDisplacement (v + t • b k)) u) 0 =
        iteratedDeriv 2 (K k) 0 + iteratedDeriv 2 (V k) 0 := by
    let h := fragmentBlockDisplacement (b k)
    have hK : ContDiffAt ℝ 2 (K k) (0 : ℝ) := by
      simpa only [K, fragmentBlockDisplacement_line] using
        (hKin r hr₀ c y h u).1.contDiffAt
          ((isOpen_fragmentTranslationAffineLineDomain r C₂ y h).mem_nhds (hMember h hv₂))
    have hV : ContDiffAt ℝ 2 (V k) (0 : ℝ) := by
      simpa only [V, fragmentBlockDisplacement_line] using
        (hPot r hr₀ c y h m Y u).contDiffAt
          ((isOpen_fragmentTranslationAffineLineDomain r C₃ y h).mem_nhds (hMember h hv₃))
    exact iteratedDeriv_add hK hV
  have hK : |∑ k, iteratedDeriv 2 (K k) 0| ≤ B * closedFragmentTranslationKineticExteriorWeight r c u := by
    simpa only [K, fragmentBlockDisplacement_line] using hTail r hr c y u hSep hv₁
  have hV : (∑ k, iteratedDeriv 2 (V k) 0) = 0 := hTrace r hr₀ c v hv₄ m Y u
  calc
    _ = |∑ k, (iteratedDeriv 2 (K k) 0 + iteratedDeriv 2 (V k) 0)| :=
      congrArg abs (Finset.sum_congr rfl fun k _ => hAdd k)
    _ = |∑ k, iteratedDeriv 2 (K k) 0| := by rw [Finset.sum_add_distrib, hV, add_zero]
    _ ≤ _ := hK

/-- For actual neutral Coulomb ground states on a compact family of internal
shapes, the full transported energy trace decays exponentially in the
minimum separation, uniformly in the remaining fragment positions. -/
theorem uniform_ground_closedFragmentTranslationEnergyExpectation_trace_le_exp_on_compact
    [Nonempty ι] (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ a R C : ℝ, 0 < a ∧ 1 ≤ R ∧ 0 ≤ C ∧ ∀ r ≥ R, ∀ Q ∈ K,
      ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (∀ j k, j ≠ k → r ≤ dist (c j) (c k)) →
      ∀ (u : sobolevGraphClosure m.electrons), IsClosedFragmentGroundMinimizer m Y m.electrons u →
      |∑ k : ι × Fin 3, iteratedDeriv 2 (fun t : ℝ =>
        closedFragmentTranslationEnergyExpectation m Y r c
          (fragmentBlockDisplacement (t • EuclideanSpace.basisFun (ι × Fin 3) ℝ k)) u) 0| ≤
        C * Real.exp (-a * r) := by
  obtain ⟨a, L, D, ha, _hL, hD, hExp⟩ :=
    uniform_ground_fragmentTranslationKineticExteriorWeight_le_exp_on_compact m ν hn le_rfl hK hne
  obtain ⟨C, B, hC, hB, hTrace⟩ :=
    exists_abs_sum_iteratedDeriv_two_closedFragmentTranslationEnergyExpectation_le_exteriorWeight (ι := ι) m
  refine ⟨a, max L 1, B * D, ha, le_max_right _ _, mul_nonneg hB hD, ?_⟩
  intro r hr Q hQ Y c hY hSep u hu
  have hr₁ : 1 ≤ r := (le_max_right L 1).trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hSep' : Pairwise fun j k => L ≤ dist (c j) (c k) :=
    fun _ _ hjk => ((le_max_left L 1).trans hr).trans (hSep _ _ hjk)
  have hU := hExp Q hQ Y c hY hSep' u hu r
  have hZero (j : ι) : fragmentBlockDisplacement (0 : FragmentDisplacements ι) j = 0 := by
    ext k
    rfl
  have hSmall : (∑ j, ‖fragmentBlockDisplacement (0 : FragmentDisplacements ι) j‖) < r / (2 * C) := by
    simp only [hZero, norm_zero, Finset.sum_const_zero]
    positivity
  calc
    _ ≤ B * closedFragmentTranslationKineticExteriorWeight r c u := by
      simpa only [zero_add] using hTrace r hr₁ c Y u 0 hSep hSmall
    _ ≤ B * (D * Real.exp (-a * r)) := mul_le_mul_of_nonneg_left hU hB
    _ = _ := by rw [mul_assoc]

end Isomerization
