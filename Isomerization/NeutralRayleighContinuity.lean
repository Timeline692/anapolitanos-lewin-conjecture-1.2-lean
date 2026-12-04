import Isomerization.AssignmentNeutralExpansion

open MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section
namespace Isomerization

private theorem integral_weighted_ground_sum_eq_matrix {X ι : Type*} [MeasurableSpace X]
    [Fintype ι] {μ : Measure X} (K : X → ℂ) (f : ι → X → ℂ) (z z' : ι → ℂ)
    (h : ∀ i j, Integrable (fun x => K x * conj (f i x) * f j x) μ) :
    (∫ x, K x * conj (∑ i, z i * f i x) * (∑ j, z' j * f j x) ∂μ) =
      ∑ i, ∑ j, (conj (z i) * z' j) * (∫ x, K x * conj (f i x) * f j x ∂μ) := by
  let g (i j : ι) (x : X) := (conj (z i) * z' j) * (K x * conj (f i x) * f j x)
  have hg (i j : ι) : Integrable (g i j) μ := (h i j).const_mul _
  have hPoint (x : X) : K x * conj (∑ i, z i * f i x) * (∑ j, z' j * f j x) =
      ∑ i, ∑ j, g i j x := by
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    trans ∑ i, ∑ j, g j i x
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [g, map_mul]
      ring
    · exact Finset.sum_comm
  simp_rw [hPoint, integral_finset_sum Finset.univ (fun i _ => integrable_finset_sum _ (fun j _ => hg i j)),
    integral_finset_sum Finset.univ (fun j _ => hg _ j), g, integral_const_mul]

set_option maxHeartbeats 2800000 in
/-- Each diagonal coefficient of the multipole matrix is a continuous
quadratic form on the finite product-basis coefficient space. -/
theorem continuous_bodyFrameMultipoleMatrixCoefficient_diagonal {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool) (σ : Fin n → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (c : Bool → Spatial) (e : Spatial) (he : ‖e‖ ≤ 1)
    (hY₁ : nuclearFragmentConfiguration m Y ν false = translate (nuclearFragment m ν false) (c false) Z₁)
    (hY₂ : nuclearFragmentConfiguration m Y ν true = translate (nuclearFragment m ν true) (c true) Z₂)
    (hn₁ : 0 < (electronicRegionIndices (some ∘ σ) false).card)
    (hn₂ : 0 < n - (electronicRegionIndices (some ∘ σ) false).card)
    (h₁ : (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν false).electrons)
    (h₂ : n - (electronicRegionIndices (some ∘ σ) false).card ≤ (nuclearFragment m ν true).electrons)
    (u : ι → sobolevGraphClosure (electronicRegionIndices (some ∘ σ) false).card)
    (v : ι → sobolevGraphClosure (n - (electronicRegionIndices (some ∘ σ) false).card))
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i)) (k : Fin 6) :
    Continuous (fun z : PiLp 2 (fun _ : ι => ℂ) =>
      bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ (electronicRegionIndices (some ∘ σ) false)
        u v (fun i => z i) (fun i => z i) e k) := by
  classical
  let S := electronicRegionIndices (some ∘ σ) false
  let X := Positions S.card × Positions (n - S.card)
  let K (p : X) := (bodyFrameCrossKernelSum m ν Z₁ Z₂ (fun w => coulombMultipoleCoeff e w k) p : ℂ)
  let f (s : Spins n) (i : ι) (p : X) :=
    let t := electronicClusterSpinSplit S s
    (u i).val (t.1, none) p.1 * (v i).val (t.2, none) p.2
  have hBasis (s : Spins n) (p : X) (i : ι) :
      bodyFrameProductSumValue S u v (fun j => EuclideanSpace.single i (1 : ℂ) j) s p = f s i p := by
    simp [bodyFrameProductSumValue, f, EuclideanSpace.single_apply]
  have hInt (s : Spins n) (i j : ι) : Integrable (fun p : X => K p * conj (f s i p) * f s j p) := by
    have h := integrable_bodyFrameMultipoleMatrixCoefficient_ground m Y ν Z₁ Z₂ c hY₁ hY₂ σ e he
      u v hn₁ hn₂ h₁ h₂ hu hv (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (by simp) (by simp) s k
    change Integrable (fun p : X => K p *
      conj (bodyFrameProductSumValue S u v (fun l => EuclideanSpace.single i (1 : ℂ) l) s p) *
      bodyFrameProductSumValue S u v (fun l => EuclideanSpace.single j (1 : ℂ) l) s p) at h
    simpa only [hBasis] using h
  let M (s : Spins n) (i j : ι) := ∫ p : X, K p * conj (f s i p) * f s j p
  have hEq (z : PiLp 2 (fun _ : ι => ℂ)) :
      bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z i) e k =
        ∑ s, ∑ i, ∑ j, (conj (z i) * z j) * M s i j := by
    unfold bodyFrameMultipoleMatrixCoefficient
    refine Finset.sum_congr rfl fun s _ => ?_
    exact integral_weighted_ground_sum_eq_matrix K (f s) (fun i => z i) (fun i => z i) (hInt s)
  change Continuous (fun z : PiLp 2 (fun _ : ι => ℂ) =>
    bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v (fun i => z i) (fun i => z i) e k)
  simp_rw [hEq]
  exact continuous_finset_sum _ fun s _ => continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ =>
      ((Complex.continuous_conj.comp (PiLp.continuous_apply 2 _ i)).mul
        (PiLp.continuous_apply 2 _ j)).mul continuous_const

end Isomerization
