import Isomerization.ProductL2CoefficientFubini
import Isomerization.SpinorProductL2

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The left tensor coefficient is the physical spin-summed inner product
against the frozen left slice. -/
theorem spinorL2ClusterSplit_leftCoefficient_ae (S : Finset (Fin n))
    (a : FermionAmbientL2 S.card) (u : FermionAmbientL2 n) (ψ : Spinor n)
    (hu : ∀ s, (u s : Positions n → ℂ) =ᵐ[volume] ψ s)
    (v : Spins (n - S.card) × Positions (n - S.card) → FermionAmbientL2 S.card)
    (hv : ∀ p s, (v p s : Positions S.card → ℂ) =ᵐ[volume] sliceClusterSpinor S ψ p.1 p.2 s) :
    ((l2ProductTensorLeft (spinorAmbientL2ToL2 S.card a)).adjoint (spinorL2ClusterSplit S u) :
      Spins (n - S.card) × Positions (n - S.card) → ℂ) =ᵐ[spinPositionMeasure (n - S.card)]
      fun p => ⟪a, v p⟫_ℂ := by
  let z := spinorL2ClusterSplit S u
  let μ := spinPositionMeasure S.card
  let ν := spinPositionMeasure (n - S.card)
  have he := spinorL2ClusterSplit_of_ae S u ψ hu
  have hs : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := Measure.measurePreserving_swap
  have hFiber : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, z (x, y) = sliceClusterSpinor S ψ y.1 y.2 x.1 x.2 :=
    Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae he)
  refine (l2ProductTensorLeft_adjoint_ae_integral (spinorAmbientL2ToL2 S.card a) z).trans ?_
  filter_upwards [hFiber] with y hy
  rw [← spinorAmbientL2ToL2_inner, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy, spinorAmbientL2ToL2_of_ae (v y) (sliceClusterSpinor S ψ y.1 y.2) (hv y)] with x hx hxp
  rw [hx, hxp]

/-- The right tensor coefficient is the physical spin-summed inner product
against the frozen right slice. -/
theorem spinorL2ClusterSplit_rightCoefficient_ae (S : Finset (Fin n))
    (b : FermionAmbientL2 (n - S.card)) (u : FermionAmbientL2 n) (ψ : Spinor n)
    (hu : ∀ s, (u s : Positions n → ℂ) =ᵐ[volume] ψ s)
    (v : Spins S.card × Positions S.card → FermionAmbientL2 (n - S.card))
    (hv : ∀ p t, (v p t : Positions (n - S.card) → ℂ) =ᵐ[volume]
      fun y => ψ ((electronicClusterSpinSplit S).symm (p.1, t)) ((electronicClusterFinSplit S).symm (p.2, y))) :
    ((l2ProductTensorRight (spinorAmbientL2ToL2 (n - S.card) b)).adjoint (spinorL2ClusterSplit S u) :
      Spins S.card × Positions S.card → ℂ) =ᵐ[spinPositionMeasure S.card]
      fun p => ⟪b, v p⟫_ℂ := by
  let z := spinorL2ClusterSplit S u
  let μ := spinPositionMeasure S.card
  let ν := spinPositionMeasure (n - S.card)
  let w (p : Spins S.card × Positions S.card) : Spinor (n - S.card) :=
    fun t y => ψ ((electronicClusterSpinSplit S).symm (p.1, t)) ((electronicClusterFinSplit S).symm (p.2, y))
  have hFiber : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, z (x, y) = w x y.1 y.2 :=
    Measure.ae_ae_of_ae_prod (spinorL2ClusterSplit_of_ae S u ψ hu)
  refine (l2ProductTensorRight_adjoint_ae_integral (spinorAmbientL2ToL2 (n - S.card) b) z).trans ?_
  filter_upwards [hFiber] with x hx
  rw [← spinorAmbientL2ToL2_inner, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx, spinorAmbientL2ToL2_of_ae (v x) (w x) (hv x)] with y hy hyp
  rw [hy, hyp]

end Isomerization
