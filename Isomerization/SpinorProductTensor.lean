import Isomerization.ClusterProduct
import Isomerization.ProductL2Coefficients
import Isomerization.SpinorProductL2

open MeasureTheory Filter
open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- The full ambient L² product obtained by combining the fragment spin and
position coordinates before any further antisymmetrization. -/
def spinorAmbientProduct (S : Finset (Fin n)) (a : FermionAmbientL2 S.card)
    (b : FermionAmbientL2 (n - S.card)) : FermionAmbientL2 n :=
  WithLp.toLp 2 (fun s : Spins n =>
    Lp.compMeasurePreserving _ (measurePreserving_electronicClusterFinSplit S)
      (l2ProductTensor (a (electronicClusterSpinSplit S s).1) (b (electronicClusterSpinSplit S s).2)))

theorem spinorAmbientProduct_ae (S : Finset (Fin n)) (a : FermionAmbientL2 S.card)
    (b : FermionAmbientL2 (n - S.card)) (s : Spins n) :
    (spinorAmbientProduct S a b s : Positions n → ℂ) =ᵐ[volume]
      clusterProduct S (fun t x => a t x) (fun t y => b t y) s := by
  let e := electronicClusterFinSplit S
  let h := measurePreserving_electronicClusterFinSplit S
  let α := a (electronicClusterSpinSplit S s).1
  let β := b (electronicClusterSpinSplit S s).2
  change (Lp.compMeasurePreserving e h (l2ProductTensor α β) : Positions n → ℂ) =ᵐ[volume] _
  exact (Lp.coeFn_compMeasurePreserving (l2ProductTensor α β) h).trans
    (h.quasiMeasurePreserving.ae (l2ProductTensor_ae α β))

/-- Splitting an ambient spinor product gives exactly the elementary tensor
of the two joint spin-position representations. -/
theorem spinorL2ClusterSplit_product (S : Finset (Fin n)) (a : FermionAmbientL2 S.card)
    (b : FermionAmbientL2 (n - S.card)) :
    spinorL2ClusterSplit S (spinorAmbientProduct S a b) =
      l2ProductTensor (spinorAmbientL2ToL2 S.card a) (spinorAmbientL2ToL2 (n - S.card) b) := by
  apply Lp.ext
  let α := spinorAmbientL2ToL2 S.card a
  let β := spinorAmbientL2ToL2 (n - S.card) b
  have hA := (Measure.quasiMeasurePreserving_fst (μ := spinPositionMeasure S.card)
    (ν := spinPositionMeasure (n - S.card))).ae (spinorAmbientL2ToL2_ae a)
  have hB := (Measure.quasiMeasurePreserving_snd (μ := spinPositionMeasure S.card)
    (ν := spinPositionMeasure (n - S.card))).ae (spinorAmbientL2ToL2_ae b)
  filter_upwards [spinorL2ClusterSplit_of_ae S (spinorAmbientProduct S a b)
    (clusterProduct S (fun t x => a t x) (fun t y => b t y)) (spinorAmbientProduct_ae S a b),
    l2ProductTensor_ae α β, hA, hB] with p hp ht ha hb
  rw [hp, ht, ha, hb]
  exact clusterProduct_split_apply S (fun t x => a t x) (fun t y => b t y) p.1.1 p.2.1 p.1.2 p.2.2

theorem spinorAmbientProduct_inner (S : Finset (Fin n)) (a a' : FermionAmbientL2 S.card)
    (b b' : FermionAmbientL2 (n - S.card)) :
    ⟪spinorAmbientProduct S a b, spinorAmbientProduct S a' b'⟫_ℂ = ⟪a, a'⟫_ℂ * ⟪b, b'⟫_ℂ := by
  rw [← spinorL2ClusterSplit_inner S, spinorL2ClusterSplit_product, spinorL2ClusterSplit_product,
    l2ProductTensor_inner, spinorAmbientL2ToL2_inner, spinorAmbientL2ToL2_inner]

end Isomerization
