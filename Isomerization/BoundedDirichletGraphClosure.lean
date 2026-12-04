import Isomerization.AmbientCutoffCommutator
import Isomerization.BoundedHilbertGraphClosure
import Isomerization.ClusterDirichletDomain

open Filter
open scoped Topology

noncomputable section
namespace Isomerization

/-- Bounded supported form vectors with strongly convergent physical
values give a supported form vector with precisely those values. -/
theorem exists_closedDirichletFormDomain_of_bounded_jet {n : ℕ}
    (Ω : Set (Positions n)) (u : ℕ → sobolevGraphClosure n)
    (hu : ∀ k, u k ∈ closedDirichletFormDomain Ω)
    {B : ℝ} (hB : ∀ k, ‖u k‖ ≤ B) {y : FermionAmbientL2 n}
    (hy : Tendsto (fun k => ambientJetValues n (u k).val) atTop (𝓝 y)) :
    ∃ w ∈ closedDirichletFormDomain Ω, ‖w‖ ≤ B ∧ ambientJetValues n w.val = y := by
  letI : InnerProductSpace ℝ (sobolevGraphClosure n) := InnerProductSpace.complexToReal
  let P : sobolevGraphClosure n →L[ℝ] FermionAmbientL2 n :=
    ((ambientJetValues n).comp (sobolevGraphClosure n).subtypeL).restrictScalars ℝ
  exact exists_bounded_lift_of_tendsto (Submodule.isClosed_topologicalClosure _)
    ((closedDirichletFormDomain Ω).restrictScalars ℝ).convex P u hu hB hy

end Isomerization
