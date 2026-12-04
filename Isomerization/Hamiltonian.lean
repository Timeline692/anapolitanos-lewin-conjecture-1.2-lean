import Isomerization.FormResolvent
import Mathlib.Analysis.InnerProductSpace.LinearPMap

open ContinuousLinearMap Set

noncomputable section

namespace Isomerization

private def resolventOnTop (m : Molecule) (Y : Configuration m) (n : ℕ) :
    FermionHilbertL2 n →ₗ.[ℂ] FermionHilbertL2 n :=
  (coulombFormResolvent m Y n).toLinearMap.toPMap ⊤

private theorem resolventOnTop_ker (m : Molecule) (Y : Configuration m) (n : ℕ) :
    LinearMap.ker (resolventOnTop m Y n).toFun = ⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro a b h
  exact Subtype.ext (coulombFormResolvent_injective m Y n h)

def nuclearEnergyShift (m : Molecule) (Y : Configuration m) (n : ℕ) : ℝ :=
  nuclearRepulsion m Y - (coulombFormShift m n + 1)

/-- The operator of the clamped-nuclei Coulomb form, including nuclear repulsion. -/
def coulombHamiltonian (m : Molecule) (Y : Configuration m) (n : ℕ) :
    FermionHilbertL2 n →ₗ.[ℂ] FermionHilbertL2 n :=
  ((nuclearEnergyShift m Y n : ℂ) •
    (LinearMap.id : FermionHilbertL2 n →ₗ[ℂ] FermionHilbertL2 n)) +ᵥ
    (resolventOnTop m Y n).inverse

private theorem mem_shiftedInverse_graph {m : Molecule} {Y : Configuration m} {n : ℕ}
    {x y : FermionHilbertL2 n} :
    (x, y) ∈ (resolventOnTop m Y n).inverse.graph ↔ x = coulombFormResolvent m Y n y := by
  rw [LinearPMap.inverse_graph (resolventOnTop_ker m Y n)]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    obtain ⟨z, hza, hzb⟩ := (LinearPMap.mem_graph_iff _).mp hab
    change (b, a) = (x, y) at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change coulombFormResolvent m Y n z.val = b at hzb
    exact h1.symm.trans (hzb.symm.trans (congrArg _ (hza.trans h2)))
  · intro h
    let z : (resolventOnTop m Y n).domain := ⟨y, by simp [resolventOnTop]⟩
    exact ⟨(y, coulombFormResolvent m Y n y), (resolventOnTop m Y n).mem_graph z,
      Prod.ext h.symm rfl⟩

theorem mem_coulombHamiltonian_graph {m : Molecule} {Y : Configuration m} {n : ℕ}
    {x y : FermionHilbertL2 n} :
    (x, y) ∈ (coulombHamiltonian m Y n).graph ↔
      x = coulombFormResolvent m Y n (y - (nuclearEnergyShift m Y n : ℂ) • x) := by
  rw [← mem_shiftedInverse_graph]
  simp only [LinearPMap.mem_graph_iff, Subtype.exists, exists_and_left, exists_eq_left,
    coulombHamiltonian, LinearPMap.vadd_domain, LinearPMap.vadd_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  refine exists_congr fun hx => ?_
  rw [add_comm, eq_sub_iff_add_eq]

theorem coulombHamiltonian_dense_domain (m : Molecule) (Y : Configuration m) (n : ℕ) :
    Dense ((coulombHamiltonian m Y n).domain : Set (FermionHilbertL2 n)) := by
  let R := coulombFormResolvent m Y n
  have hd : Dense (LinearMap.range R.toLinearMap : Set (FermionHilbertL2 n)) := by
    have hs : R.toLinearMap.IsSymmetric := coulombFormResolvent_inner m Y n
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
      ← Submodule.orthogonal_orthogonal_eq_closure, hs.orthogonal_range,
      LinearMap.ker_eq_bot.mpr (coulombFormResolvent_injective m Y n),
      Submodule.bot_orthogonal_eq_top, Submodule.top_coe]
  apply hd.mono
  rintro _ ⟨f, rfl⟩
  have hg : (R f, f) ∈ (resolventOnTop m Y n).inverse.graph := mem_shiftedInverse_graph.mpr rfl
  obtain ⟨x, hx, _⟩ := (LinearPMap.mem_graph_iff _).mp hg
  change x.val = R f at hx
  change R f ∈ (resolventOnTop m Y n).inverse.domain
  rw [← hx]
  exact x.property

set_option maxHeartbeats 1200000 in
theorem coulombHamiltonian_selfAdjoint (m : Molecule) (Y : Configuration m) (n : ℕ) :
    IsSelfAdjoint (coulombHamiltonian m Y n) := by
  let H := coulombHamiltonian m Y n
  let R := coulombFormResolvent m Y n
  let a : ℝ := nuclearEnergyShift m Y n
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (coulombHamiltonian_dense_domain m Y n)]
  ext p
  rcases p with ⟨x, y⟩
  rw [Submodule.mem_adjoint_iff, mem_coulombHamiltonian_graph]
  change (∀ u v, (u, v) ∈ H.graph → inner ℂ v x - inner ℂ u y = 0) ↔
    x = R (y - (a : ℂ) • x)
  have hsym (f g : FermionHilbertL2 n) : inner ℂ (R f) g = inner ℂ f (R g) :=
    coulombFormResolvent_inner m Y n f g
  have hcalc (f : FermionHilbertL2 n) :
      inner ℂ (f + (a : ℂ) • R f) x - inner ℂ (R f) y =
        inner ℂ f x - inner ℂ f (R (y - (a : ℂ) • x)) := by
    have hr : R (y - (a : ℂ) • x) = R y - (a : ℂ) • R x := by
      rw [map_sub, map_smul]
    calc
      _ = inner ℂ f x + (a : ℂ) * inner ℂ (R f) x - inner ℂ (R f) y := by
        rw [inner_add_left, inner_smul_left, Complex.conj_ofReal]
      _ = inner ℂ f x - (inner ℂ f (R y) - (a : ℂ) * inner ℂ f (R x)) := by
        rw [hsym f x, hsym f y]
        ring
      _ = _ := by rw [hr, inner_sub_right, inner_smul_right]
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro f
    apply sub_eq_zero.mp
    rw [← hcalc]
    apply h
    exact mem_coulombHamiltonian_graph.mpr (by rw [add_sub_cancel_right])
  · intro hx u v huv
    have hu : u = R (v - (a : ℂ) • u) := mem_coulombHamiltonian_graph.mp huv
    let f := v - (a : ℂ) • u
    have hv : v = f + (a : ℂ) • R f := by rw [← hu]; exact (sub_add_cancel _ _).symm
    rw [hv, hu, hcalc, ← hx, sub_self]

set_option maxHeartbeats 1200000 in
/-- The graph is exactly the weak operator equation of the unshifted Coulomb form. -/
theorem coulombHamiltonian_graph_iff_form (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) (y : FermionHilbertL2 n) :
    (formEmbedding n u, y) ∈ (coulombHamiltonian m Y n).graph ↔
      ∀ v : sobolevGraphClosure n,
        closedShiftedElectronicPair m Y n (coulombFormShift m n) v u +
          (nuclearEnergyShift m Y n : ℂ) * inner ℂ (formEmbedding n v) (formEmbedding n u) =
          inner ℂ (formEmbedding n v) y := by
  let f := y - (nuclearEnergyShift m Y n : ℂ) • formEmbedding n u
  rw [mem_coulombHamiltonian_graph]
  change formEmbedding n u = formEmbedding n (coulombWeakSolution m Y n f) ↔ _
  rw [Function.Injective.eq_iff (formEmbedding_injective n)]
  have hf (v : sobolevGraphClosure n) :
      inner ℂ (formEmbedding n v) f = inner ℂ (formEmbedding n v) y -
        (nuclearEnergyShift m Y n : ℂ) * inner ℂ (formEmbedding n v) (formEmbedding n u) := by
    dsimp only [f]
    rw [inner_sub_right (𝕜 := ℂ) (formEmbedding n v) y
      ((nuclearEnergyShift m Y n : ℂ) • formEmbedding n u),
      inner_smul_right (𝕜 := ℂ) (formEmbedding n v) (formEmbedding n u)]
  constructor
  · intro h v
    have heq : closedShiftedElectronicPair m Y n (coulombFormShift m n) v u =
        inner ℂ (formEmbedding n v) f := by
      rw [h]
      exact coulombWeakSolution_spec m Y n f v
    rw [heq, hf, sub_add_cancel]
  · intro h
    apply coulombWeakSolution_unique m Y n f u
    intro v
    rw [hf, eq_sub_iff_add_eq]
    exact h v

end Isomerization
