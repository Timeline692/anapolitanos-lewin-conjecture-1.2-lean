import Isomerization.DerivativeCore
import Isomerization.FormMetric

open Set

noncomputable section

namespace Isomerization

private theorem graphEntryPair_mem_closure {n : ℕ} (u : sobolevGraphClosure n)
    (s : Spins n) (i : Fin n) (j : Fin 3) :
    (u.val (s, none), u.val (s, some (i, j))) ∈
      closure (directionalDerivativeGraph n (coordinateDirection i j)) := by
  let p (z : SobolevJet n) : SpinorL2 n × SpinorL2 n :=
    (z (s, none), z (s, some (i, j)))
  have hp : Continuous p :=
    (PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) (s, none)).prodMk
      (PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) (s, some (i, j)))
  have hu : u.val ∈ closure (LinearMap.range (formCoreGraph n) : Set (SobolevJet n)) :=
    u.property
  apply closure_mono _ (mem_closure_image hp.continuousAt hu)
  rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
  exact ⟨ψ.val s, (ψ.property.2 s).1, (ψ.property.2 s).2, rfl⟩

/-- Values determine the entire closed jet. This identifies the complete graph
with a subspace of the physical L² space, including uniqueness of the derivatives. -/
theorem sobolevGraphClosure_zero_of_values_zero {n : ℕ} (u : sobolevGraphClosure n)
    (hu : ∀ s : Spins n, u.val (s, none) = 0) : u = 0 := by
  apply Subtype.ext
  apply PiLp.ext
  rintro ⟨s, _ | ⟨i, j⟩⟩
  · exact hu s
  · have hp := graphEntryPair_mem_closure u s i j
    rw [hu s] at hp
    exact directionalDerivative_closable n (coordinateDirection i j) _ hp

theorem sobolevGraphClosure_values_injective (n : ℕ) :
    Function.Injective (fun (u : sobolevGraphClosure n) (s : Spins n) => u.val (s, none)) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply sobolevGraphClosure_zero_of_values_zero
  intro s
  change u.val (s, none) - v.val (s, none) = 0
  exact sub_eq_zero.mpr (congrFun huv s)

end Isomerization
