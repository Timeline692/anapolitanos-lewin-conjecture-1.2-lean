import Isomerization.FermionDensity
import Isomerization.GraphClosure

open MeasureTheory Set

noncomputable section

namespace Isomerization

private def graphValues (n : ℕ) : sobolevGraphClosure n →L[ℂ] FermionAmbientL2 n where
  toFun u := WithLp.toLp 2 (fun s => u.val (s, none))
  map_add' _ _ := PiLp.ext (fun _ => rfl)
  map_smul' _ _ := PiLp.ext (fun _ => rfl)
  cont := (PiLp.continuous_toLp 2 (fun _ : Spins n => SpinorL2 n)).comp (continuous_pi fun s =>
    (PiLp.continuous_apply 2 (fun _ : JetIndex n => SpinorL2 n) (s, none)).comp
      continuous_subtype_val)

private theorem graphValues_core {n : ℕ} (ψ : FermionFormCore n) :
    graphValues n (formCoreToClosure n ψ) = (fermionCoreToL2 n ψ).val := by
  apply PiLp.ext
  intro s
  apply Lp.ext
  exact (formCoreGraph_massEntry ψ s).trans (fermionCoreToL2_coe ψ s).symm

/-- The physical spin-summed L² value of a completed fermionic form state. -/
def formEmbedding (n : ℕ) : sobolevGraphClosure n →L[ℂ] FermionHilbertL2 n :=
  (graphValues n).codRestrict (fermionL2Submodule n) fun u => by
    refine (formCoreToClosure_denseRange n).induction_on
      (p := fun v => graphValues n v ∈ fermionL2Submodule n) u ?_ ?_
    · exact (isClosed_fermionL2Submodule n).preimage (graphValues n).continuous
    · intro ψ
      rw [graphValues_core]
      exact (fermionCoreToL2 n ψ).property

theorem formEmbedding_injective (n : ℕ) : Function.Injective (formEmbedding n) := by
  intro u v h
  apply sobolevGraphClosure_values_injective n
  funext s
  exact congrArg (fun z : FermionHilbertL2 n => z.val s) h

theorem formEmbedding_core {n : ℕ} (ψ : FermionFormCore n) :
    formEmbedding n (formCoreToClosure n ψ) = fermionCoreToL2 n ψ :=
  Subtype.ext (graphValues_core ψ)

theorem formEmbedding_denseRange (n : ℕ) : DenseRange (formEmbedding n) := by
  intro u
  apply closure_mono _ (fermionCoreToL2_denseRange n u)
  rintro _ ⟨ψ, rfl⟩
  exact ⟨formCoreToClosure n ψ, formEmbedding_core ψ⟩

end Isomerization
