import Isomerization.GroundDipoleSourceTail

open MeasureTheory Filter

noncomputable section

namespace Isomerization

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The physical representatives of the dipole sources give a bounded
linear map on the product-ground coefficient space. -/
theorem exists_groundDipoleSourceContinuousLinearMap
    (S : Finset (Fin n)) (c : Positions n) (e d₁ d₂ : Spatial)
    (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (W : PiLp 2 (fun _ : ι => ℂ) → FermionAmbientL2 n)
    (hW : ∀ z s, (W z s : Positions n → ℂ) =ᵐ[volume]
      groundDipoleSourceSpinor S c e d₁ d₂ Finset.univ (fun i => z i) u v s)
    {M : ℝ} (hM : 0 ≤ M) (hNorm : ∀ z, ‖W z‖ ≤ M * ‖z‖) :
    ∃ F : PiLp 2 (fun _ : ι => ℂ) →L[ℂ] FermionAmbientL2 n, (∀ z, F z = W z) ∧ ‖F‖ ≤ M := by
  let A : PiLp 2 (fun _ : ι => ℂ) →ₗ[ℂ] FermionAmbientL2 n :=
    { toFun := W
      map_add' := fun z w => by
        apply PiLp.ext
        intro s
        apply Lp.ext
        filter_upwards [hW (z + w) s, hW z s, hW w s, Lp.coeFn_add (W z s) (W w s)] with x h₁ h₂ h₃ h₄
        change W (z + w) s x = (W z s + W w s) x
        rw [h₁, h₄, Pi.add_apply, h₂, h₃]
        simp only [groundDipoleSourceSpinor, PiLp.add_apply, add_mul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun a z => by
        apply PiLp.ext
        intro s
        apply Lp.ext
        filter_upwards [hW (a • z) s, hW z s, Lp.coeFn_smul a (W z s)] with x h₁ h₂ h₃
        change W (a • z) s x = (a • W z s) x
        rw [h₁, h₃, Pi.smul_apply, h₂]
        simp only [groundDipoleSourceSpinor, PiLp.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum]
        ring }
  let F := A.mkContinuous M hNorm
  exact ⟨F, fun _ => rfl, ContinuousLinearMap.opNorm_le_bound _ hM hNorm⟩

end Isomerization
