import Isomerization.GroundCubicAngularFlow
import Isomerization.JointQuadrupoleComparison

open scoped BigOperators Matrix Matrix.Norms.Elementwise

noncomputable section
namespace Isomerization

/-- Negation preserves the weighted angular eigenvalue and reverses both
orbit derivatives. -/
def AngularFlowEigenfunction.neg {G κ : Type*} [Group G] [TopologicalSpace G] [Fintype κ]
    {flow : κ → ℝ → G} {w : κ → ℝ} {eigenvalue : ℝ} {f : G → ℝ}
    (h : AngularFlowEigenfunction flow w eigenvalue f) :
    AngularFlowEigenfunction flow w eigenvalue (fun x => -f x) := by
  refine ⟨fun k x => -h.d₁ k x, fun k x => -h.d₂ k x, h.continuous_f.neg,
    fun k => (h.continuous_d₁ k).neg, fun k => (h.continuous_d₂ k).neg,
    fun k x => (h.first k x).neg, fun k x => (h.second k x).neg, ?_⟩
  intro x
  simp only [mul_neg, Finset.sum_neg_distrib, h.eigen, neg_mul, neg_neg]

open SpatialSO3

local notation "M" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Frames" => SpatialSO3 × SpatialSO3

private theorem exists_referenceNegative_on_negative_component
    {κ : Type*} [Fintype κ] (F : M →L[ℝ] M →L[ℝ] ℝ) (D E : κ → M)
    (hD : ∀ i, (D i)ᵀ = D i) (hTD : ∀ i, (D i).trace = 0)
    (hE : ∀ i, (E i)ᵀ = E i) (hTE : ∀ i, (E i).trace = 0)
    {H : Frames → ℝ} {eigenvalue : ℝ}
    (hH : AngularFlowEigenfunction quadrupoleAngularFlow quadrupoleAngularWeight eigenvalue H)
    (hOrder : eigenvalue < 4) (U₀ : Frames) (hInitial : H U₀ < 0)
    (hRef : ∃ W, jointQuadrupoleAngular F D E W ≠ 0) :
    ∃ U, JoinedIn {V | H V < 0} U₀ U ∧ jointQuadrupoleAngular F D E U < 0 := by
  simpa only [neg_pos] using exists_referenceNegative_of_lt_angularEigenvalue F D E hD hTD hE hTE
    hH.neg hOrder U₀ (neg_pos.mpr hInitial) hRef

set_option maxHeartbeats 2500000 in
/-- A negative component of the exact rotated `r⁻³` or `r⁻⁴` ground-space
coefficient contains a negative orientation of the `(2,2)` reference. -/
theorem groundRotatedLowerMoment_exists_referenceNegative
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ) (e : Spatial) (he : ‖e‖ = 1)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (hk : k = 2 ∨ k = 3)
    (F : M →L[ℝ] M →L[ℝ] ℝ) (D E : κ → M)
    (hD : ∀ i, (D i)ᵀ = D i) (hTD : ∀ i, (D i).trace = 0)
    (hE : ∀ i, (E i)ᵀ = E i) (hTE : ∀ i, (E i).trace = 0)
    (hRef : ∃ W, jointQuadrupoleAngular F D E W ≠ 0) (U₀ : Frames) :
    let H (U : Frames) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' e k).re
    H U₀ < 0 → ∃ U, JoinedIn {V | H V < 0} U₀ U ∧ jointQuadrupoleAngular F D E U < 0 := by
  intro H hInitial
  rcases hk with rfl | rfl
  · exact exists_referenceNegative_on_negative_component F D E hD hTD hE hTE
      (bodyFrameMultipoleMatrixCoefficient_second_flowEigenfunction_of_ground
        m ν Z₁ Z₂ S u v z z' e h₁ h₂ hNeutral₁ hNeutral₂ hu hv) (by norm_num) U₀ hInitial hRef
  · exact exists_referenceNegative_on_negative_component F D E hD hTD hE hTE
      (bodyFrameMultipoleMatrixCoefficient_third_flowEigenfunction_of_ground
        m ν Z₁ Z₂ S u v z z' e he h₁ h₂ hNeutral₁ hNeutral₂ hu hv) (by norm_num) U₀ hInitial hRef

private theorem exists_linearTest_ne_zero (Q : M) (hQ : Q ≠ 0) :
    ∃ L : M →ₗ[ℝ] ℝ, L Q ≠ 0 := by
  by_contra! h
  exact hQ ((Module.forall_dual_apply_eq_zero_iff ℝ Q).mp h)

set_option maxHeartbeats 2500000 in
/-- At the fixed laboratory axis, each negative lower-order component meets
the negative region of the product reference of two nonzero quadrupoles. -/
theorem groundRotatedLowerMoment_exists_productReferenceNegative
    {n : ℕ} {ι : Type*} [Fintype ι]
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
    (S : Finset (Fin n)) (u : ι → sobolevGraphClosure S.card) (v : ι → sobolevGraphClosure (n - S.card))
    (z z' : ι → ℂ)
    (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
    (hNeutral₁ : S.card = (nuclearFragment m ν false).electrons)
    (hNeutral₂ : n - S.card = (nuclearFragment m ν true).electrons)
    (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
    (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))
    (k : Fin 6) (hk : k = 2 ∨ k = 3)
    (Q P : M) (hQS : Qᵀ = Q) (hQT : Q.trace = 0) (hQ : Q ≠ 0)
    (hPS : Pᵀ = P) (hPT : P.trace = 0) (hP : P ≠ 0) (U₀ : Frames) :
    let H (U : Frames) :=
      (bodyFrameMultipoleMatrixCoefficient m ν
        (rotateConfiguration (nuclearFragment m ν false) (toIsometry U.1) Z₁)
        (rotateConfiguration (nuclearFragment m ν true) (toIsometry U.2) Z₂) S
        (fun i => rotateClosedForm S.card (toIsometry U.1) (u i))
        (fun i => rotateClosedForm (n - S.card) (toIsometry U.2) (v i)) z z' thirdAxis.val k).re
    H U₀ < 0 → ∃ U, JoinedIn {V | H V < 0} U₀ U ∧
      coulombQuadrupoleBilinear thirdAxis.val (rotateQuadrupole U.1 Q) (rotateQuadrupole U.2 P) < 0 := by
  intro H hInitial
  have he : ‖thirdAxis.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using thirdAxis.property
  obtain ⟨L, hL⟩ := exists_linearTest_ne_zero Q hQ
  obtain ⟨R, hR⟩ := exists_linearTest_ne_zero P hP
  let F := coulombQuadrupoleBilinear thirdAxis.val
  let D : Unit → M := fun _ => Q
  let E : Unit → M := fun _ => P
  have hRef : ∃ W, jointQuadrupoleAngular F D E W ≠ 0 :=
    jointQuadrupoleAngular_nonzero_of_linearTest D E (fun _ => hQS) (fun _ => hQT)
      (fun _ => hPS) (fun _ => hPT) L R (by simpa only [D, E, Fintype.sum_unique] using mul_ne_zero hL hR)
  obtain ⟨U, hJoined, hNegative⟩ := groundRotatedLowerMoment_exists_referenceNegative
    m ν Z₁ Z₂ S u v z z' thirdAxis.val he h₁ h₂ hNeutral₁ hNeutral₂ hu hv k hk
    F D E (fun _ => hQS) (fun _ => hQT) (fun _ => hPS) (fun _ => hPT) hRef U₀ hInitial
  exact ⟨U, hJoined, by simpa only [jointQuadrupoleAngular, Fintype.sum_unique, F, D, E] using hNegative⟩

end Isomerization
