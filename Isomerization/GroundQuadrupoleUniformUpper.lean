import Isomerization.AssignmentNeutralUniformFifth
import Isomerization.CompressedMomentSeparation
import Isomerization.RigidNeutralMolecularExpansion

open scoped BigOperators

noncomputable section
namespace Isomerization

set_option maxHeartbeats 8500000 in
/-- One true-energy inverse-fifth bound for every rotation of the physical
complete neutral ground bases and every vector whose two lower expectations vanish. -/
theorem exists_neutralMolecular_fixed_vector_fifth_upper_rigid_uniform
    (m : Molecule) (ν : Fin m.nuclei → Bool)
    (Q : ∀ a, Configuration (nuclearFragment m ν a))
    (hNuc₁ : 0 < (nuclearFragment m ν false).nuclei)
    (hNuc₂ : 0 < (nuclearFragment m ν true).nuclei)
    (hStrict : ∀ p : ElectronAllocation Bool m.electrons, p ≠ neutralFragmentAllocation m ν →
      (∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (nuclearFragment m ν a).electrons) <
        ∑ a, fragmentGroundEnergy (nuclearFragment m ν a) (Q a) (p.val a)) :
    ∃ σ : Fin m.electrons → Bool,
      clusterAssignmentAllocation σ = neutralFragmentAllocation m ν ∧
      (let S := electronicRegionIndices (some ∘ σ) false
       let m₁ := nuclearFragment m ν false
       let m₂ := nuclearFragment m ν true
       ∃ (h₁ : S.card = m₁.electrons) (h₂ : m.electrons - S.card = m₂.electrons),
         let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
         let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
         let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
         let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
         let E₀ := fullProductGroundEnergy m₁ (Q false) m₂ (Q true) S
         ∃ K r₀ : ℝ, 0 ≤ K ∧ 1 ≤ r₀ ∧ ∀ (A B : Spatial ≃ₗᵢ[ℝ] Spatial),
           let Z₁ := rotateConfiguration m₁ A (Q false)
           let Z₂ := rotateConfiguration m₂ B (Q true)
           let u (ij : I × J) := rotateClosedForm S.card A (coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1)
           let v (ij : I × J) := rotateClosedForm (m.electrons - S.card) B
             (coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2)
           ∀ (Y : Configuration m) (c : Bool → Spatial) (e : {e : Spatial // ‖e‖ = 1})
               (r : ℝ), r₀ ≤ r → c true - c false = r • e.val →
             nuclearFragmentConfiguration m Y ν false = translate m₁ (c false) Z₁ →
             nuclearFragmentConfiguration m Y ν true = translate m₂ (c true) Z₂ →
             ∀ (z : PiLp 2 (fun _ : I × J => ℂ)), ‖z‖ = 1 →
               let p (k : Fin 6) :=
                 (bodyFrameMultipoleMatrixCoefficient m ν Z₁ Z₂ S u v
                   (fun i => z i) (fun i => z i) e.val k).re
               p 2 = 0 → p 3 = 0 →
                 r ^ 5 * (groundEnergy m Y - E₀) ≤ p 4 + K / r) := by
  classical
  obtain ⟨σ, hσ, h₁, h₂, C, r₀, hC, hr₀, hExpansion⟩ :=
    exists_neutralMolecular_sixthOrder_expansion_rigid_uniform m ν Q hNuc₁ hNuc₂ hStrict
  let S := electronicRegionIndices (some ∘ σ) false
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let hb₁ := fragmentBindingCondition_of_le_charge m₁ (Q false) h₁.le
  let hb₂ := fragmentBindingCondition_of_le_charge m₂ (Q true) h₂.le
  let I := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₁ (Q false) S.card))
  let J := Fin (Module.finrank ℂ (coulombHamiltonianGroundEigenspace m₂ (Q true) (m.electrons - S.card)))
  let u (ij : I × J) := coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ ij.1
  let v (ij : I × J) := coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ ij.2
  have hn₁ : 0 < S.card := h₁.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν false hNuc₁
  have hn₂ : 0 < m.electrons - S.card :=
    h₂.symm ▸ nuclearFragment_electrons_pos_of_nuclei_pos m ν true hNuc₂
  have hu (i : I × J) : IsClosedFragmentGroundMinimizer m₁ (Q false) S.card (u i) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₁ (Q false) hb₁ i.1
  have hv (i : I × J) : IsClosedFragmentGroundMinimizer m₂ (Q true) (m.electrons - S.card) (v i) :=
    isClosedFragmentGroundMinimizer_coulombGroundBasisFormOfBinding m₂ (Q true) hb₂ i.2
  obtain ⟨M, hM, hPermanent⟩ :=
    exists_neutral_permanent_sixth_upper_rigid_uniform_of_lower_zero m ν σ (Q false) (Q true)
      u v hn₁ hn₂ h₁ h₂ hu hv
  refine ⟨σ, hσ, h₁, h₂, M + C, r₀, add_nonneg hM hC, hr₀, ?_⟩
  intro A B Z₁ Z₂ uA vB Y c e r hr hSep hY₁ hY₂ z hz p hp₂ hp₃
  obtain ⟨dispersion, hD, hBound⟩ := hExpansion A B
  have huA (i : I × J) : IsClosedFragmentGroundMinimizer m₁ Z₁ S.card (uA i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₁ (Q false) A (u i) (hu i)
  have hvB (i : I × J) : IsClosedFragmentGroundMinimizer m₂ Z₂ (m.electrons - S.card) (vB i) :=
    isClosedFragmentGroundMinimizer_rotateClosedForm m₂ (Q true) B (v i) (hv i)
  have h₅ : p 5 ≤ M := hPermanent A B Y c e.val e.property.le hY₁ hY₂ z hz.le hp₂ hp₃
  have hUpper := hBound.fixed_unit_rayleigh_upper_scaled_fifth_of_permanent_sixth_le
    hD hn₁ hn₂ huA hvB Y c e r hr hSep hY₁ hY₂ z hz hp₂ hp₃ h₅
  simpa only [Z₁, Z₂, fullProductGroundEnergy, fragmentGroundEnergy_rotate] using hUpper

/-- Convex mixing in each argument preserves an upper bound by a real bilinear pairing. -/
theorem le_bilinear_of_pairwise_upper_on_convexHull
    {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    (F : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ) {s : Set X} {t : Set Y} {x : X} {y : Y} {c : ℝ}
    (hx : x ∈ convexHull ℝ s) (hy : y ∈ convexHull ℝ t)
    (h : ∀ p ∈ s, ∀ q ∈ t, c ≤ F p q) : c ≤ F x y := by
  have hright (p : X) (hp : p ∈ s) : c ≤ F p y :=
    convexHull_min (h p hp) (convex_halfSpace_ge (F p).isLinear c) hy
  exact convexHull_min hright (convex_halfSpace_ge (F.flip y).isLinear c) hx

end Isomerization
