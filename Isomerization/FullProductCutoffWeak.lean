import Isomerization.FullProductMultipliers
import Isomerization.FullDecoupledForm

open MeasureTheory Filter
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Isomerization

set_option maxHeartbeats 1600000

variable {n : ℕ}
variable (S : Finset (Fin n)) (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
  (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
  {A D L : ℝ} (hA : ∀ x, ‖f x‖ ≤ A)
  (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)
  (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L)

theorem fullProductAmbientEmbedding_cutoff (u : fullProductFormDomain S) :
    fullProductAmbientEmbedding S (fullProductScalarMultiplier S f hf hperm hA hD u) =
      ambientCutoffPhysical f hf hA (fullProductAmbientEmbedding S u) := by
  simp only [fullProductAmbientEmbedding_eq_ambientJetValues, fullProductScalarMultiplier_val,
    ambientJetValues_cutoff]

theorem fullProductGraphInner_cutoff_commutator (w u : fullProductFormDomain S) :
    let F := fullProductScalarMultiplier S f hf hperm hA hD
    inner ℂ w (F u) - inner ℂ (F w) u =
      inner ℂ (fullProductAmbientEmbedding S w) (ambientCutoffResidual f hf hD hL u.val) := by
  change inner ℂ w.val (fullProductScalarMultiplier S f hf hperm hA hD u).val -
    inner ℂ (fullProductScalarMultiplier S f hf hperm hA hD w).val u.val = _
  simp only [fullProductScalarMultiplier_val, fullProductAmbientEmbedding_eq_ambientJetValues]
  exact ambientCutoffJet_inner_commutator f hf hA hD hL w.val u.val
    (fullProductFormDomain_directionalDerivativeGraph S w)
    (fullProductFormDomain_directionalDerivativeGraph S u)

private theorem fullProductMassPair_cutoff (w u : fullProductFormDomain S) :
    let F := fullProductScalarMultiplier S f hf hperm hA hD
    fullProductMassPair S w (F u) = fullProductMassPair S (F w) u := by
  simp only [fullProductMassPair_apply]
  change inner ℂ (fullProductAmbientEmbedding S w)
    (fullProductAmbientEmbedding S (fullProductScalarMultiplier S f hf hperm hA hD u)) =
      inner ℂ (fullProductAmbientEmbedding S (fullProductScalarMultiplier S f hf hperm hA hD w))
        (fullProductAmbientEmbedding S u)
  rw [fullProductAmbientEmbedding_cutoff, fullProductAmbientEmbedding_cutoff]
  exact ambientCutoffPhysical_inner f hf hA _ _

private theorem fullDecoupledPotentialPair_cutoff (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (w u : fullProductFormDomain S) :
    let F := fullProductScalarMultiplier S f hf hperm hA hD
    fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S w (F u) =
      fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S (F w) u := by
  let F := fullProductScalarMultiplier S f hf hperm hA hD
  let V := fullDecoupledPotentialPair m₁ Y₁ m₂ Y₂ S
  let P := fun a : fullProductFormDomain S × fullProductFormDomain S =>
    V a.1 (F a.2) = V (F a.1) a.2
  change P (w, u)
  refine ((fullProductCoreToClosure_denseRange S).prodMap
    (fullProductCoreToClosure_denseRange S)).induction_on (p := P) (w, u) ?_ ?_
  · exact isClosed_eq ((V.continuous.comp continuous_fst).clm_apply
      (F.continuous.comp continuous_snd))
      ((V.continuous.comp (F.continuous.comp continuous_fst)).clm_apply continuous_snd)
  · rintro ⟨φ, ψ⟩
    change V (fullProductCoreToClosure S φ) (F (fullProductCoreToClosure S ψ)) =
      V (F (fullProductCoreToClosure S φ)) (fullProductCoreToClosure S ψ)
    simp only [F, V, fullProductScalarMultiplier_core, fullDecoupledPotentialPair_core,
      decoupledPotentialPair, decoupledPotentialPairDensity, fullProductCoreMultiplier_val,
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    congr 1
    funext s
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring

/-- The real Coulomb multipliers and the energy shift commute with the
localized state, so the exact closed decoupled commutator is kinetic. -/
theorem fullDecoupledAtEnergyPair_cutoff_commutator (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (E : ℝ) (w u : fullProductFormDomain S) :
    let F := fullProductScalarMultiplier S f hf hperm hA hD
    let Q := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
    Q w (F u) - Q (F w) u =
      inner ℂ (fullProductAmbientEmbedding S w) (ambientCutoffResidual f hf hD hL u.val) := by
  simp only [fullDecoupledAtEnergyPair_apply]
  rw [fullProductMassPair_cutoff, fullDecoupledPotentialPair_cutoff,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact fullProductGraphInner_cutoff_commutator S f hf hperm hA hD hL w u

/-- Localize the actual decoupled weak equation on the full product graph. -/
theorem fullDecoupledAtEnergyPair_cutoff_weak (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (E : ℝ) (u : fullProductFormDomain S)
    (t : FermionAmbientL2 n)
    (hweak : ∀ w : fullProductFormDomain S, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w u =
      inner ℂ (fullProductAmbientEmbedding S w) t)
    (w : fullProductFormDomain S) :
    fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (fullProductScalarMultiplier S f hf hperm hA hD u) =
      inner ℂ (fullProductAmbientEmbedding S w)
        (ambientCutoffPhysical f hf hA t + ambientCutoffResidual f hf hD hL u.val) := by
  have h := fullDecoupledAtEnergyPair_cutoff_commutator S f hf hperm hA hD hL m₁ Y₁ m₂ Y₂ E w u
  dsimp only at h
  rw [hweak, fullProductAmbientEmbedding_cutoff, ← ambientCutoffPhysical_inner] at h
  rw [inner_add_right, ← h]
  abel

/-- The localized weak error is bounded in the physical norm of the test. -/
theorem fullDecoupledAtEnergyPair_cutoff_weak_residual_le
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (E : ℝ) (u : fullProductFormDomain S) (t : FermionAmbientL2 n)
    (hweak : ∀ w : fullProductFormDomain S, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w u =
      inner ℂ (fullProductAmbientEmbedding S w) t)
    (w : fullProductFormDomain S) :
    ‖fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w (fullProductScalarMultiplier S f hf hperm hA hD u) -
      inner ℂ (fullProductAmbientEmbedding S w) (ambientCutoffPhysical f hf hA t)‖ ≤
      ‖fullProductAmbientEmbedding S w‖ * ‖ambientCutoffResidual f hf hD hL u.val‖ := by
  rw [fullDecoupledAtEnergyPair_cutoff_weak S f hf hperm hA hD hL m₁ Y₁ m₂ Y₂ E u t hweak,
    inner_add_right, add_sub_cancel_left]
  exact norm_inner_le_norm _ _

/-- A supported cutoff puts the solution in the Dirichlet graph, with the
same exact weak equation against every supported test. -/
theorem fullDecoupledAtEnergyPair_cutoff_dirichlet_weak
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (E : ℝ) (Ω : Set (Positions n)) (hsupp : ∀ x, f x ≠ 0 → x ∈ Ω)
    (u : fullProductFormDomain S) (t : FermionAmbientL2 n)
    (hweak : ∀ w : fullProductFormDomain S, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w u =
      inner ℂ (fullProductAmbientEmbedding S w) t) :
    ∃ v : fullProductDirichletFormDomain S Ω,
      v.val = fullProductScalarMultiplier S f hf hperm hA hD u ∧
      ∀ w : fullProductDirichletFormDomain S Ω,
        fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w.val v.val =
          inner ℂ (fullProductAmbientEmbedding S w.val)
            (ambientCutoffPhysical f hf hA t + ambientCutoffResidual f hf hD hL u.val) := by
  let v : fullProductDirichletFormDomain S Ω :=
    ⟨fullProductScalarMultiplier S f hf hperm hA hD u,
      fullProductScalarMultiplier_mem_fullProductDirichletFormDomain
        S f hf hperm hA hD Ω hsupp u⟩
  exact ⟨v, rfl, fun w =>
    fullDecoupledAtEnergyPair_cutoff_weak S f hf hperm hA hD hL m₁ Y₁ m₂ Y₂ E u t hweak w.val⟩

end Isomerization
