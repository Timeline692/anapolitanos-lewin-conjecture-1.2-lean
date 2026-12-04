import Isomerization.FullProductFormDomain
import Isomerization.AmbientCutoffCommutator

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

theorem fullProductAmbientEmbedding_eq_ambientJetValues (S : Finset (Fin n)) (u : fullProductFormDomain S) :
    fullProductAmbientEmbedding S u = ambientJetValues n u.val := by
  apply PiLp.ext
  intro s
  simp only [fullProductAmbientEmbedding_apply, ambientJetValues_apply]

/-- The block-antisymmetric smooth core supported in a prescribed set. -/
def fullProductCoreSupportedIn (S : Finset (Fin n)) (Ω : Set (Positions n)) :
    Submodule ℂ (FullProductFormCore S) where
  carrier := {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ Ω}
  zero_mem' := fun _ _ h => (h rfl).elim
  add_mem' := by
    intro ψ φ hψ hφ s x hx
    by_contra! hOut
    have h₁ : ψ.val s x = 0 := by by_contra! h; exact hOut (hψ s x h)
    have h₂ : φ.val s x = 0 := by by_contra! h; exact hOut (hφ s x h)
    apply hx
    change ψ.val s x + φ.val s x = 0
    rw [h₁, h₂, add_zero]
  smul_mem' := by
    intro a ψ hψ s x hx
    apply hψ s x
    intro hz
    apply hx
    change a • ψ.val s x = 0
    rw [hz, smul_zero]

/-- Dirichlet form space defined by closure of the supported product core. -/
def fullProductDirichletFormDomain (S : Finset (Fin n)) (Ω : Set (Positions n)) :
    Submodule ℂ (fullProductFormDomain S) :=
  ((fullProductCoreSupportedIn S Ω).map (fullProductCoreToClosure S)).topologicalClosure

theorem fullProductDirichletFormDomain_carrier (S : Finset (Fin n)) (Ω : Set (Positions n)) :
    (fullProductDirichletFormDomain S Ω : Set (fullProductFormDomain S)) =
      closure (fullProductCoreToClosure S '' {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ Ω}) := by
  rw [fullProductDirichletFormDomain, Submodule.topologicalClosure_coe, Submodule.map_coe]
  rfl

section Multiplier

variable (S : Finset (Fin n)) (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
  (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
  {A D : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)

/-- The core product rule preserves antisymmetry under block permutations. -/
def fullProductCoreMultiplier : FullProductFormCore S →ₗ[ℂ] FullProductFormCore S where
  toFun ψ := ⟨localizeSpinor f ψ.val, by
    refine ⟨?_, localizeSpinor_smooth hf ψ.property.2⟩
    intro p hp s x
    change f (x ∘ p) • ψ.val (s ∘ p) (x ∘ p) =
      ((p.sign : ℤ) : ℂ) • (f x • ψ.val s x)
    rw [hperm p hp x, ψ.property.1 p hp s x]
    exact smul_comm (f x) ((p.sign : ℤ) : ℂ) (ψ.val s x)⟩
  map_add' ψ φ := by
    apply Subtype.ext
    funext s x
    exact smul_add (f x) (ψ.val s x) (φ.val s x)
  map_smul' a ψ := by
    apply Subtype.ext
    funext s x
    exact smul_comm (f x) a (ψ.val s x)

@[simp] theorem fullProductCoreMultiplier_val (ψ : FullProductFormCore S) (s : Spins n) (x : Positions n) :
    (fullProductCoreMultiplier S f hf hperm ψ).val s x = f x • ψ.val s x := rfl

private theorem fderiv_fullProductCoreMultiplier (ψ : FullProductFormCore S)
    (s : Spins n) (x : Positions n) (i : Fin n) (j : Fin 3) :
    fderiv ℝ ((fullProductCoreMultiplier S f hf hperm ψ).val s) x (coordinateDirection i j) =
      f x • fderiv ℝ (ψ.val s) x (coordinateDirection i j) + cutoffSlope f i j x • ψ.val s x := by
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.fun_smul
    (((ψ.property.2 s).1.differentiable (by simp) x).hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => f y • ψ.val s y) x (coordinateDirection i j) = _
  rw [h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rfl

private theorem ambientCutoffJet_fullProductCore (ψ : FullProductFormCore S) :
    ambientCutoffJet f hf hA hD (fullProductCoreGraph S ψ) =
      fullProductCoreGraph S (fullProductCoreMultiplier S f hf hperm ψ) := by
  apply PiLp.ext
  rintro ⟨s, _ | ⟨i, j⟩⟩
  · rw [ambientCutoffJet_mass]
    apply Lp.ext
    filter_upwards [scalarMultiplierL2_ae f hf.continuous hA (fullProductCoreGraph S ψ (s, none)),
      fullProductCoreGraph_massEntry S ψ s,
      fullProductCoreGraph_massEntry S (fullProductCoreMultiplier S f hf hperm ψ) s] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, fullProductCoreMultiplier_val]
  · rw [ambientCutoffJet_deriv]
    apply Lp.ext
    let V := scalarMultiplierL2 f hf.continuous hA (fullProductCoreGraph S ψ (s, some (i, j)))
    let W := scalarMultiplierL2 (cutoffSlope f i j) (cutoffSlope_contDiff hf i j).continuous
      (fun x => hD x i j) (fullProductCoreGraph S ψ (s, none))
    change ((V + W : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] _
    filter_upwards [Lp.coeFn_add V W,
      scalarMultiplierL2_ae f hf.continuous hA (fullProductCoreGraph S ψ (s, some (i, j))),
      scalarMultiplierL2_ae (cutoffSlope f i j) (cutoffSlope_contDiff hf i j).continuous
        (fun x => hD x i j) (fullProductCoreGraph S ψ (s, none)),
      fullProductCoreGraph_massEntry S ψ s, fullProductCoreGraph_derivativeEntry S ψ s i j,
      fullProductCoreGraph_derivativeEntry S (fullProductCoreMultiplier S f hf hperm ψ) s i j]
        with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.add_apply, show V x = _ from h₂, show W x = _ from h₃,
      h₄, h₅, h₆, fderiv_fullProductCoreMultiplier]

/-- Multiplication on the complete full product graph, with the ambient
first-order product rule on the graph jet. -/
def fullProductScalarMultiplier : fullProductFormDomain S →L[ℂ] fullProductFormDomain S :=
  ((ambientCutoffJet f hf hA hD).comp (Submodule.subtypeL (fullProductFormDomain S))).codRestrict
    (fullProductFormDomain S) fun u => by
      refine (fullProductCoreToClosure_denseRange S).induction_on
        (p := fun v => ambientCutoffJet f hf hA hD v.val ∈ fullProductFormDomain S) u ?_ ?_
      · exact (Submodule.isClosed_topologicalClosure _).preimage
          ((ambientCutoffJet f hf hA hD).continuous.comp continuous_subtype_val)
      · intro ψ
        rw [fullProductCoreToClosure_val, ambientCutoffJet_fullProductCore S f hf hperm hA hD]
        exact (fullProductCoreToClosure S (fullProductCoreMultiplier S f hf hperm ψ)).property

theorem fullProductScalarMultiplier_val (u : fullProductFormDomain S) :
    (fullProductScalarMultiplier S f hf hperm hA hD u).val = ambientCutoffJet f hf hA hD u.val := rfl

theorem fullProductScalarMultiplier_core (ψ : FullProductFormCore S) :
    fullProductScalarMultiplier S f hf hperm hA hD (fullProductCoreToClosure S ψ) =
      fullProductCoreToClosure S (fullProductCoreMultiplier S f hf hperm ψ) :=
  Subtype.ext (ambientCutoffJet_fullProductCore S f hf hperm hA hD ψ)

theorem fullProductScalarMultiplier_ambientEmbedding_ae (u : fullProductFormDomain S) (s : Spins n) :
    (fullProductAmbientEmbedding S (fullProductScalarMultiplier S f hf hperm hA hD u) s :
      Positions n → ℂ) =ᵐ[volume] fun x => f x • fullProductAmbientEmbedding S u s x := by
  simp only [fullProductAmbientEmbedding_apply, fullProductScalarMultiplier_val, ambientCutoffJet_mass]
  exact scalarMultiplierL2_ae f hf.continuous hA (u.val (s, none))

theorem fullProductScalarMultiplier_mem_fullProductDirichletFormDomain
    (Ω : Set (Positions n)) (hsupp : ∀ x, f x ≠ 0 → x ∈ Ω) (u : fullProductFormDomain S) :
    fullProductScalarMultiplier S f hf hperm hA hD u ∈ fullProductDirichletFormDomain S Ω := by
  refine (fullProductCoreToClosure_denseRange S).induction_on
    (p := fun v => fullProductScalarMultiplier S f hf hperm hA hD v ∈ fullProductDirichletFormDomain S Ω) u
    ((Submodule.isClosed_topologicalClosure _).preimage
      (fullProductScalarMultiplier S f hf hperm hA hD).continuous) ?_
  intro ψ
  rw [fullProductScalarMultiplier_core]
  refine Submodule.le_topologicalClosure _ ⟨_, ?_, rfl⟩
  intro s x hx
  apply hsupp x
  intro hz
  apply hx
  rw [fullProductCoreMultiplier_val, hz, zero_smul]

end Multiplier

end Isomerization
