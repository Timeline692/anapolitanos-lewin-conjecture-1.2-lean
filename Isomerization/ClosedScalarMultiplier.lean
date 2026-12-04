import Isomerization.FormEmbedding
import Isomerization.IMS

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Multiplication by an invariant smooth scalar preserves the fermionic core. -/
def scalarMultiplierCore (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x) :
    FermionFormCore n →ₗ[ℂ] FermionFormCore n where
  toFun ψ := ⟨localizeSpinor f ψ.val, by
    refine ⟨?_, localizeSpinor_smooth hf ψ.property.2⟩
    intro p s x
    change f (x ∘ p) • ψ.val (s ∘ p) (x ∘ p) =
      (((p.sign : ℤ) : ℂ) • (f x • ψ.val s x))
    rw [hperm, ψ.property.1 p s x]
    exact smul_comm (f x) ((p.sign : ℤ) : ℂ) (ψ.val s x)⟩
  map_add' ψ φ := by
    apply Subtype.ext
    funext s x
    exact smul_add (f x) (ψ.val s x) (φ.val s x)
  map_smul' c ψ := by
    apply Subtype.ext
    funext s x
    exact smul_comm (f x) c (ψ.val s x)

@[simp] theorem scalarMultiplierCore_apply (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (ψ : FermionFormCore n) (s : Spins n) (x : Positions n) :
    (scalarMultiplierCore f hf hperm ψ).val s x = f x • ψ.val s x := rfl

theorem fderiv_scalarMultiplierCore (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)
    (ψ : FermionFormCore n) (s : Spins n) (x v : Positions n) :
    fderiv ℝ ((scalarMultiplierCore f hf hperm ψ).val s) x v =
      f x • fderiv ℝ (ψ.val s) x v + fderiv ℝ f x v • ψ.val s x := by
  have h := ((hf.differentiable (by simp) x).hasFDerivAt.fun_smul
    (((ψ.property.2 s).1.differentiable (by simp) x).hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => f y • ψ.val s y) x v = _
  rw [h, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply]

private theorem scalarMultiplier_memLp (f : Positions n → ℝ) (hf : AEStronglyMeasurable f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (u : SpinorL2 n) :
    MemLp (fun x => f x • u x) 2 volume := by
  apply (Lp.memLp u).of_le_mul (c := B)
    (hf.smul (Lp.aestronglyMeasurable u))
  exact Filter.Eventually.of_forall fun x =>
    (norm_smul (f x) (u x)).le.trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))

/-- Multiplication by a bounded measurable real function on one spin component. -/
def measurableScalarMultiplierL2 (f : Positions n → ℝ) (hf : AEStronglyMeasurable f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : SpinorL2 n →L[ℂ] SpinorL2 n := by
  let F (u : SpinorL2 n) := (scalarMultiplier_memLp f hf hB u).toLp (fun x => f x • u x)
  have hae (u : SpinorL2 n) : (F u : Positions n → ℂ) =ᵐ[volume] fun x => f x • u x :=
    (scalarMultiplier_memLp f hf hB u).coeFn_toLp
  let L : SpinorL2 n →ₗ[ℂ] SpinorL2 n :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [hae (u + v), hae u, hae v, Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)]
          with x h₁ h₂ h₃ h₄ h₅
        change F (u + v) x = (F u + F v) x
        rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [hae (c • u), hae u, Lp.coeFn_smul c u, Lp.coeFn_smul c (F u)]
          with x h₁ h₂ h₃ h₄
        change F (c • u) x = (c • F u) x
        rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply]
        exact smul_comm _ _ _ }
  exact L.mkContinuous B fun u => Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [hae u] with x hx
    change ‖F u x‖ ≤ B * ‖u x‖
    rw [hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))

theorem measurableScalarMultiplierL2_ae (f : Positions n → ℝ) (hf : AEStronglyMeasurable f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (u : SpinorL2 n) :
    (measurableScalarMultiplierL2 f hf hB u : Positions n → ℂ) =ᵐ[volume] fun x => f x • u x :=
  (scalarMultiplier_memLp f hf hB u).coeFn_toLp

theorem measurableScalarMultiplierL2_norm_le (f : Positions n → ℝ) (hf : AEStronglyMeasurable f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (u : SpinorL2 n) :
    ‖measurableScalarMultiplierL2 f hf hB u‖ ≤ B * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [measurableScalarMultiplierL2_ae f hf hB u] with x hx
  rw [hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- Bounded real pointwise multiplication on a single spin component. -/
def scalarMultiplierL2 (f : Positions n → ℝ) (hf : Continuous f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) : SpinorL2 n →L[ℂ] SpinorL2 n :=
  measurableScalarMultiplierL2 f hf.aestronglyMeasurable hB

theorem scalarMultiplierL2_ae (f : Positions n → ℝ) (hf : Continuous f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (u : SpinorL2 n) :
    (scalarMultiplierL2 f hf hB u : Positions n → ℂ) =ᵐ[volume] fun x => f x • u x :=
  measurableScalarMultiplierL2_ae f hf.aestronglyMeasurable hB u

theorem scalarMultiplierL2_norm_le (f : Positions n → ℝ) (hf : Continuous f)
    {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (u : SpinorL2 n) :
    ‖scalarMultiplierL2 f hf hB u‖ ≤ B * ‖u‖ :=
  measurableScalarMultiplierL2_norm_le f hf.aestronglyMeasurable hB u

section Graph

variable (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f) {B D : ℝ}
  (hB : ∀ x, ‖f x‖ ≤ B)
  (hD : ∀ x i j, ‖fderiv ℝ f x (coordinateDirection i j)‖ ≤ D)

private def scalarMultiplierJetComponent : JetIndex n → (SobolevJet n →L[ℂ] SpinorL2 n)
  | (s, none) => (scalarMultiplierL2 f hf.continuous hB).comp
      (PiLp.proj 2 (fun _ : JetIndex n => SpinorL2 n) (s, none))
  | (s, some (i, j)) => (scalarMultiplierL2 f hf.continuous hB).comp
      (PiLp.proj 2 (fun _ : JetIndex n => SpinorL2 n) (s, some (i, j))) +
      (scalarMultiplierL2 (fun x => fderiv ℝ f x (coordinateDirection i j))
        ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) (fun x => hD x i j)).comp
        (PiLp.proj 2 (fun _ : JetIndex n => SpinorL2 n) (s, none))

private def scalarMultiplierJet : SobolevJet n →L[ℂ] SobolevJet n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : JetIndex n => SpinorL2 n)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (scalarMultiplierJetComponent f hf hB hD))

private theorem scalarMultiplierJet_mass_ae (u : SobolevJet n) (s : Spins n) :
    (scalarMultiplierJet f hf hB hD u (s, none) : Positions n → ℂ) =ᵐ[volume]
      fun x => f x • u (s, none) x :=
  scalarMultiplierL2_ae f hf.continuous hB (u (s, none))

private theorem scalarMultiplierJet_derivative_ae (u : SobolevJet n) (s : Spins n)
    (i : Fin n) (j : Fin 3) :
    (scalarMultiplierJet f hf hB hD u (s, some (i, j)) : Positions n → ℂ) =ᵐ[volume]
      fun x => f x • u (s, some (i, j)) x + fderiv ℝ f x (coordinateDirection i j) • u (s, none) x := by
  let a := scalarMultiplierL2 f hf.continuous hB (u (s, some (i, j)))
  let df (x : Positions n) := fderiv ℝ f x (coordinateDirection i j)
  let hdf : Continuous df := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  let b := scalarMultiplierL2 df hdf (fun x => hD x i j) (u (s, none))
  change ((a + b : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add a b, scalarMultiplierL2_ae f hf.continuous hB (u (s, some (i, j))),
    scalarMultiplierL2_ae df hdf (fun x => hD x i j) (u (s, none))] with x hab ha hb
  rw [hab, Pi.add_apply, show a x = _ from ha, show b x = _ from hb]

variable (hperm : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) = f x)

private theorem scalarMultiplierJet_core (ψ : FermionFormCore n) :
    scalarMultiplierJet f hf hB hD (formCoreGraph n ψ) =
      formCoreGraph n (scalarMultiplierCore f hf hperm ψ) := by
  apply PiLp.ext
  rintro ⟨s, _ | ⟨i, j⟩⟩
  · apply Lp.ext
    filter_upwards [scalarMultiplierJet_mass_ae f hf hB hD (formCoreGraph n ψ) s,
      formCoreGraph_massEntry ψ s, formCoreGraph_massEntry (scalarMultiplierCore f hf hperm ψ) s]
        with x h₁ h₂ h₃
    exact h₁.trans ((congrArg (f x • ·) h₂).trans h₃.symm)
  · apply Lp.ext
    filter_upwards [scalarMultiplierJet_derivative_ae f hf hB hD (formCoreGraph n ψ) s i j,
      formCoreGraph_derivativeEntry ψ s i j, formCoreGraph_massEntry ψ s,
      formCoreGraph_derivativeEntry (scalarMultiplierCore f hf hperm ψ) s i j] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄, fderiv_scalarMultiplierCore]

/-- Product-rule multiplication on the closed fermionic Sobolev graph. -/
def scalarMultiplier : sobolevGraphClosure n →L[ℂ] sobolevGraphClosure n :=
  ((scalarMultiplierJet f hf hB hD).comp (sobolevGraphClosure n).subtypeL).codRestrict
    (sobolevGraphClosure n) fun u => by
      refine (formCoreToClosure_denseRange n).induction_on
        (p := fun v => scalarMultiplierJet f hf hB hD v.val ∈ sobolevGraphClosure n) u ?_ ?_
      · exact (Submodule.isClosed_topologicalClosure _).preimage
          ((scalarMultiplierJet f hf hB hD).continuous.comp continuous_subtype_val)
      · intro ψ
        change scalarMultiplierJet f hf hB hD (formCoreGraph n ψ) ∈ sobolevGraphClosure n
        rw [scalarMultiplierJet_core f hf hB hD hperm]
        exact (formCoreToClosure n (scalarMultiplierCore f hf hperm ψ)).property

theorem scalarMultiplier_core (ψ : FermionFormCore n) :
    scalarMultiplier f hf hB hD hperm (formCoreToClosure n ψ) =
      formCoreToClosure n (scalarMultiplierCore f hf hperm ψ) :=
  Subtype.ext (scalarMultiplierJet_core f hf hB hD hperm ψ)

theorem scalarMultiplier_mass_ae (u : sobolevGraphClosure n) (s : Spins n) :
    ((scalarMultiplier f hf hB hD hperm u).val (s, none) : Positions n → ℂ) =ᵐ[volume]
      fun x => f x • u.val (s, none) x :=
  scalarMultiplierJet_mass_ae f hf hB hD u.val s

theorem scalarMultiplier_derivative_ae (u : sobolevGraphClosure n) (s : Spins n)
    (i : Fin n) (j : Fin 3) :
    ((scalarMultiplier f hf hB hD hperm u).val (s, some (i, j)) : Positions n → ℂ) =ᵐ[volume]
      fun x => f x • u.val (s, some (i, j)) x +
        fderiv ℝ f x (coordinateDirection i j) • u.val (s, none) x :=
  scalarMultiplierJet_derivative_ae f hf hB hD u.val s i j

theorem scalarMultiplier_norm_sq_le (u : sobolevGraphClosure n) :
    ‖scalarMultiplier f hf hB hD hperm u‖ ^ 2 ≤
      (Fintype.card (JetIndex n) : ℝ) * ((B + max D 0) * ‖u‖) ^ 2 := by
  have hB₀ : 0 ≤ B := (norm_nonneg (f 0)).trans (hB 0)
  have hD₀ : 0 ≤ max D 0 := le_max_right _ _
  change ‖scalarMultiplierJet f hf hB hD u.val‖ ^ 2 ≤ _
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ a : JetIndex n, ((B + max D 0) * ‖u‖) ^ 2 := by
      apply Finset.sum_le_sum
      rintro ⟨s, _ | ⟨i, j⟩⟩ _
      · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hB₀ hD₀) (norm_nonneg _))).2
        change ‖scalarMultiplierL2 f hf.continuous hB (u.val (s, none))‖ ≤ _
        calc
          _ ≤ B * ‖u.val (s, none)‖ := scalarMultiplierL2_norm_le f hf.continuous hB _
          _ ≤ B * ‖u‖ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val _) hB₀
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD₀) (norm_nonneg _)
      · let df (x : Positions n) := fderiv ℝ f x (coordinateDirection i j)
        let hdf : Continuous df := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
        let a := scalarMultiplierL2 f hf.continuous hB (u.val (s, some (i, j)))
        let b := scalarMultiplierL2 df hdf (fun x => hD x i j) (u.val (s, none))
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hB₀ hD₀) (norm_nonneg _))).2
        change ‖a + b‖ ≤ _
        have ha : ‖a‖ ≤ B * ‖u‖ := (scalarMultiplierL2_norm_le f hf.continuous hB _).trans
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val _) hB₀)
        have hb : ‖b‖ ≤ max D 0 * ‖u‖ :=
          (scalarMultiplierL2_norm_le df hdf (fun x => hD x i j) _).trans
            ((mul_le_mul_of_nonneg_right (le_max_left D 0) (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u.val _) hD₀))
        simpa only [add_mul] using (norm_add_le a b).trans (add_le_add ha hb)
    _ = _ := by simp

/-- Iterating multiplication by a real weight agrees with multiplication by its square. -/
theorem scalarMultiplier_sq
    (hf₂ : ContDiff ℝ ∞ (fun x => f x ^ 2)) {B₂ D₂ : ℝ}
    (hB₂ : ∀ x, ‖f x ^ 2‖ ≤ B₂)
    (hD₂ : ∀ x i j, ‖fderiv ℝ (fun y => f y ^ 2) x (coordinateDirection i j)‖ ≤ D₂)
    (hperm₂ : ∀ (p : Equiv.Perm (Fin n)) x, f (x ∘ p) ^ 2 = f x ^ 2)
    (u : sobolevGraphClosure n) :
    scalarMultiplier f hf hB hD hperm (scalarMultiplier f hf hB hD hperm u) =
      scalarMultiplier (fun x => f x ^ 2) hf₂ hB₂ hD₂ hperm₂ u := by
  apply sobolevGraphClosure_values_injective n
  funext s
  apply Lp.ext
  filter_upwards [scalarMultiplier_mass_ae f hf hB hD hperm (scalarMultiplier f hf hB hD hperm u) s,
    scalarMultiplier_mass_ae f hf hB hD hperm u s,
    scalarMultiplier_mass_ae (fun x => f x ^ 2) hf₂ hB₂ hD₂ hperm₂ u s] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, pow_two, mul_smul]

end Graph

end Isomerization
