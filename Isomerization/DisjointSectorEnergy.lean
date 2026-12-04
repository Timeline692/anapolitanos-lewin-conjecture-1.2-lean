import Isomerization.SeparatedEnergy

open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

noncomputable section

namespace Isomerization

/-- One term of the alternating sum over simultaneous spin and spatial permutations. -/
def signedPermutedSpinor {n : ℕ} (p : Equiv.Perm (Fin n)) (ψ : Spinor n) : Spinor n :=
  fun s x => ((p.sign : ℤ) : ℂ) * ψ (s ∘ p) (x ∘ p)

theorem signedPermutedSpinor_smooth_compact {n : ℕ} (p : Equiv.Perm (Fin n)) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (s : Spins n) :
    ContDiff ℝ ∞ (signedPermutedSpinor p ψ s) ∧ HasCompactSupport (signedPermutedSpinor p ψ s) := by
  let e := coordinateLinearPermutation p
  have hfun : signedPermutedSpinor p ψ s = fun x => ((p.sign : ℤ) : ℂ) * ψ (s ∘ p) (e x) := by
    funext x
    rw [coordinateLinearPermutation_eq p x]
    rfl
  rw [hfun]
  exact ⟨contDiff_const.mul ((hψ (s ∘ p)).1.comp e.toContinuousLinearMap.contDiff),
    ((hψ (s ∘ p)).2.comp_homeomorph e.toHomeomorph).mul_left⟩

private theorem integral_coordinatePermutation {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : Positions n → ℝ) : (∫ x, f (x ∘ p)) = ∫ x, f x := by
  simpa only [coordinatePermutation_eq] using
    (measurePreserving_coordinatePermutation p).integral_comp (coordinatePermutation p).measurableEmbedding f

private theorem spinMassDensity_signedPermuted {n : ℕ} (p : Equiv.Perm (Fin n))
    (ψ : Spinor n) (x : Positions n) :
    spinMassDensity (signedPermutedSpinor p ψ) x = spinMassDensity ψ (x ∘ p) := by
  simp only [spinMassDensity, signedPermutedSpinor, norm_mul, norm_sign_eq_one, one_mul]
  exact Equiv.sum_comp (spinPermutation p) (fun s => ‖ψ s (x ∘ p)‖ ^ 2)

theorem mass_signedPermutedSpinor {n : ℕ} (p : Equiv.Perm (Fin n)) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    mass (signedPermutedSpinor p ψ) = mass ψ := by
  rw [← integral_spinMassDensity_eq_mass (signedPermutedSpinor_smooth_compact p hψ),
    ← integral_spinMassDensity_eq_mass hψ]
  simp_rw [spinMassDensity_signedPermuted]
  exact integral_coordinatePermutation p (spinMassDensity ψ)

private theorem fderiv_signedPermuted_direction {n : ℕ} (p : Equiv.Perm (Fin n)) {ψ : Spinor n}
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (s : Spins n) (x : Positions n) (i : Fin n) (j : Fin 3) :
    fderiv ℝ (signedPermutedSpinor p ψ s) x (coordinateDirection i j) =
      ((p.sign : ℤ) : ℂ) * fderiv ℝ (ψ (s ∘ p)) (x ∘ p) (coordinateDirection (p.symm i) j) := by
  let e := coordinateLinearPermutation p
  have he : signedPermutedSpinor p ψ s = fun y => ((p.sign : ℤ) : ℂ) * (ψ (s ∘ p) ∘ e) y := by
    funext y
    rw [Function.comp_apply, coordinateLinearPermutation_eq p y]
    rfl
  rw [he, fderiv_const_mul ((hψ _ _).comp x e.differentiable.differentiableAt),
    fderiv_comp x (hψ _ _) e.differentiable.differentiableAt, e.fderiv]
  change ((p.sign : ℤ) : ℂ) * fderiv ℝ (ψ (s ∘ p)) (e x) (e (coordinateDirection i j)) = _
  have hdir := coordinateLinearPermutation_direction p (p.symm i) j
  rw [p.apply_symm_apply] at hdir
  rw [coordinateLinearPermutation_eq p x, hdir]

private theorem spinKineticDensity_signedPermuted {n : ℕ} (p : Equiv.Perm (Fin n)) {ψ : Spinor n}
    (hψ : ∀ s, Differentiable ℝ (ψ s)) (x : Positions n) :
    spinKineticDensity (signedPermutedSpinor p ψ) x = spinKineticDensity ψ (x ∘ p) := by
  unfold spinKineticDensity
  simp_rw [fderiv_signedPermuted_direction p hψ, norm_mul, norm_sign_eq_one, one_mul]
  calc
    _ = ∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3,
        ‖fderiv ℝ (ψ (s ∘ p)) (x ∘ p) (coordinateDirection i j)‖ ^ 2 :=
      Finset.sum_congr rfl (fun s _ => Equiv.sum_comp p.symm (fun i : Fin n => ∑ j : Fin 3,
        ‖fderiv ℝ (ψ (s ∘ p)) (x ∘ p) (coordinateDirection i j)‖ ^ 2))
    _ = _ := Equiv.sum_comp (spinPermutation p) (fun s => ∑ i : Fin n, ∑ j : Fin 3,
      ‖fderiv ℝ (ψ s) (x ∘ p) (coordinateDirection i j)‖ ^ 2)

theorem kineticEnergy_signedPermutedSpinor {n : ℕ} (p : Equiv.Perm (Fin n)) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    kineticEnergy (signedPermutedSpinor p ψ) = kineticEnergy ψ := by
  rw [← integral_spinKineticDensity_eq_kineticEnergy (signedPermutedSpinor_smooth_compact p hψ),
    ← integral_spinKineticDensity_eq_kineticEnergy hψ]
  simp_rw [spinKineticDensity_signedPermuted p (fun s => (hψ s).1.differentiable (by simp))]
  exact integral_coordinatePermutation p (spinKineticDensity ψ)

/-- The raw fragment form is invariant under each signed permutation, including
on spinors that have yet to be antisymmetrized. -/
theorem fragmentEnergyForm_signedPermutedSpinor (m : Molecule) (Y : Configuration m)
    {n : ℕ} (p : Equiv.Perm (Fin n)) {ψ : Spinor n}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    fragmentEnergyForm m Y n (signedPermutedSpinor p ψ) = fragmentEnergyForm m Y n ψ := by
  rw [fragmentEnergyForm_eq_integrated m Y (signedPermutedSpinor_smooth_compact p hψ),
    fragmentEnergyForm_eq_integrated m Y hψ, kineticEnergy_signedPermutedSpinor p hψ]
  congr 1
  have hfun (x : Positions n) : electronicPotential m Y x * spinMassDensity (signedPermutedSpinor p ψ) x =
      electronicPotential m Y (x ∘ p) * spinMassDensity ψ (x ∘ p) := by
    rw [spinMassDensity_signedPermuted, electronicPotential_permute m Y]
  simp_rw [hfun]
  exact integral_coordinatePermutation p (fun x => electronicPotential m Y x * spinMassDensity ψ x)

private theorem norm_sq_sum_of_exclusive {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    (v : α → E) (h : ∀ a b, a ≠ b → v a ≠ 0 → v b = 0) :
    ‖∑ a, v a‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 := by
  classical
  by_cases he : ∃ a, v a ≠ 0
  · obtain ⟨a, ha⟩ := he
    have hz (b : α) (hb : b ≠ a) : v b = 0 := h a b hb.symm ha
    have hs : (∑ b, v b) = v a :=
      Finset.sum_eq_single a (fun b _ hb => hz b hb) (by simp)
    have hsq : (∑ b, ‖v b‖ ^ 2) = ‖v a‖ ^ 2 :=
      Finset.sum_eq_single a (fun b _ hb => by simp [hz b hb]) (by simp)
    rw [hs, hsq]
  · push_neg at he
    simp [he]

private theorem spinMassDensity_sum_disjoint {α : Type*} [Fintype α] {n : ℕ} (f : α → Spinor n)
    (hdisj : ∀ a b, a ≠ b → ∀ s, Disjoint (tsupport (f a s)) (tsupport (f b s))) (x : Positions n) :
    spinMassDensity (fun s y => ∑ a, f a s y) x = ∑ a, spinMassDensity (f a) x := by
  unfold spinMassDensity
  calc
    _ = ∑ s : Spins n, ∑ a, ‖f a s x‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun s _ => norm_sq_sum_of_exclusive _ ?_)
      intro a b hab ha
      by_contra hb
      exact (Set.disjoint_left.mp (hdisj a b hab s)) (subset_tsupport (f a s) ha) (subset_tsupport (f b s) hb)
    _ = _ := Finset.sum_comm

private theorem spinKineticDensity_sum_disjoint {α : Type*} [Fintype α] {n : ℕ} (f : α → Spinor n)
    (hDiff : ∀ a s, Differentiable ℝ (f a s))
    (hdisj : ∀ a b, a ≠ b → ∀ s, Disjoint (tsupport (f a s)) (tsupport (f b s))) (x : Positions n) :
    spinKineticDensity (fun s y => ∑ a, f a s y) x = ∑ a, spinKineticDensity (f a) x := by
  unfold spinKineticDensity
  calc
    _ = ∑ s : Spins n, ∑ i : Fin n, ∑ j : Fin 3, ∑ a, ‖fderiv ℝ (f a s) x (coordinateDirection i j)‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
      rw [fderiv_fun_sum (fun a _ => hDiff a s x), ContinuousLinearMap.sum_apply]
      refine norm_sq_sum_of_exclusive _ (fun a b hab ha => ?_)
      by_contra hb
      have hmem (d : α) (hd : fderiv ℝ (f d s) x (coordinateDirection i j) ≠ 0) : x ∈ tsupport (f d s) :=
        (support_fderiv_subset ℝ : Function.support (fderiv ℝ (f d s)) ⊆ tsupport (f d s))
          (fun hz => hd (by simp [hz]))
      exact (Set.disjoint_left.mp (hdisj a b hab s)) (hmem a ha) (hmem b hb)
    _ = ∑ s : Spins n, ∑ a, ∑ i : Fin n, ∑ j : Fin 3, ‖fderiv ℝ (f a s) x (coordinateDirection i j)‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      calc
        _ = ∑ i : Fin n, ∑ a, ∑ j : Fin 3, ‖fderiv ℝ (f a s) x (coordinateDirection i j)‖ ^ 2 :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem smoothCompact_sum {α : Type*} [Fintype α] {n : ℕ} (f : α → Spinor n)
    (hf : ∀ a s, ContDiff ℝ ∞ (f a s) ∧ HasCompactSupport (f a s)) (s : Spins n) :
    ContDiff ℝ ∞ (fun x => ∑ a, f a s x) ∧ HasCompactSupport (fun x => ∑ a, f a s x) := by
  refine ⟨ContDiff.sum (fun a _ => (hf a s).1), ?_⟩
  classical
  change HasCompactSupport (fun x => ∑ a ∈ (Finset.univ : Finset α), f a s x)
  generalize (Finset.univ : Finset α) = T
  induction T using Finset.induction_on with
  | empty => simpa using (HasCompactSupport.zero : HasCompactSupport (0 : Positions n → ℂ))
  | insert a T ha ih =>
      simpa only [Finset.sum_insert ha, Pi.add_apply] using (hf a s).2.add ih

/-- On disjoint closed supports, both mass and the electronic part of the
quadratic form add exactly. This includes the derivative cross terms. -/
theorem mass_and_fragmentEnergyForm_sum_disjoint (m : Molecule) (Y : Configuration m)
    {α : Type*} [Fintype α] {n : ℕ} (f : α → Spinor n)
    (hf : ∀ a s, ContDiff ℝ ∞ (f a s) ∧ HasCompactSupport (f a s))
    (hdisj : ∀ a b, a ≠ b → ∀ s, Disjoint (tsupport (f a s)) (tsupport (f b s))) :
    mass (fun s x => ∑ a, f a s x) = ∑ a, mass (f a) ∧
      fragmentEnergyForm m Y n (fun s x => ∑ a, f a s x) - nuclearRepulsion m Y =
        ∑ a, (fragmentEnergyForm m Y n (f a) - nuclearRepulsion m Y) := by
  let F : Spinor n := fun s x => ∑ a, f a s x
  have hF := smoothCompact_sum f hf
  have hM (x : Positions n) := spinMassDensity_sum_disjoint f hdisj x
  have hK (x : Positions n) := spinKineticDensity_sum_disjoint f
    (fun a s => (hf a s).1.differentiable (by simp)) hdisj x
  have hmass : mass F = ∑ a, mass (f a) := by
    rw [← integral_spinMassDensity_eq_mass hF]
    simp_rw [hM]
    rw [integral_finset_sum _ (fun a _ => integrable_spinMassDensity (hf a))]
    simp_rw [integral_spinMassDensity_eq_mass (hf _)]
  have hkin : kineticEnergy F = ∑ a, kineticEnergy (f a) := by
    rw [← integral_spinKineticDensity_eq_kineticEnergy hF]
    simp_rw [hK]
    rw [integral_finset_sum _ (fun a _ => integrable_spinKineticDensity (hf a))]
    simp_rw [integral_spinKineticDensity_eq_kineticEnergy (hf _)]
  have hpot : (∫ x, electronicPotential m Y x * spinMassDensity F x) =
      ∑ a, ∫ x, electronicPotential m Y x * spinMassDensity (f a) x := by
    change (∫ x, electronicPotential m Y x * spinMassDensity (fun s y => ∑ a, f a s y) x) = _
    simp_rw [hM, Finset.mul_sum]
    exact integral_finset_sum _ (fun a _ => integrable_electronicPotential_spinMassDensity m Y (hf a))
  have hcomponent (a : α) : fragmentEnergyForm m Y n (f a) - nuclearRepulsion m Y =
      kineticEnergy (f a) + ∫ x, electronicPotential m Y x * spinMassDensity (f a) x := by
    rw [fragmentEnergyForm_eq_integrated m Y (hf a)]
    ring
  refine ⟨hmass, ?_⟩
  change fragmentEnergyForm m Y n F - nuclearRepulsion m Y = _
  rw [fragmentEnergyForm_eq_integrated m Y hF, hkin, hpot]
  simp_rw [hcomponent, Finset.sum_add_distrib]
  ring

/-- The multiplicity of a permutation class in the alternating sum. -/
def signedPermutationClassSize {n : ℕ} {α : Type*}
    (label : Equiv.Perm (Fin n) → α) (a : α) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p => label p = a)).card

theorem signedPermutationSum_eq_class_sum {n : ℕ} {α : Type*} [Fintype α]
    (ψ : Spinor n) (label : Equiv.Perm (Fin n) → α) (representative : α → Equiv.Perm (Fin n))
    (hrep : ∀ p, signedPermutedSpinor p ψ = signedPermutedSpinor (representative (label p)) ψ) :
    signedPermutationSum ψ = fun s x => ∑ a,
      ((signedPermutationClassSize label a : ℝ) : ℂ) * signedPermutedSpinor (representative a) ψ s x := by
  classical
  funext s x
  change (∑ p, signedPermutedSpinor p ψ s x) = _
  rw [← Finset.sum_fiberwise Finset.univ label (fun p => signedPermutedSpinor p ψ s x)]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hterm (p : Equiv.Perm (Fin n)) (hp : p ∈ Finset.univ.filter (fun p => label p = a)) :
      signedPermutedSpinor p ψ s x = signedPermutedSpinor (representative a) ψ s x := by
    rw [hrep p, (Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_natCast]
  rfl

private theorem tsupport_real_mul_subset {n : ℕ} (c : ℝ) (f : Positions n → ℂ) :
    tsupport (fun x => (c : ℂ) * f x) ⊆ tsupport f := by
  apply closure_mono
  intro x hx hzero
  exact hx (by simp [hzero])

private theorem mass_and_fragmentEnergyForm_class_sum (m : Molecule) (Y : Configuration m)
    {n : ℕ} {α : Type*} [Fintype α] (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (label : Equiv.Perm (Fin n) → α) (representative : α → Equiv.Perm (Fin n))
    (hrep : ∀ p, signedPermutedSpinor p ψ = signedPermutedSpinor (representative (label p)) ψ)
    (hdisj : ∀ a b, a ≠ b → ∀ s, Disjoint
      (tsupport (signedPermutedSpinor (representative a) ψ s))
      (tsupport (signedPermutedSpinor (representative b) ψ s))) :
    mass (signedPermutationSum ψ) = (∑ a, (signedPermutationClassSize label a : ℝ) ^ 2) * mass ψ ∧
      fragmentEnergyForm m Y n (signedPermutationSum ψ) - nuclearRepulsion m Y =
        (∑ a, (signedPermutationClassSize label a : ℝ) ^ 2) *
          (fragmentEnergyForm m Y n ψ - nuclearRepulsion m Y) := by
  let w (a : α) : ℝ := signedPermutationClassSize label a
  let f (a : α) : Spinor n := fun s x => (w a : ℂ) * signedPermutedSpinor (representative a) ψ s x
  have hsmooth (a : α) (s : Spins n) := signedPermutedSpinor_smooth_compact (representative a) hψ s
  have hf (a : α) (s : Spins n) : ContDiff ℝ ∞ (f a s) ∧ HasCompactSupport (f a s) :=
    ⟨contDiff_const.mul (hsmooth a s).1, (hsmooth a s).2.mul_left⟩
  have hfdisj (a b : α) (hab : a ≠ b) (s : Spins n) : Disjoint (tsupport (f a s)) (tsupport (f b s)) :=
    (hdisj a b hab s).mono (tsupport_real_mul_subset _ _) (tsupport_real_mul_subset _ _)
  have hF : signedPermutationSum ψ = fun s x => ∑ a, f a s x :=
    signedPermutationSum_eq_class_sum ψ label representative hrep
  obtain ⟨hMass, hEnergy⟩ := mass_and_fragmentEnergyForm_sum_disjoint m Y f hf hfdisj
  rw [hF]
  constructor
  · have hterm (a : α) : mass (f a) = (w a) ^ 2 * mass ψ := by
      unfold f
      rw [mass_real_mul, mass_signedPermutedSpinor (representative a) hψ]
    rw [hMass]
    simp_rw [hterm, ← Finset.sum_mul, w]
  · have hterm (a : α) : fragmentEnergyForm m Y n (f a) - nuclearRepulsion m Y =
        w a ^ 2 * (fragmentEnergyForm m Y n ψ - nuclearRepulsion m Y) := by
      unfold f
      rw [fragmentEnergyForm_real_mul_electronic m Y (hsmooth a),
        fragmentEnergyForm_signedPermutedSpinor m Y (representative a) hψ]
    rw [hEnergy]
    simp_rw [hterm, ← Finset.sum_mul, w]

/-- Group the alternating sum by equal signed variants. If their closed
supports are disjoint between classes, normalizing leaves the raw fragment energy unchanged. -/
theorem exists_disjointSector_trial_energy_eq (m : Molecule) (Y : Configuration m)
    {n : ℕ} {α : Type*} [Fintype α] (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) (hmass : mass ψ = 1)
    (label : Equiv.Perm (Fin n) → α) (representative : α → Equiv.Perm (Fin n))
    (hrep : ∀ p, signedPermutedSpinor p ψ = signedPermutedSpinor (representative (label p)) ψ)
    (hdisj : ∀ a b, a ≠ b → ∀ s, Disjoint
      (tsupport (signedPermutedSpinor (representative a) ψ s))
      (tsupport (signedPermutedSpinor (representative b) ψ s))) :
    ∃ c : ℝ, 0 < c ∧ testState (fun s x => (c : ℂ) * signedPermutationSum ψ s x) ∧
      fragmentEnergyForm m Y n (fun s x => (c : ℂ) * signedPermutationSum ψ s x) = fragmentEnergyForm m Y n ψ := by
  classical
  let C := ∑ a, (signedPermutationClassSize label a : ℝ) ^ 2
  let i := label (Equiv.refl (Fin n))
  have hi : 0 < signedPermutationClassSize label i := by
    exact Finset.card_pos.mpr ⟨Equiv.refl (Fin n), by simp [i]⟩
  have hi' : (0 : ℝ) < signedPermutationClassSize label i := Nat.cast_pos.mpr hi
  have hC : 0 < C := (sq_pos_of_pos hi').trans_le
    (Finset.single_le_sum (f := fun a => (signedPermutationClassSize label a : ℝ) ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i))
  let c := (Real.sqrt C)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hC)
  have hcancel : c ^ 2 * C = 1 := by
    rw [show c = (Real.sqrt C)⁻¹ from rfl, inv_pow, Real.sq_sqrt hC.le, inv_mul_cancel₀ hC.ne']
  obtain ⟨hMass, hEnergy⟩ := mass_and_fragmentEnergyForm_class_sum m Y ψ hψ label representative hrep hdisj
  have hcore : signedPermutationSum ψ ∈ FermionFormCore n := signedPermutationSum_mem_core hψ
  have hScaled : (fun s x => (c : ℂ) * signedPermutationSum ψ s x) ∈ FermionFormCore n :=
    (FermionFormCore n).smul_mem (c : ℂ) hcore
  have hEnergy' := fragmentEnergyForm_real_mul_electronic m Y hcore.2 c
  change _ = c ^ 2 * _ at hEnergy'
  rw [hEnergy, ← mul_assoc, hcancel, one_mul] at hEnergy'
  refine ⟨c, hc, ⟨hScaled.1, hScaled.2, ?_⟩, by linarith only [hEnergy']⟩
  rw [mass_real_mul, hMass, hmass, mul_one, hcancel]

end Isomerization
