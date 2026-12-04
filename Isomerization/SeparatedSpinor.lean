import Isomerization.FermionDensity

open Set Metric MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

/-- Put the exterior electron in slot zero before antisymmetrizing. -/
def separatedProduct {k : ℕ} (ψ : Spinor k) (u : Spinor 1) : Spinor (k + 1) :=
  fun s x => ψ (s ∘ Fin.succ) (x ∘ Fin.succ) * u (fun _ => s 0) (fun _ => x 0)

private theorem compactSupport_norm_bound {n : ℕ} {f : Positions n → ℂ}
    (hf : HasCompactSupport f) : ∃ R : ℝ, ∀ x, f x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf.isBounded
  exact ⟨R, fun x hx => mem_closedBall_zero_iff.mp (hR (subset_tsupport f hx))⟩

theorem separatedProduct_smooth_compact {k : ℕ} {ψ : Spinor k} {u : Spinor 1}
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s))
    (s : Spins (k + 1)) : ContDiff ℝ ∞ (separatedProduct ψ u s) ∧
      HasCompactSupport (separatedProduct ψ u s) := by
  obtain ⟨hψs, hψc⟩ := hψ (s ∘ Fin.succ)
  obtain ⟨hus, huc⟩ := hu (fun _ => s 0)
  constructor
  · have htail : ContDiff ℝ ∞ (fun x : Positions (k + 1) => x ∘ Fin.succ) :=
      contDiff_pi.mpr (fun i => contDiff_apply ℝ Spatial i.succ)
    have hhead : ContDiff ℝ ∞ (fun x : Positions (k + 1) => fun _ : Fin 1 => x 0) :=
      contDiff_pi.mpr (fun _ => contDiff_apply ℝ Spatial 0)
    exact (hψs.comp htail).mul (hus.comp hhead)
  · obtain ⟨R, hR⟩ := compactSupport_norm_bound hψc
    obtain ⟨T, hT⟩ := compactSupport_norm_bound huc
    let C := max 0 (max R T)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 C) ?_
    intro x hx
    change ψ (s ∘ Fin.succ) (x ∘ Fin.succ) * u (fun _ => s 0) (fun _ => x 0) ≠ 0 at hx
    have htail := hR (x ∘ Fin.succ) (fun h => hx (by rw [h, zero_mul]))
    have hhead := hT (fun _ => x 0) (fun h => hx (by rw [h, mul_zero]))
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg (le_max_left 0 (max R T))).mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ((norm_le_pi_norm (fun _ : Fin 1 => x 0) 0).trans hhead).trans
        ((le_max_right R T).trans (le_max_right 0 (max R T)))
    · exact ((norm_le_pi_norm (x ∘ Fin.succ) j).trans htail).trans
        ((le_max_left R T).trans (le_max_right 0 (max R T)))

/-- The smooth fermionic product of an inner core state and an exterior orbital. -/
def separatedSpinor {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) : FermionFormCore (k + 1) :=
  ⟨signedPermutationSum (separatedProduct ψ.val u),
    signedPermutationSum_mem_core (separatedProduct_smooth_compact ψ.property.2 hu)⟩

theorem antisymmetric_separatedSpinor {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) :
    antisymmetric (separatedSpinor ψ hu).val :=
  (separatedSpinor ψ hu).property.1

theorem separatedSpinor_zero_of_all_inside {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) (s : Spins (k + 1)) (x : Positions (k + 1))
    (hx : ∀ i, ‖x i‖ ≤ B) : (separatedSpinor ψ hu).val s x = 0 := by
  change (∑ p : Equiv.Perm (Fin (k + 1)), ((p.sign : ℤ) : ℂ) *
    separatedProduct ψ.val u (s ∘ p) (x ∘ p)) = 0
  refine Finset.sum_eq_zero (fun p _ => ?_)
  have hzero : u (fun _ => s (p 0)) (fun _ => x (p 0)) = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hx (p 0))) (houtside (fun _ => s (p 0)) (fun _ => x (p 0)) hne)
  change ((p.sign : ℤ) : ℂ) * (ψ.val ((s ∘ p) ∘ Fin.succ) ((x ∘ p) ∘ Fin.succ) *
    u (fun _ => s (p 0)) (fun _ => x (p 0))) = 0
  rw [hzero, mul_zero, mul_zero]

private theorem exists_tailPermutation {k : ℕ} {p : Equiv.Perm (Fin (k + 1))}
    (hp : p 0 = 0) : ∃ q : Equiv.Perm (Fin k), q.sign = p.sign ∧
      ∀ i, (q i).succ = p i.succ := by
  let e := finSuccAboveEquiv (0 : Fin (k + 1))
  have hInv (i : Fin (k + 1)) : p i ≠ 0 ↔ i ≠ 0 := by
    constructor
    · intro h hi
      exact h ((congrArg p hi).trans hp)
    · intro h hi
      exact h (p.injective (hi.trans hp.symm))
  let q₀ : Equiv.Perm {i : Fin (k + 1) // i ≠ 0} := p.subtypePerm hInv
  let q := e.symm.permCongr q₀
  refine ⟨q, ?_, ?_⟩
  · change (e.symm.permCongr q₀).sign = p.sign
    rw [Equiv.Perm.sign_permCongr]
    exact Equiv.Perm.sign_subtypePerm p (p := fun i => i ≠ 0) hInv (by
      intro i hi h
      subst i
      exact hi hp)
  · intro i
    have he : e (q i) = q₀ (e i) := e.apply_symm_apply _
    exact congrArg Subtype.val he

/-- In the sector with exterior electron in slot zero, the alternating sum is
a positive integer multiple of the unpermuted tensor. -/
theorem separatedSpinor_eq_on_head_sector {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : ∀ s, ContDiff ℝ ∞ (u s) ∧ HasCompactSupport (u s)) {B : ℝ}
    (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) (s : Spins (k + 1)) (x : Positions (k + 1))
    (hx : ∀ i : Fin k, ‖x i.succ‖ ≤ B) :
    (separatedSpinor ψ hu).val s x =
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin (k + 1)) => p 0 = 0)).card : ℂ) *
        separatedProduct ψ.val u s x := by
  classical
  change (∑ p : Equiv.Perm (Fin (k + 1)), ((p.sign : ℤ) : ℂ) *
    separatedProduct ψ.val u (s ∘ p) (x ∘ p)) = _
  calc
    _ = ∑ p : Equiv.Perm (Fin (k + 1)),
        if p 0 = 0 then separatedProduct ψ.val u s x else 0 := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      by_cases hp : p 0 = 0
      · obtain ⟨q, hqSign, hq⟩ := exists_tailPermutation hp
        have hs : (s ∘ p) ∘ Fin.succ = (s ∘ Fin.succ) ∘ q := by
          funext i
          exact congrArg s (hq i).symm
        have ht : (x ∘ p) ∘ Fin.succ = (x ∘ Fin.succ) ∘ q := by
          funext i
          exact congrArg x (hq i).symm
        have hsquare : ((p.sign : ℤ) : ℂ) * ((p.sign : ℤ) : ℂ) = 1 := by
          obtain hone | hneg := Int.units_eq_one_or p.sign
          · simp [hone]
          · simp [hneg]
        rw [if_pos hp]
        simp only [separatedProduct, hs, ht]
        rw [ψ.property.1 q (s ∘ Fin.succ) (x ∘ Fin.succ), hqSign]
        simp only [Function.comp_apply, hp]
        calc
          _ = (((p.sign : ℤ) : ℂ) * ((p.sign : ℤ) : ℂ)) *
            (ψ.val (s ∘ Fin.succ) (x ∘ Fin.succ) * u (fun _ => s 0) (fun _ => x 0)) := by ring
          _ = _ := by rw [hsquare, one_mul]
      · obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hp
        have hzero : u (fun _ => s (p 0)) (fun _ => x (p 0)) = 0 := by
          by_contra hne
          exact (not_lt_of_ge (hj ▸ hx j)) (houtside (fun _ => s (p 0)) (fun _ => x (p 0)) hne)
        rw [if_neg hp]
        change ((p.sign : ℤ) : ℂ) * (ψ.val ((s ∘ p) ∘ Fin.succ) ((x ∘ p) ∘ Fin.succ) *
          u (fun _ => s (p 0)) (fun _ => x (p 0))) = 0
        rw [hzero, mul_zero, mul_zero]
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem exists_spinor_nonzero_value {n : ℕ} {ψ : Spinor n} (hψ : mass ψ = 1) :
    ∃ s x, ψ s x ≠ 0 := by
  by_contra h
  push_neg at h
  have he : ψ = 0 := by funext s x; exact h s x
  simp [he, mass] at hψ

/-- Separation prevents cancellation of two nonzero normalized factors. -/
theorem separatedSpinor_ne_zero {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : testState u) (hψ : mass ψ.val = 1) {B : ℝ}
    (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B)
    (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) :
    (separatedSpinor ψ hu.2.1).val ≠ 0 := by
  obtain ⟨s, x, hx⟩ := exists_spinor_nonzero_value hψ
  obtain ⟨t, y, hy⟩ := exists_spinor_nonzero_value hu.2.2
  let S : Spins (k + 1) := Fin.cons (α := fun _ => Fin 2) (t 0) s
  let X : Positions (k + 1) := Fin.cons (α := fun _ => Spatial) (y 0) x
  have hX (i : Fin k) : ‖X i.succ‖ ≤ B := by simpa [X] using hinside s x hx i
  have hs : S ∘ Fin.succ = s := by funext i; simp [S]
  have ht : (fun _ : Fin 1 => S 0) = t := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [S]
  have hx' : X ∘ Fin.succ = x := by funext i; simp [X]
  have hy' : (fun _ : Fin 1 => X 0) = y := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [X]
  have hcount : 0 < (Finset.univ.filter (fun p : Equiv.Perm (Fin (k + 1)) => p 0 = 0)).card := by
    apply Finset.card_pos.mpr
    exact ⟨Equiv.refl _, by simp⟩
  have hcount' : ((Finset.univ.filter (fun p : Equiv.Perm (Fin (k + 1)) => p 0 = 0)).card : ℂ) ≠ 0 := by
    exact_mod_cast hcount.ne'
  intro hz
  have hzero : (separatedSpinor ψ hu.2.1).val S X = 0 := by simp [hz]
  rw [separatedSpinor_eq_on_head_sector ψ hu.2.1 houtside S X hX, separatedProduct,
    hs, ht, hx', hy'] at hzero
  exact (mul_ne_zero hcount' (mul_ne_zero hx hy)) hzero

/-- A normalized inner state and a separated normalized orbital yield a
normalized antisymmetric trial after multiplication by a positive scalar. -/
theorem separatedSpinor_exists_normalization {k : ℕ} (ψ : FermionFormCore k) {u : Spinor 1}
    (hu : testState u) (hψ : mass ψ.val = 1) {B : ℝ}
    (hinside : ∀ s x, ψ.val s x ≠ 0 → ∀ i, ‖x i‖ ≤ B)
    (houtside : ∀ s y, u s y ≠ 0 → B < ‖y 0‖) :
    ∃ c : ℝ, 0 < c ∧ testState (fun s x => (c : ℂ) * (separatedSpinor ψ hu.2.1).val s x) := by
  let ξ := separatedSpinor ψ hu.2.1
  obtain ⟨s, x, hx⟩ : ∃ s x, ξ.val s x ≠ 0 := by
    by_contra h
    push_neg at h
    exact separatedSpinor_ne_zero ψ hu hψ hinside houtside (by funext s x; exact h s x)
  have hmass : 0 < mass ξ.val := by
    have hc : HasCompactSupport (fun x => ‖ξ.val s x‖ ^ 2) := (ξ.property.2 s).2.norm.mono (by simp)
    have hcont : Continuous (fun x => ‖ξ.val s x‖ ^ 2) := (ξ.property.2 s).1.continuous.norm.pow 2
    have hpos : 0 < ∫ y, ‖ξ.val s y‖ ^ 2 :=
      hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hc (fun _ => sq_nonneg _) (x := x)
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
    unfold mass
    exact hpos.trans_le (Finset.single_le_sum (f := fun t : Spins (k + 1) => ∫ y, ‖ξ.val t y‖ ^ 2)
      (fun t _ => integral_nonneg (fun _ => sq_nonneg _)) (Finset.mem_univ s))
  let c := (Real.sqrt (mass ξ.val))⁻¹
  have hcore : (fun s x => (c : ℂ) * ξ.val s x) ∈ FermionFormCore (k + 1) :=
    (FermionFormCore (k + 1)).smul_mem (c : ℂ) ξ.property
  refine ⟨c, inv_pos.mpr (Real.sqrt_pos.mpr hmass), hcore.1, hcore.2, ?_⟩
  change mass (fun s x => (c : ℂ) * ξ.val s x) = 1
  rw [mass_real_mul]
  simp only [c, inv_pow, Real.sq_sqrt hmass.le, inv_mul_cancel₀ hmass.ne']

end Isomerization
