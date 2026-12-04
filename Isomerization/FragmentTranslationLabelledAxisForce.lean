import Isomerization.FragmentTranslationAxisMixedForce
import Isomerization.PhysicalCoulombForceOverlapPairing
import Isomerization.PhysicalLabelledForceOverlap

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The closed set on which each electron lies within an outer labelled
cutoff ball around some fragment centre. -/
def labelledForceRigidSupport {n : ℕ} (L : ℝ) (c : ι → Spatial) : Set (Positions n) :=
  {x | ∀ i, ∃ a, dist (x i) (c a) ≤ 2 * L}

omit [DecidableEq ι] in
theorem isClosed_labelledForceRigidSupport {n : ℕ} (L : ℝ) (c : ι → Spatial) :
    IsClosed (labelledForceRigidSupport (n := n) L c) := by
  have hSet : labelledForceRigidSupport (n := n) L c =
      ⋂ i : Fin n, ⋃ a : ι, {x : Positions n | dist (x i) (c a) ≤ 2 * L} := by
    ext x
    simp only [labelledForceRigidSupport, mem_setOf_eq, mem_iInter, mem_iUnion]
  rw [hSet]
  exact isClosed_iInter fun i => isClosed_iUnion_of_finite fun a =>
    isClosed_le ((continuous_apply i).dist continuous_const) continuous_const

omit [Fintype ι] [DecidableEq ι] in
theorem labelledPhysicalOverlapCutoff_permuted_support {n : ℕ}
    {L : ℝ} (hL : 0 < L) (c : ι → Spatial) (η : Fin n → ι)
    (q : Equiv.Perm (Fin n)) (x : Positions n)
    (hx : labelledPhysicalOverlapCutoff L (c ∘ η) (x ∘ q) ≠ 0) :
    x ∈ labelledForceRigidSupport L c := by
  intro i
  let j := q.symm i
  have hj : ballPartition L ((c ∘ η) j) false ((x ∘ q) j) ≠ 0 :=
    fun h => hx (Finset.prod_eq_zero (Finset.mem_univ j) h)
  refine ⟨η j, ?_⟩
  have hDist := (mem_ball.mp (ballPartition_inside_support hL ((c ∘ η) j) hj)).le
  change dist (x (q (q.symm i))) (c (η j)) ≤ 2 * L at hDist
  rwa [q.apply_symm_apply] at hDist

private theorem exists_axis_centered_force_of_labelled_radial_limit
    (m : Molecule) (Y : Configuration m) {r L : ℝ} (hr : 0 < r) (hL : 0 < L)
    (c : ι → Spatial) (η : Fin m.electrons → ι)
    (a : ι) (e : Spatial) (he : ‖e‖ = 1) (u : sobolevGraphClosure m.electrons)
    (hu : closedMass u = 1) (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hRoom : 16 * L < r) (T : Finset (Positions m.electrons)) (hT : 0 ∈ T)
    (σ : Positions m.electrons → ℝ) (hCancel : ∑ s ∈ T, σ s = 0)
    (β : ℝ) (hβ : 0 < β) :
    let b := spinMassAmplitude (fun s x => u.val (s, none) x)
    let d := finiteTranslateOverlap T ⟨0, hT⟩ (fun x => labelledPhysicalOverlapCutoff L (c ∘ η) x * b x)
    β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e) T σ d →
    ∃ k : Fin 3, ∃ w : sobolevGraphClosure m.electrons,
      (closedMassPair m.electrons u w).re = 0 ∧
      β / 6 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
        (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) u w) 0| := by
  intro b d hRadial
  have hRigid (x : Positions m.electrons) (hx : x ∈ labelledForceRigidSupport L c)
      (i : Fin m.electrons) : ∃ a, dist (x i) (c a) < r / 8 := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨a, ha.trans_lt (by linarith)⟩
  exact exists_cartesian_centered_polarized_force_ge_of_radial_overlap m Y r hr c a e he
    (labelledForceRigidSupport L c) u T ⟨0, hT⟩ σ (labelledPhysicalOverlapCutoff L (c ∘ η))
    (isClosed_labelledForceRigidSupport L c) hu hSep hRigid
    (contDiff_labelledPhysicalOverlapCutoff L (c ∘ η)) (hasCompactSupport_labelledPhysicalOverlapCutoff hL _)
    (fun x => (labelledPhysicalOverlapCutoff_unit_interval L (c ∘ η) x).1)
    (fun x => (labelledPhysicalOverlapCutoff_unit_interval L (c ∘ η) x).2)
    (labelledPhysicalOverlapCutoff_permuted_support hL c η) hCancel β hβ hRadial

/-- Two selected occupied labels give an actual Cartesian mixed-force
lower bound of ((p/4)ell^2r^{-4}) from their four-vertex overlap. -/
theorem exists_cartesian_centered_polarized_force_ge_of_mixed_labelled_overlap
    (m : Molecule) (Y : Configuration m) {r L ℓ p : ℝ}
    (hr : 0 < r) (hL : 0 < L) (hℓ : 0 < ℓ) (hp : 0 < p)
    (c : ι → Spatial) (η : Fin m.electrons → ι) (a b : ι) (hab : a ≠ b)
    (e : Spatial) (he : ‖e‖ = 1) (hcentres : c a - c b = r • e)
    (i j : Fin m.electrons) (hij : i ≠ j) (hi : η i = a) (hj : η j = b)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) (hScale : 4 * L + 3 * ℓ ≤ r / 100)
    (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1) :
    let T := physicalMixedForceShifts i j ℓ e
    let d := finiteTranslateOverlap T ⟨0, zero_mem_physicalMixedForceShifts i j ℓ e⟩
      (fun x => labelledPhysicalOverlapCutoff L (c ∘ η) x * spinMassAmplitude (fun s z => u.val (s, none) z) x)
    p / 2 ≤ (∫ x, d x ^ 2) →
    ∃ k : Fin 3, ∃ w : sobolevGraphClosure m.electrons,
      (closedMassPair m.electrons u w).re = 0 ∧
      (p / 4) * ℓ ^ 2 * r ^ (-4 : ℤ) ≤
        |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
          (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) u w) 0| := by
  intro T d hMass
  let A : Positions m.electrons := Pi.single i (ℓ • e)
  let B : Positions m.electrons := Pi.single j (ℓ • e)
  let β := (3 * p / 2) * ℓ ^ 2 * r ^ (-4 : ℤ)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have huv : ℓ • e ≠ 0 := smul_ne_zero hℓ.ne' (fun h => by simp [h] at he)
  have hA : A ≠ 0 := fun h => huv (by simpa only [A, Pi.single_eq_same, Pi.zero_apply] using congrFun h i)
  have hB : B ≠ 0 := fun h => huv (by simpa only [B, Pi.single_eq_same, Pi.zero_apply] using congrFun h j)
  have hAB : A ≠ B := fun h =>
    huv (by simpa only [A, B, Pi.single_eq_same, Pi.single_eq_of_ne hij] using congrFun h i)
  have hSum : A + B ≠ 0 := fun h =>
    huv (by simpa only [A, B, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
      add_zero, Pi.zero_apply] using congrFun h i)
  have hCancel : ∑ s ∈ T, electronMixedForceSigns A B s = 0 :=
    electronMixedForceSigns_sum_zero A B hA hB hAB hSum
  have hRadial : β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e)
      T (electronMixedForceSigns A B) d := by
    have hPa : (Pi.single a e : ι → Spatial) a = e := by simp
    have hPb : (Pi.single a e : ι → Spatial) b = 0 := by
      simp only [Pi.single_eq_of_ne hab.symm]
    exact fragmentTranslationPhysicalCoulombForce_mixed_overlap_integral_lower m Y hr hℓ hL c
      (Pi.single a e) hSep e he a b hcentres hPa hPb (c ∘ η) i j hij
      (congrArg c hi) (congrArg c hj) hScale u hMass
  obtain ⟨k, w, hOrth, hSlope⟩ := exists_axis_centered_force_of_labelled_radial_limit m Y hr hL c η
    a e he u hu hSep (by linarith) T (zero_mem_physicalMixedForceShifts i j ℓ e)
    (electronMixedForceSigns A B) hCancel β hβ hRadial
  refine ⟨k, w, hOrth, ?_⟩
  calc
    _ = β / 6 := by dsimp only [β]; ring
    _ ≤ _ := hSlope

omit [Fintype ι] in
theorem one_le_moving_nuclear_charge (m : Molecule) (ν : Fin m.nuclei → ι)
    (a : ι) (hA : ∃ j, ν j = a) :
    1 ≤ ∑ j ∈ Finset.univ.filter (fun j => ν j = a), (m.charge j : ℝ) := by
  obtain ⟨j, hj⟩ := hA
  have hOne : (1 : ℝ) ≤ (m.charge j : ℝ) := by exact_mod_cast Nat.succ_le_iff.2 (m.positive j)
  exact hOne.trans (Finset.single_le_sum (fun k _ => Nat.cast_nonneg _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))

/-- An empty moving fragment gives an actual Cartesian mixed-force
lower bound of ((p/12)Z_{mathrm{empty}}ell r^{-3}). -/
theorem exists_cartesian_centered_polarized_force_ge_of_empty_labelled_overlap
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (η : Fin m.electrons → ι)
    {r L ℓ H p : ℝ} (hr : 0 < r) (hL : 0 < L) (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hp : 0 < p)
    (c : ι → Spatial) (a b : ι) (e : Spatial) (he : ‖e‖ = 1) (hcentres : c a - c b = r • e)
    (i : Fin m.electrons) (hi : η i = b) (hEmpty : ∀ j, η j ≠ a) (hNucExists : ∃ j, ν j = a)
    (hNuc : ∀ j, dist (Y.val j) (c (ν j)) ≤ r / 8)
    (hNucMoved : ∀ j, ν j = a → dist (Y.val j) (c a) ≤ H)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b)) (hScale : H + 2 * L + 2 * ℓ ≤ r / 100)
    (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1) :
    let T := physicalSingleForceShifts i ℓ e
    let d := finiteTranslateOverlap T ⟨0, zero_mem_physicalSingleForceShifts i ℓ e⟩
      (fun x => labelledPhysicalOverlapCutoff L (c ∘ η) x * spinMassAmplitude (fun s z => u.val (s, none) z) x)
    let Z := ∑ j ∈ Finset.univ.filter (fun j => ν j = a), (m.charge j : ℝ)
    p / 2 ≤ (∫ x, d x ^ 2) →
    ∃ k : Fin 3, ∃ w : sobolevGraphClosure m.electrons,
      (closedMassPair m.electrons u w).re = 0 ∧
      (p / 12) * Z * ℓ * r ^ (-3 : ℤ) ≤
        |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
          (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) u w) 0| := by
  intro T d Z hMass
  let A : Positions m.electrons := Pi.single i (ℓ • e)
  let β := (p / 2) * Z * ℓ * r ^ (-3 : ℤ)
  have hZ : 0 < Z := zero_lt_one.trans_le (one_le_moving_nuclear_charge m ν a hNucExists)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have huv : ℓ • e ≠ 0 := smul_ne_zero hℓ.ne' (fun h => by simp [h] at he)
  have hA : A ≠ 0 := fun h => huv (by simpa only [A, Pi.single_eq_same, Pi.zero_apply] using congrFun h i)
  have hCancel : ∑ s ∈ T, electronFirstForceSigns s = 0 := electronFirstForceSigns_sum_zero A hA
  have hDir : (fun j : ι => if j = a then e else 0) = Pi.single a e := by
    funext j
    by_cases hj : j = a
    · subst j
      simp
    · simp [hj]
  have hRadial : β ≤ fragmentTranslationPhysicalForceOverlapLimit m Y r c (Pi.single a e)
      T electronFirstForceSigns d := by
    rw [← hDir]
    exact fragmentTranslationPhysicalCoulombForce_empty_overlap_integral_lower m Y ν η hr hℓ hL hH c
      hSep a b e he hcentres i hi hEmpty hNuc hNucMoved hScale u hMass
  obtain ⟨k, w, hOrth, hSlope⟩ := exists_axis_centered_force_of_labelled_radial_limit m Y hr hL c η
    a e he u hu hSep (by linarith) T (zero_mem_physicalSingleForceShifts i ℓ e)
    electronFirstForceSigns hCancel β hβ hRadial
  refine ⟨k, w, hOrth, ?_⟩
  calc
    _ = β / 6 := by dsimp only [β]; ring
    _ ≤ _ := hSlope

/-- For the selected labelled occupation, either occupied branch yields
one Cartesian mixed force with a common fourth-order lower bound. The
empty-fragment branch uses the reverse radial direction when required. -/
theorem exists_cartesian_centered_polarized_force_ge_of_occupied_labelled_overlap
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι) (η : Fin m.electrons → ι)
    {r L ℓ H p : ℝ} (hr : 1 ≤ r) (hL : 0 < L) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    (hH : 0 ≤ H) (hp : 0 < p) (c : ι → Spatial)
    (a b : ι) (hab : a ≠ b) (e : Spatial) (he : ‖e‖ = 1) (hcentres : c a - c b = r • e)
    (hSep : ∀ a b, a ≠ b → r ≤ dist (c a) (c b))
    (hScaleMixed : 4 * L + 3 * ℓ ≤ r / 100) (hScaleEmpty : H + 2 * L + 2 * ℓ ≤ r / 100)
    (hNucA : ∃ j, ν j = a) (hNucB : ∃ j, ν j = b)
    (hNucBound : ∀ j, dist (Y.val j) (c (ν j)) ≤ H)
    (hOccupied : ∃ i, η i = a ∨ η i = b)
    (u : sobolevGraphClosure m.electrons) (hu : closedMass u = 1) :
    let f := fun x => labelledPhysicalOverlapCutoff L (c ∘ η) x *
      spinMassAmplitude (fun s z => u.val (s, none) z) x
    (∀ (i : Fin m.electrons) (v : Spatial), ‖v‖ = 1 →
      p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalSingleForceShifts i ℓ v)
        ⟨0, zero_mem_physicalSingleForceShifts i ℓ v⟩ f x ^ 2) →
    (∀ (i j : Fin m.electrons), i ≠ j → ∀ (v : Spatial), ‖v‖ = 1 →
      p / 2 ≤ ∫ x, finiteTranslateOverlap (physicalMixedForceShifts i j ℓ v)
        ⟨0, zero_mem_physicalMixedForceShifts i j ℓ v⟩ f x ^ 2) →
    ∃ q : ι, (q = a ∨ q = b) ∧ ∃ k : Fin 3, ∃ w : sobolevGraphClosure m.electrons,
      (closedMassPair m.electrons u w).re = 0 ∧
      (p / 12) * ℓ ^ 2 * r ^ (-4 : ℤ) ≤
        |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
          (t • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (q, k))) u w) 0| := by
  intro f hMassSingle hMassMixed
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hNuc (j : Fin m.nuclei) : dist (Y.val j) (c (ν j)) ≤ r / 8 := by
    have h := hNucBound j
    linarith
  have hMoved (q : ι) (j : Fin m.nuclei) (hj : ν j = q) : dist (Y.val j) (c q) ≤ H := by
    simpa only [hj] using hNucBound j
  have hCompare (q : ι) (hq : ∃ j, ν j = q) :
      (p / 12) * ℓ ^ 2 * r ^ (-4 : ℤ) ≤
        (p / 12) * (∑ j ∈ Finset.univ.filter (fun j => ν j = q), (m.charge j : ℝ)) * ℓ * r ^ (-3 : ℤ) := by
    let Z := ∑ j ∈ Finset.univ.filter (fun j => ν j = q), (m.charge j : ℝ)
    have hZ : 1 ≤ Z := one_le_moving_nuclear_charge m ν q hq
    have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ
    have hℓZ : ℓ ^ 2 ≤ Z * ℓ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hℓ₁.trans hZ) hℓ.le
    have hExp : r ^ (-4 : ℤ) ≤ r ^ (-3 : ℤ) := zpow_le_zpow_right₀ hr (by norm_num)
    calc
      _ ≤ (p / 12) * (Z * ℓ) * r ^ (-3 : ℤ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hℓZ (by positivity)) hExp (by positivity) (by positivity)
      _ = _ := by change _ = (p / 12) * Z * ℓ * r ^ (-3 : ℤ); ring
  by_cases haOcc : ∃ i, η i = a
  · obtain ⟨i, hi⟩ := haOcc
    by_cases hbOcc : ∃ j, η j = b
    · obtain ⟨j, hj⟩ := hbOcc
      have hij : i ≠ j := fun h => hab (hi.symm.trans ((congrArg η h).trans hj))
      obtain ⟨k, w, hOrth, hSlope⟩ := exists_cartesian_centered_polarized_force_ge_of_mixed_labelled_overlap
        m Y hr₀ hL hℓ hp c η a b hab e he hcentres i j hij hi hj hSep hScaleMixed u hu (hMassMixed i j hij e he)
      have hCoeff : p / 12 ≤ p / 4 := by linarith
      have hLe := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg ℓ))
        (zpow_nonneg hr₀.le (-4 : ℤ))
      exact ⟨a, Or.inl rfl, k, w, hOrth, hLe.trans hSlope⟩
    · have hEmpty : ∀ j, η j ≠ b := fun j hj => hbOcc ⟨j, hj⟩
      have hNeg : ‖-e‖ = 1 := (norm_neg e).trans he
      have hCentreRev : c b - c a = r • (-e) := by rw [smul_neg, ← hcentres]; abel
      obtain ⟨k, w, hOrth, hSlope⟩ := exists_cartesian_centered_polarized_force_ge_of_empty_labelled_overlap
        m Y ν η hr₀ hL hℓ hH hp c b a (-e) hNeg hCentreRev i hi hEmpty hNucB hNuc (hMoved b)
        hSep hScaleEmpty u hu (hMassSingle i (-e) hNeg)
      exact ⟨b, Or.inr rfl, k, w, hOrth, (hCompare b hNucB).trans hSlope⟩
  · have hEmpty : ∀ j, η j ≠ a := fun j hj => haOcc ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hOccupied
    have hi' : η i = b := hi.resolve_left (hEmpty i)
    obtain ⟨k, w, hOrth, hSlope⟩ := exists_cartesian_centered_polarized_force_ge_of_empty_labelled_overlap
      m Y ν η hr₀ hL hℓ hH hp c a b e he hcentres i hi' hEmpty hNucA hNuc (hMoved a)
      hSep hScaleEmpty u hu (hMassSingle i e he)
    exact ⟨a, Or.inl rfl, k, w, hOrth, (hCompare a hNucA).trans hSlope⟩

end Isomerization
