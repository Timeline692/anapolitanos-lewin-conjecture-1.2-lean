import Isomerization.DecoupledFragmentEnergy
import Isomerization.Sesquilinear

open MeasureTheory
open scoped BigOperators ComplexConjugate ContDiff

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Only interactions internal to the assigned electron blocks are retained. -/
def decoupledElectronicPotential (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (x : Positions n) : ℝ :=
  restrictedElectronicPotential m₁ Y₁ S x + restrictedElectronicPotential m₂ Y₂ Sᶜ x

private def positiveCoulombPotential (m : Molecule) (Y : Configuration m) (x : Positions n) : ℝ :=
  repulsionSum (fun _ => 1) x + ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)

private theorem abs_restricted_le_positive (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) (x : Positions n) :
    |restrictedElectronicPotential m Y S x| ≤ positiveCoulombPotential m Y x := by
  let P (i j : Fin n) := if i < j then invDistance (x i) (x j) else 0
  let A (i : Fin n) := ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)
  have hP (i j : Fin n) : 0 ≤ P i j := by
    unfold P
    split_ifs
    · exact inv_nonneg.mpr dist_nonneg
    · exact le_rfl
  have hA (i : Fin n) : 0 ≤ A i := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr dist_nonneg)
  have hp : (∑ i ∈ S, ∑ j ∈ S, P i j) ≤ ∑ i, ∑ j, P i j := by
    calc
      _ ≤ ∑ i ∈ S, ∑ j, P i j := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hP i j
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
        Finset.sum_nonneg fun j _ => hP i j
  have ha : ∑ i ∈ S, A i ≤ ∑ i, A i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hA i
  have hp0 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, P i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hP i j
  have ha0 : 0 ≤ ∑ i ∈ S, A i := Finset.sum_nonneg fun i _ => hA i
  simp only [positiveCoulombPotential, restrictedElectronicPotential, repulsionSum, one_mul]
  change |(∑ i ∈ S, ∑ j ∈ S, P i j) - ∑ i ∈ S, A i| ≤ (∑ i, ∑ j, P i j) + ∑ i, A i
  rw [abs_le]
  constructor <;> linarith

private theorem measurable_restrictedElectronicPotential (m : Molecule) (Y : Configuration m)
    (S : Finset (Fin n)) : Measurable (restrictedElectronicPotential m Y S) := by
  rw [show restrictedElectronicPotential m Y S = fun x =>
    fragmentElectronicPotential m Y (electronicClusterFinSplit S x).1 from
    funext (restrictedElectronicPotential_eq_cluster m Y S)]
  exact (measurable_fragmentElectronicPotential m Y).comp
    (measurable_fst.comp (electronicClusterFinSplit S).measurable)

theorem measurable_decoupledElectronicPotential (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) :
    Measurable (decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S) :=
  (measurable_restrictedElectronicPotential m₁ Y₁ S).add
    (measurable_restrictedElectronicPotential m₂ Y₂ Sᶜ)

private theorem integrate_positiveCoulombPotential (m : Molecule) (Y : Configuration m)
    (ψ : Spinor n) (s : Spins n) (hψ : ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    Integrable (fun x => positiveCoulombPotential m Y x * ‖ψ s x‖ ^ 2) ∧
    (∫ x, positiveCoulombPotential m Y x * ‖ψ s x‖ ^ 2) =
      (∫ x, repulsionSum (fun _ => 1) x * ‖ψ s x‖ ^ 2) +
      ∑ i, ∑ a, (m.charge a : ℝ) * (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2) := by
  let w (x : Positions n) := ‖ψ s x‖ ^ 2
  have hw : Continuous w := hψ.1.continuous.norm.pow 2
  have hwc : HasCompactSupport w := hψ.2.norm.mono (by simp [w])
  have hP : Integrable (fun x => repulsionSum (fun _ => 1) x * w x) := by
    simp only [repulsionSum, Finset.sum_mul, one_mul]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    by_cases h : i < j
    · simpa only [if_pos h] using integrable_weighted_electron_electron i j hw hwc
    · simp [h]
  have hA (i : Fin n) (a : Fin m.nuclei) :
      Integrable (fun x => (m.charge a : ℝ) * (invDistance (x i) (Y.val a) * w x)) :=
    (integrable_weighted_electron_nucleus i (Y.val a) hw hwc).const_mul _
  change Integrable (fun x => positiveCoulombPotential m Y x * w x) ∧ _
  unfold positiveCoulombPotential
  simp only [add_mul, Finset.sum_mul, mul_assoc]
  refine ⟨hP.add (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun a _ => hA i a), ?_⟩
  rw [integral_add hP (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun a _ => hA i a)]
  congr 1
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun a _ => hA i a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun a _ => hA i a)]
  simp only [integral_const_mul, w]

/-- The decoupled electronic potential is infinitesimally form bounded, uniformly
in both nuclear configurations and the assigned labels. -/
theorem decoupled_potential_abs_integral_infinitesimal (m₁ m₂ : Molecule) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y₁ : Configuration m₁) (Y₂ : Configuration m₂)
      (S : Finset (Fin n)) (ψ : Spinor n),
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      (∀ s, Integrable (fun x => |decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S x| * ‖ψ s x‖ ^ 2)) ∧
      (∑ s, ∫ x, |decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S x| * ‖ψ s x‖ ^ 2) ≤
        ε * kineticEnergy ψ + C * mass ψ := by
  obtain ⟨C₁, hC₁, hbound₁⟩ := electronic_coulomb_sum_form_infinitesimal m₁ n (half_pos hε)
  obtain ⟨C₂, hC₂, hbound₂⟩ := electronic_coulomb_sum_form_infinitesimal m₂ n (half_pos hε)
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun Y₁ Y₂ S ψ hψ => ?_⟩
  let W := decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S
  have hW : Measurable W := measurable_decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S
  have hWa : Measurable (fun x => |W x|) := by simpa only [Real.norm_eq_abs] using hW.norm
  have hpoint (x : Positions n) : |W x| ≤
      positiveCoulombPotential m₁ Y₁ x + positiveCoulombPotential m₂ Y₂ x :=
    (abs_add_le _ _).trans (add_le_add (abs_restricted_le_positive m₁ Y₁ S x)
      (abs_restricted_le_positive m₂ Y₂ Sᶜ x))
  have hspin (s : Spins n) : Integrable (fun x => |W x| * ‖ψ s x‖ ^ 2) ∧
      (∫ x, |W x| * ‖ψ s x‖ ^ 2) ≤
        (∫ x, positiveCoulombPotential m₁ Y₁ x * ‖ψ s x‖ ^ 2) +
        (∫ x, positiveCoulombPotential m₂ Y₂ x * ‖ψ s x‖ ^ 2) := by
    have h₁ := (integrate_positiveCoulombPotential m₁ Y₁ ψ s (hψ s)).1
    have h₂ := (integrate_positiveCoulombPotential m₂ Y₂ ψ s (hψ s)).1
    have hle (x : Positions n) : |W x| * ‖ψ s x‖ ^ 2 ≤
        positiveCoulombPotential m₁ Y₁ x * ‖ψ s x‖ ^ 2 +
        positiveCoulombPotential m₂ Y₂ x * ‖ψ s x‖ ^ 2 := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hpoint x) (sq_nonneg _)
    have hI : Integrable (fun x => |W x| * ‖ψ s x‖ ^ 2) := by
      refine (h₁.add h₂).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact (hWa.mul ((hψ s).1.continuous.norm.pow 2).measurable).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        exact hle x
    exact ⟨hI, by rw [← integral_add h₁ h₂]; exact integral_mono hI (h₁.add h₂) hle⟩
  refine ⟨fun s => (hspin s).1, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => (hspin s).2)
  simp only [Finset.sum_add_distrib, (integrate_positiveCoulombPotential m₁ Y₁ ψ _ (hψ _)).2,
    (integrate_positiveCoulombPotential m₂ Y₂ ψ _ (hψ _)).2] at hsum
  change _ ≤ (electronRepulsionEnergy ψ + fragmentElectronNuclearAttraction m₁ Y₁ n ψ) +
    (electronRepulsionEnergy ψ + fragmentElectronNuclearAttraction m₂ Y₂ n ψ) at hsum
  exact hsum.trans (by linarith only [hbound₁ Y₁ ψ hψ, hbound₂ Y₂ ψ hψ])

/-- The mixed potential-density matrix element, conjugate-linear in the first spinor. -/
def decoupledPotentialPairDensity (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n))
    (φ ψ : Spinor n) (s : Spins n) (x : Positions n) : ℂ :=
  (decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S x : ℂ) * conj (φ s x) * ψ s x

def decoupledPotentialPair (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (φ ψ : Spinor n) : ℂ :=
  ∑ s, ∫ x, decoupledPotentialPairDensity m₁ Y₁ m₂ Y₂ S φ ψ s x

private theorem potentialDensity_cauchySchwarz (W : Positions n → ℝ) (hW : Measurable W)
    {f g : Positions n → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hIWf : Integrable (fun x => |W x| * ‖f x‖ ^ 2))
    (hIWg : Integrable (fun x => |W x| * ‖g x‖ ^ 2)) :
    Integrable (fun x => (W x : ℂ) * conj (f x) * g x) ∧
    ‖∫ x, (W x : ℂ) * conj (f x) * g x‖ ≤
      Real.sqrt (∫ x, |W x| * ‖f x‖ ^ 2) * Real.sqrt (∫ x, |W x| * ‖g x‖ ^ 2) := by
  let a (x : Positions n) := Real.sqrt |W x| * ‖f x‖
  let b (x : Positions n) := Real.sqrt |W x| * ‖g x‖
  have hWa : Measurable (fun x => |W x|) := by simpa only [Real.norm_eq_abs] using hW.norm
  have aSq (x : Positions n) : a x ^ 2 = |W x| * ‖f x‖ ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have bSq (x : Positions n) : b x ^ 2 = |W x| * ‖g x‖ ^ 2 := by
    simp only [b, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have ha : MemLp a 2 volume :=
    (memLp_two_iff_integrable_sq (hWa.sqrt.mul hf.norm.measurable).aestronglyMeasurable).2
      (hIWf.congr (Filter.Eventually.of_forall fun x => (aSq x).symm))
  have hb : MemLp b 2 volume :=
    (memLp_two_iff_integrable_sq (hWa.sqrt.mul hg.norm.measurable).aestronglyMeasurable).2
      (hIWg.congr (Filter.Eventually.of_forall fun x => (bSq x).symm))
  have hp : Integrable (fun x => a x * b x) := memLp_one_iff_integrable.1 (hb.mul' ha)
  have heq (x : Positions n) : ‖(W x : ℂ) * conj (f x) * g x‖ = a x * b x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    simp only [a, b]
    linear_combination -(‖f x‖ * ‖g x‖) * (Real.sq_sqrt (abs_nonneg (W x)))
  refine ⟨hp.mono' ?_ (Filter.Eventually.of_forall fun x => (heq x).le), ?_⟩
  · exact (((Complex.continuous_ofReal.measurable.comp hW).mul
      (Complex.continuous_conj.measurable.comp hf.measurable)).mul hg.measurable).aestronglyMeasurable
  calc
    _ ≤ ∫ x, ‖(W x : ℂ) * conj (f x) * g x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, a x * b x := integral_congr_ae (Filter.Eventually.of_forall heq)
    _ ≤ _ := by
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (f := a) (g := b)
        (Filter.Eventually.of_forall fun x => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (f x)))
        (Filter.Eventually.of_forall fun x => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (g x)))
        (by simpa using ha) (by simpa using hb)
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, aSq, bSq] using h

theorem decoupledPotentialPair_infinitesimal (m₁ m₂ : Molecule) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y₁ : Configuration m₁) (Y₂ : Configuration m₂)
      (S : Finset (Fin n)) (φ ψ : Spinor n),
      (∀ s, ContDiff ℝ ∞ (φ s) ∧ HasCompactSupport (φ s)) →
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      (∀ s, Integrable (decoupledPotentialPairDensity m₁ Y₁ m₂ Y₂ S φ ψ s)) ∧
      ‖decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ ψ‖ ≤
        Real.sqrt (ε * kineticEnergy φ + C * mass φ) *
          Real.sqrt (ε * kineticEnergy ψ + C * mass ψ) := by
  obtain ⟨C, hC, hbound⟩ := decoupled_potential_abs_integral_infinitesimal m₁ m₂ n hε
  refine ⟨C, hC, fun Y₁ Y₂ S φ ψ hφ hψ => ?_⟩
  let W := decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S
  have hW : Measurable W := measurable_decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S
  let A (s : Spins n) := ∫ x, |W x| * ‖φ s x‖ ^ 2
  let B (s : Spins n) := ∫ x, |W x| * ‖ψ s x‖ ^ 2
  have hA (s : Spins n) : 0 ≤ A s := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hB (s : Spins n) : 0 ≤ B s := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hp (s : Spins n) := potentialDensity_cauchySchwarz W hW (hφ s).1.continuous
    (hψ s).1.continuous ((hbound Y₁ Y₂ S φ hφ).1 s) ((hbound Y₁ Y₂ S ψ hψ).1 s)
  refine ⟨fun s => (hp s).1, ?_⟩
  calc
    _ ≤ ∑ s, ‖∫ x, decoupledPotentialPairDensity m₁ Y₁ m₂ Y₂ S φ ψ s x‖ := norm_sum_le _ _
    _ ≤ ∑ s, Real.sqrt (A s) * Real.sqrt (B s) := Finset.sum_le_sum fun s _ => (hp s).2
    _ ≤ Real.sqrt (∑ s, A s) * Real.sqrt (∑ s, B s) := Real.sum_sqrt_mul_sqrt_le Finset.univ hA hB
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (hbound Y₁ Y₂ S φ hφ).2)
      (Real.sqrt_le_sqrt (hbound Y₁ Y₂ S ψ hψ).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem decoupledPotentialPair_conj_symm (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (φ ψ : Spinor n) :
    conj (decoupledPotentialPair m₁ Y₁ m₂ Y₂ S φ ψ) =
      decoupledPotentialPair m₁ Y₁ m₂ Y₂ S ψ φ := by
  unfold decoupledPotentialPair
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [decoupledPotentialPairDensity, mul_assoc, mul_comm]

theorem decoupledPotentialPair_self (m₁ : Molecule) (Y₁ : Configuration m₁)
    (m₂ : Molecule) (Y₂ : Configuration m₂) (S : Finset (Fin n)) (ψ : Spinor n) :
    decoupledPotentialPair m₁ Y₁ m₂ Y₂ S ψ ψ =
      ((∑ s, ∫ x, decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S x * ‖ψ s x‖ ^ 2 : ℝ) : ℂ) := by
  unfold decoupledPotentialPair
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [decoupledPotentialPairDensity, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_mul _ _).symm

/-- The decoupled diagonal consists of total kinetic energy, the two
intracluster nuclear constants, and the signed decoupled electronic expectation. -/
theorem decoupledTwoFragmentEnergy_eq_kinetic_mass_potential
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (S : Finset (Fin n)) (ψ : Spinor n)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ =
      kineticEnergy ψ + (nuclearRepulsion m₁ Y₁ + nuclearRepulsion m₂ Y₂) * mass ψ +
        (decoupledPotentialPair m₁ Y₁ m₂ Y₂ S ψ ψ).re := by
  let K (s : Spins n) (x : Positions n) :=
    ∑ i, ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2
  let N := nuclearRepulsion m₁ Y₁ + nuclearRepulsion m₂ Y₂
  let w (s : Spins n) (x : Positions n) := ‖ψ s x‖ ^ 2
  let V := decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S
  have hK (s : Spins n) (i : Fin n) : Integrable (fun x =>
      ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2) := by
    refine integrable_finset_sum _ fun j _ => ?_
    exact continuous_compact_mass_integrable
      (((hψ s).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hψ s).2.fderiv_apply ℝ (coordinateDirection i j))
  have hN (s : Spins n) : Integrable (fun x => N * w s x) :=
    (continuous_compact_mass_integrable (hψ s).1.continuous (hψ s).2).const_mul _
  have hpoint (s : Spins n) (x : Positions n) :
      restrictedFragmentFormDensity m₁ Y₁ S ψ s x +
        restrictedFragmentFormDensity m₂ Y₂ Sᶜ ψ s x =
        K s x + N * w s x + V x * w s x := by
    unfold restrictedFragmentFormDensity
    have hsplit := Finset.sum_add_sum_compl S (fun i =>
      ∑ j, ‖fderiv ℝ (ψ s) x (coordinateDirection i j)‖ ^ 2)
    dsimp [K, N, w, V, decoupledElectronicPotential]
    rw [← hsplit]
    ring
  have hKI (s : Spins n) : Integrable (K s) := integrable_finset_sum Finset.univ fun i _ => hK s i
  have hV (s : Spins n) : Integrable (fun x => V x * w s x) := by
    have hI := (restrictedFragmentFormDensity_integrable m₁ Y₁ S ψ hψ s).add
      (restrictedFragmentFormDensity_integrable m₂ Y₂ Sᶜ ψ hψ s)
    refine (hI.sub ((hKI s).add (hN s))).congr
      (Filter.Eventually.of_forall fun x => ?_)
    change restrictedFragmentFormDensity m₁ Y₁ S ψ s x +
      restrictedFragmentFormDensity m₂ Y₂ Sᶜ ψ s x - (K s x + N * w s x) = _
    rw [hpoint, add_sub_cancel_left]
  rw [decoupledPotentialPair_self, Complex.ofReal_re]
  unfold decoupledTwoFragmentEnergy restrictedFragmentEnergy kineticEnergy mass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_add (restrictedFragmentFormDensity_integrable m₁ Y₁ S ψ hψ s)
    (restrictedFragmentFormDensity_integrable m₂ Y₂ Sᶜ ψ hψ s)]
  simp_rw [hpoint]
  have hKN : Integrable (fun x => K s x + N * w s x) := (hKI s).add (hN s)
  rw [integral_add hKN (hV s), integral_add (hKI s) (hN s), integral_const_mul]
  unfold K electronKineticEnergy
  rw [integral_finset_sum _ (fun i _ => hK s i)]

theorem decoupledTwoFragmentEnergy_graph_lower (m₁ m₂ : Molecule) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y₁ : Configuration m₁) (Y₂ : Configuration m₂)
      (S : Finset (Fin n)) (ψ : Spinor n),
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      (1 / 2 : ℝ) * kineticEnergy ψ - C * mass ψ ≤ decoupledTwoFragmentEnergy m₁ Y₁ m₂ Y₂ S ψ := by
  obtain ⟨C, hC, hbound⟩ := decoupled_potential_abs_integral_infinitesimal m₁ m₂ n
    (ε := 1 / 2) (by norm_num)
  refine ⟨C, hC, fun Y₁ Y₂ S ψ hψ => ?_⟩
  let V := decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S
  have hV := hbound Y₁ Y₂ S ψ hψ
  have hspin (s : Spins n) : -(∫ x, |V x| * ‖ψ s x‖ ^ 2) ≤ ∫ x, V x * ‖ψ s x‖ ^ 2 := by
    have hI : Integrable (fun x => V x * ‖ψ s x‖ ^ 2) := by
      refine (hV.1 s).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((measurable_decoupledElectronicPotential m₁ Y₁ m₂ Y₂ S).mul
          ((hψ s).1.continuous.norm.pow 2).measurable).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ s x‖)]
    rw [← integral_neg]
    exact integral_mono (hV.1 s).neg hI fun x => by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _)
  have hVlower := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hspin s)
  rw [Finset.sum_neg_distrib] at hVlower
  have hmass : 0 ≤ mass ψ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hN : 0 ≤ (nuclearRepulsion m₁ Y₁ + nuclearRepulsion m₂ Y₂) * mass ψ :=
    mul_nonneg (add_nonneg (nuclearRepulsion_nonneg m₁ Y₁) (nuclearRepulsion_nonneg m₂ Y₂)) hmass
  rw [decoupledTwoFragmentEnergy_eq_kinetic_mass_potential m₁ Y₁ m₂ Y₂ S ψ hψ,
    decoupledPotentialPair_self, Complex.ofReal_re]
  exact by linarith only [hV.2, hVlower, hN]

end Isomerization
