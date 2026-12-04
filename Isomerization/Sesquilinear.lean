import Isomerization.FormMetric
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory
open scoped BigOperators ComplexConjugate ContDiff

noncomputable section

namespace Isomerization

theorem measurable_fragmentElectronicPotential {k : ℕ} (m : Molecule) (Y : Configuration m) :
    Measurable (fun x : Positions k => fragmentElectronicPotential m Y x) := by
  change Measurable (fun x : Positions k => repulsionSum (fun _ => 1) x -
    ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a))
  apply Measurable.sub
  · unfold repulsionSum
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    by_cases hij : i < j
    · simp only [if_pos hij, one_mul, invDistance]
      exact ((measurable_pi_apply i).dist (measurable_pi_apply j)).inv
    · simp only [if_neg hij]
      exact measurable_const
  · apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro a _
    exact measurable_const.mul (((measurable_pi_apply i).dist measurable_const).inv)

/-- The contribution of one spin component to the electronic potential form. -/
def electronicPotentialPairDensity {k : ℕ} (m : Molecule) (Y : Configuration m)
    (φ ψ : Spinor k) (s : Spins k) (x : Positions k) : ℂ :=
  (fragmentElectronicPotential m Y x : ℂ) * conj (φ s x) * ψ s x

/-- The electronic Coulomb pairing, conjugate-linear in its first argument. -/
def electronicPotentialPair {k : ℕ} (m : Molecule) (Y : Configuration m)
    (φ ψ : Spinor k) : ℂ :=
  ∑ s, ∫ x, electronicPotentialPairDensity m Y φ ψ s x

/-- The absolute potential expectation that controls the mixed pairing. -/
def weightedPotentialMass {k : ℕ} (m : Molecule) (Y : Configuration m) (ψ : Spinor k) : ℝ :=
  ∑ s, ∫ x, |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2

private theorem electronicPotentialPairDensity_bound {k : ℕ} (m : Molecule)
    (Y : Configuration m) (φ ψ : Spinor k) (s : Spins k)
    (hφ : Continuous (φ s)) (hψ : Continuous (ψ s))
    (hf : Integrable (fun x => |fragmentElectronicPotential m Y x| * ‖φ s x‖ ^ 2))
    (hg : Integrable (fun x => |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2)) :
    Integrable (electronicPotentialPairDensity m Y φ ψ s) ∧
    ‖∫ x, electronicPotentialPairDensity m Y φ ψ s x‖ ≤
      Real.sqrt (∫ x, |fragmentElectronicPotential m Y x| * ‖φ s x‖ ^ 2) *
        Real.sqrt (∫ x, |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2) := by
  let W : Positions k → ℝ := fun x => fragmentElectronicPotential m Y x
  let a : Positions k → ℝ := fun x => Real.sqrt |W x| * ‖φ s x‖
  let b : Positions k → ℝ := fun x => Real.sqrt |W x| * ‖ψ s x‖
  have hW : Measurable W := measurable_fragmentElectronicPotential m Y
  have hWa : Measurable (fun x => |W x|) := by simpa only [Real.norm_eq_abs] using hW.norm
  have ha : Measurable a := hWa.sqrt.mul hφ.norm.measurable
  have hb : Measurable b := hWa.sqrt.mul hψ.norm.measurable
  have aSq (x : Positions k) : a x ^ 2 = |W x| * ‖φ s x‖ ^ 2 := by
    rw [show a x = Real.sqrt |W x| * ‖φ s x‖ from rfl, mul_pow,
      Real.sq_sqrt (abs_nonneg _)]
  have bSq (x : Positions k) : b x ^ 2 = |W x| * ‖ψ s x‖ ^ 2 := by
    rw [show b x = Real.sqrt |W x| * ‖ψ s x‖ from rfl, mul_pow,
      Real.sq_sqrt (abs_nonneg _)]
  have an (x : Positions k) : 0 ≤ a x := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have bn (x : Positions k) : 0 ≤ b x := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hLa : MemLp a 2 volume := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).2
    (hf.congr (Filter.Eventually.of_forall fun x => (aSq x).symm))
  have hLb : MemLp b 2 volume := (memLp_two_iff_integrable_sq hb.aestronglyMeasurable).2
    (hg.congr (Filter.Eventually.of_forall fun x => (bSq x).symm))
  have hprod : Integrable (fun x => a x * b x) :=
    memLp_one_iff_integrable.1 (hLb.mul' hLa)
  have norm_eq (x : Positions k) :
      ‖electronicPotentialPairDensity m Y φ ψ s x‖ = a x * b x := by
    change ‖(W x : ℂ) * conj (φ s x) * ψ s x‖ = _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    change |W x| * ‖φ s x‖ * ‖ψ s x‖ =
      (Real.sqrt |W x| * ‖φ s x‖) * (Real.sqrt |W x| * ‖ψ s x‖)
    linear_combination
      - (‖φ s x‖ * ‖ψ s x‖) * (Real.sq_sqrt (abs_nonneg (W x)))
  refine ⟨hprod.mono' ?_ (Filter.Eventually.of_forall fun x => (norm_eq x).le), ?_⟩
  · exact (((Complex.continuous_ofReal.measurable.comp hW).mul
      (Complex.continuous_conj.measurable.comp hφ.measurable)).mul
        hψ.measurable).aestronglyMeasurable
  calc
    _ ≤ ∫ x, ‖electronicPotentialPairDensity m Y φ ψ s x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, a x * b x := integral_congr_ae (Filter.Eventually.of_forall norm_eq)
    _ ≤ _ := by
      have hp := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall an) (Filter.Eventually.of_forall bn)
        (by simpa using hLa) (by simpa using hLb)
      simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, aSq, bSq] using hp

/-- Weighted Cauchy--Schwarz bounds the actual Coulomb matrix element. -/
theorem electronicPotentialPair_bound {k : ℕ} (m : Molecule) (Y : Configuration m)
    (φ ψ : Spinor k)
    (hφ : ∀ s, ContDiff ℝ ∞ (φ s) ∧ HasCompactSupport (φ s))
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    (∀ s, Integrable (electronicPotentialPairDensity m Y φ ψ s)) ∧
    ‖electronicPotentialPair m Y φ ψ‖ ≤
      Real.sqrt (weightedPotentialMass m Y φ) * Real.sqrt (weightedPotentialMass m Y ψ) := by
  obtain ⟨C, _, hC⟩ := electronic_potential_abs_integral_form_infinitesimal m k zero_lt_one
  have hspin (s : Spins k) :=
    electronicPotentialPairDensity_bound m Y φ ψ s (hφ s).1.continuous (hψ s).1.continuous
      ((hC Y φ hφ).1 s) ((hC Y ψ hψ).1 s)
  let A : Spins k → ℝ := fun s => ∫ x, |fragmentElectronicPotential m Y x| * ‖φ s x‖ ^ 2
  let B : Spins k → ℝ := fun s => ∫ x, |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2
  have hA (s : Spins k) : 0 ≤ A s := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hB (s : Spins k) : 0 ≤ B s := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  refine ⟨fun s => (hspin s).1, ?_⟩
  calc
    _ ≤ ∑ s, ‖∫ x, electronicPotentialPairDensity m Y φ ψ s x‖ := norm_sum_le _ _
    _ ≤ ∑ s, Real.sqrt (A s) * Real.sqrt (B s) := Finset.sum_le_sum fun s _ => (hspin s).2
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le Finset.univ hA hB

/-- Relative form bounds for both arguments of the Coulomb matrix element,
with constants uniform in nuclear geometry. -/
theorem electronicPotentialPair_infinitesimal (m : Molecule) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (φ ψ : Spinor k),
      (∀ s, ContDiff ℝ ∞ (φ s) ∧ HasCompactSupport (φ s)) →
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      ‖electronicPotentialPair m Y φ ψ‖ ≤
        Real.sqrt (ε * kineticEnergy φ + C * mass φ) *
          Real.sqrt (ε * kineticEnergy ψ + C * mass ψ) := by
  obtain ⟨C, hC, hbound⟩ := electronic_potential_abs_integral_form_infinitesimal m k hε
  refine ⟨C, hC, fun Y φ ψ hφ hψ => (electronicPotentialPair_bound m Y φ ψ hφ hψ).2.trans ?_⟩
  exact mul_le_mul (Real.sqrt_le_sqrt (hbound Y φ hφ).2)
    (Real.sqrt_le_sqrt (hbound Y ψ hψ).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem electronicPotentialPair_conj_symm {k : ℕ} (m : Molecule) (Y : Configuration m)
    (φ ψ : Spinor k) :
    conj (electronicPotentialPair m Y φ ψ) = electronicPotentialPair m Y ψ φ := by
  unfold electronicPotentialPair
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [electronicPotentialPairDensity, mul_assoc, mul_comm]

private theorem electronicPotentialPair_add_right {k : ℕ} (m : Molecule) (Y : Configuration m)
    (φ ψ χ : FermionFormCore k) :
    electronicPotentialPair m Y φ.val (ψ + χ).val =
      electronicPotentialPair m Y φ.val ψ.val + electronicPotentialPair m Y φ.val χ.val := by
  unfold electronicPotentialPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hψ := (electronicPotentialPair_bound m Y φ.val ψ.val φ.property.2 ψ.property.2).1 s
  have hχ := (electronicPotentialPair_bound m Y φ.val χ.val φ.property.2 χ.property.2).1 s
  rw [← integral_add hψ hχ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [electronicPotentialPairDensity, mul_add]

private theorem electronicPotentialPair_smul_right {k : ℕ} (m : Molecule) (Y : Configuration m)
    (c : ℂ) (φ ψ : FermionFormCore k) :
    electronicPotentialPair m Y φ.val (c • ψ).val = c * electronicPotentialPair m Y φ.val ψ.val := by
  unfold electronicPotentialPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [electronicPotentialPairDensity, mul_assoc, mul_comm, mul_left_comm]

/-- The electronic potential pair is Hermitian and sesquilinear on the
fermionic smooth core. -/
def electronicPotentialSesquilinear {k : ℕ} (m : Molecule) (Y : Configuration m) :
    FermionFormCore k →ₛₗ[starRingEnd ℂ] FermionFormCore k →ₗ[ℂ] ℂ where
  toFun φ :=
    { toFun := fun ψ => electronicPotentialPair m Y φ.val ψ.val
      map_add' := electronicPotentialPair_add_right m Y φ
      map_smul' := fun c ψ => electronicPotentialPair_smul_right m Y c φ ψ }
  map_add' φ χ := by
    ext ψ
    change electronicPotentialPair m Y (φ + χ).val ψ.val =
      electronicPotentialPair m Y φ.val ψ.val + electronicPotentialPair m Y χ.val ψ.val
    rw [← electronicPotentialPair_conj_symm m Y ψ.val (φ + χ).val,
      electronicPotentialPair_add_right m Y ψ φ χ, map_add,
      electronicPotentialPair_conj_symm, electronicPotentialPair_conj_symm]
  map_smul' c φ := by
    ext ψ
    change electronicPotentialPair m Y (c • φ).val ψ.val =
      conj c * electronicPotentialPair m Y φ.val ψ.val
    rw [← electronicPotentialPair_conj_symm m Y ψ.val (c • φ).val,
      electronicPotentialPair_smul_right m Y c ψ φ, map_mul, electronicPotentialPair_conj_symm]

/-- On the diagonal the complex pairing is the electronic potential term
of the original variational form. -/
theorem electronicPotentialPair_self {k : ℕ} (m : Molecule) (Y : Configuration m)
    (ψ : Spinor k) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    electronicPotentialPair m Y ψ ψ =
      ((electronRepulsionEnergy ψ - fragmentElectronNuclearAttraction m Y k ψ : ℝ) : ℂ) := by
  rw [← fragmentElectronicPotential_expectation m Y ψ hψ]
  unfold electronicPotentialPair
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [electronicPotentialPairDensity, mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq]
  exact (Complex.ofReal_mul _ _).symm

/-- The Coulomb pairing is bounded in the derivative graph norm, with one
constant for every admissible nuclear configuration. -/
theorem electronicPotentialSesquilinear_graph_bound (m : Molecule) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Configuration m) (φ ψ : FermionFormCore k),
      ‖electronicPotentialSesquilinear m Y φ ψ‖ ≤
        K * ‖formCoreGraph k φ‖ * ‖formCoreGraph k ψ‖ := by
  obtain ⟨C, hC, hbound⟩ := electronicPotentialPair_infinitesimal m k zero_lt_one
  let K := C + 1
  have hK : 0 ≤ K := add_nonneg hC zero_le_one
  have h (u : FermionFormCore k) :
      Real.sqrt (1 * kineticEnergy u.val + C * mass u.val) ≤
        Real.sqrt K * ‖formCoreGraph k u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (formCoreGraph k u)), ← Real.sqrt_mul hK]
    apply Real.sqrt_le_sqrt
    rw [formCoreGraph_norm_sq]
    have hM : 0 ≤ mass u.val := Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
    dsimp [K]
    nlinarith [mul_nonneg hC (kineticEnergy_nonneg u.val)]
  refine ⟨K, hK, fun Y φ ψ => ?_⟩
  change ‖electronicPotentialPair m Y φ.val ψ.val‖ ≤ _
  calc
    _ ≤ Real.sqrt (1 * kineticEnergy φ.val + C * mass φ.val) *
        Real.sqrt (1 * kineticEnergy ψ.val + C * mass ψ.val) :=
      hbound Y φ.val ψ.val φ.property.2 ψ.property.2
    _ ≤ (Real.sqrt K * ‖formCoreGraph k φ‖) * (Real.sqrt K * ‖formCoreGraph k ψ‖) :=
      mul_le_mul (h φ) (h ψ) (Real.sqrt_nonneg _) (by positivity)
    _ = K * ‖formCoreGraph k φ‖ * ‖formCoreGraph k ψ‖ := by
      calc
        _ = (Real.sqrt K) ^ 2 * ‖formCoreGraph k φ‖ * ‖formCoreGraph k ψ‖ := by ring
        _ = _ := by rw [Real.sq_sqrt hK]

end Isomerization
