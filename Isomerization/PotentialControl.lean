import Isomerization.FragmentContinuity

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

private theorem sum_coordinate_bounds {k : ℕ} {J : Type*} [Fintype J]
    (ψ : Spinor k) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (pair : Spins k → Fin k → J → ℝ) {η C : ℝ}
    (bound : ∀ s i j, pair s i j ≤
      η * electronKineticEnergy ψ s i + C * (∫ x, ‖ψ s x‖ ^ 2)) :
    (∑ s, ∑ i, ∑ j, w j * pair s i j) ≤
      (η * (∑ j, w j)) * kineticEnergy ψ +
        (C * (k : ℝ) * (∑ j, w j)) * mass ψ := by
  calc
    _ ≤ ∑ s, ∑ i, ∑ j, w j *
        (η * electronKineticEnergy ψ s i + C * (∫ x, ‖ψ s x‖ ^ 2)) := by
      exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (bound s i j) (hw j)
    _ = _ := by
      have hspin (s : Spins k) :
          (∑ i, ∑ j, w j * (η * electronKineticEnergy ψ s i +
            C * (∫ x, ‖ψ s x‖ ^ 2))) =
          (η * (∑ j, w j)) * (∑ i, electronKineticEnergy ψ s i) +
            (C * (k : ℝ) * (∑ j, w j)) * (∫ x, ‖ψ s x‖ ^ 2) := by
        simp only [← Finset.sum_mul, mul_add, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      simp only [hspin, Finset.sum_add_distrib, ← Finset.mul_sum, kineticEnergy, mass]

private theorem electronRepulsionEnergy_pair_sum {k : ℕ} (ψ : Spinor k)
    (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    electronRepulsionEnergy ψ =
      ∑ s, ∑ i, ∑ j, if i < j then (∫ x, invDistance (x i) (x j) * ‖ψ s x‖ ^ 2) else 0 := by
  unfold electronRepulsionEnergy repulsionSum
  apply Finset.sum_congr rfl
  intro s _
  let pair := fun (i j : Fin k) (x : Positions k) =>
    (if i < j then invDistance (x i) (x j) else 0) * ‖ψ s x‖ ^ 2
  have hp (i j : Fin k) : Integrable (pair i j) := by
    by_cases hij : i < j
    · simpa only [pair, if_pos hij] using integrable_weighted_electron_electron i j
        ((hψ s).1.continuous.norm.pow 2) ((hψ s).2.norm.mono fun _ => by simp)
    · simp [pair, hij]
  simp only [one_mul, Finset.sum_mul]
  change (∫ x, ∑ i, ∑ j, pair i j x) = _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hp i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hp i j)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j <;> simp [pair, hij]

/-- The combined positive electron--electron and electron--nucleus
expectations are infinitesimally form bounded on the unnormalized smooth
compact core, uniformly in the nuclear configuration. -/
theorem electronic_coulomb_sum_form_infinitesimal (m : Molecule) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (ψ : Spinor k),
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      electronRepulsionEnergy ψ + fragmentElectronNuclearAttraction m Y k ψ ≤
        ε * kineticEnergy ψ + C * mass ψ := by
  let D : ℝ := (k : ℝ) + (m.electrons : ℝ)
  let η := ε / (D + 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hD1 : 0 < D + 1 := by positivity
  have hη : 0 < η := div_pos hε hD1
  have hηD : η * D ≤ ε := calc
    _ ≤ η * (D + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
    _ = ε := div_mul_cancel₀ ε hD1.ne'
  obtain ⟨CA, hCA, hatt⟩ := electron_nucleus_form_infinitesimal hη
  obtain ⟨CR, hCR, hrep⟩ := electron_electron_form_infinitesimal hη
  refine ⟨CR * (k : ℝ) * (k : ℝ) + CA * (k : ℝ) * m.electrons, by positivity, ?_⟩
  intro Y ψ hψ
  have hA := sum_coordinate_bounds ψ (fun a : Fin m.nuclei => (m.charge a : ℝ))
    (fun _ => Nat.cast_nonneg _) (fun s i a =>
      ∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2)
    (fun s i a => hatt k i (Y.val a) (ψ s) (hψ s).1 (hψ s).2)
  change fragmentElectronNuclearAttraction m Y k ψ ≤ _ at hA
  rw [show (∑ a, (m.charge a : ℝ)) = m.electrons by simp [Molecule.electrons]] at hA
  have hR := sum_coordinate_bounds ψ (fun _ : Fin k => (1 : ℝ)) (fun _ => zero_le_one)
    (fun s i j => if i < j then (∫ x, invDistance (x i) (x j) * ‖ψ s x‖ ^ 2) else 0)
    (η := η) (C := CR) (fun s i j => by
      by_cases hij : i < j
      · simpa only [if_pos hij] using hrep k i j (ψ s) (ne_of_lt hij) (hψ s).1 (hψ s).2
      · have hkin : 0 ≤ electronKineticEnergy ψ s i :=
          integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hmass : 0 ≤ ∫ x, ‖ψ s x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        simpa only [if_neg hij] using
          add_nonneg (mul_nonneg hη.le hkin) (mul_nonneg hCR hmass))
  simp only [one_mul, ← electronRepulsionEnergy_pair_sum ψ hψ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hR
  have hK : (η * D) * kineticEnergy ψ ≤ ε * kineticEnergy ψ :=
    mul_le_mul_of_nonneg_right hηD (kineticEnergy_nonneg ψ)
  dsimp [D] at hK
  linarith only [hA, hR, hK]

/-- Absolute relative form bound for the signed electronic Coulomb
potential. The nuclear repulsion contributes a separate scalar multiple
of the mass to the clamped-nuclei quadratic form. -/
theorem electronic_potential_form_infinitesimal (m : Molecule) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (ψ : Spinor k),
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      |electronRepulsionEnergy ψ - fragmentElectronNuclearAttraction m Y k ψ| ≤
        ε * kineticEnergy ψ + C * mass ψ := by
  obtain ⟨C, hC, hbound⟩ := electronic_coulomb_sum_form_infinitesimal m k hε
  refine ⟨C, hC, fun Y ψ hψ => le_trans ?_ (hbound Y ψ hψ)⟩
  rw [abs_le]
  constructor <;> linarith only [electronRepulsionEnergy_nonneg ψ,
    fragmentElectronNuclearAttraction_nonneg m Y k ψ]

private def nuclearAttractionPotential (m : Molecule) (Y : Configuration m)
    {k : ℕ} (x : Positions k) : ℝ :=
  ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a)

/-- The position-dependent electronic potential in a fixed nuclear geometry.
The occupation (k) need not equal the total nuclear charge. -/
def fragmentElectronicPotential (m : Molecule) (Y : Configuration m)
    {k : ℕ} (x : Positions k) : ℝ :=
  repulsionSum (fun _ => 1) x - nuclearAttractionPotential m Y x

private theorem weighted_fragment_potential_components {k : ℕ} (m : Molecule)
    (Y : Configuration m) {w : Positions k → ℝ} (hw : Continuous w) (hc : HasCompactSupport w) :
    Integrable (fun x => repulsionSum (fun _ => 1) x * w x) ∧
    Integrable (fun x => nuclearAttractionPotential m Y x * w x) ∧
    (∫ x, nuclearAttractionPotential m Y x * w x) =
      ∑ i, ∑ a, (m.charge a : ℝ) * (∫ x, invDistance (x i) (Y.val a) * w x) := by
  have hterm (i : Fin k) (a : Fin m.nuclei) :
      Integrable (fun x => (m.charge a : ℝ) * (invDistance (x i) (Y.val a) * w x)) :=
    (integrable_weighted_electron_nucleus i (Y.val a) hw hc).const_mul _
  refine ⟨?_, ?_, ?_⟩
  · simp only [repulsionSum, Finset.sum_mul]
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    by_cases hij : i < j
    · simpa only [if_pos hij, one_mul] using integrable_weighted_electron_electron i j hw hc
    · simp [hij]
  · simp only [nuclearAttractionPotential, Finset.sum_mul, mul_assoc]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun a _ => hterm i a
  · simp only [nuclearAttractionPotential, Finset.sum_mul, mul_assoc]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun a _ => hterm i a))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun a _ => hterm i a)]
    simp only [integral_const_mul]

/-- The signed potential integral agrees with the repulsion and attraction
expectations appearing in the variational energy. -/
theorem fragmentElectronicPotential_expectation {k : ℕ} (m : Molecule) (Y : Configuration m)
    (ψ : Spinor k) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) :
    (∑ s, ∫ x, fragmentElectronicPotential m Y x * ‖ψ s x‖ ^ 2) =
      electronRepulsionEnergy ψ - fragmentElectronNuclearAttraction m Y k ψ := by
  unfold electronRepulsionEnergy fragmentElectronNuclearAttraction
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨hrep, hatt, heq⟩ := weighted_fragment_potential_components m Y
    ((hψ s).1.continuous.norm.pow 2) ((hψ s).2.norm.mono fun _ => by simp)
  simp only [fragmentElectronicPotential, sub_mul, integral_sub hrep hatt, heq]

/-- The integral of the absolute electronic Coulomb potential also satisfies
the infinitesimal bound, so the estimate controls the full weighted
absolute integral used in sesquilinear form estimates. -/
theorem electronic_potential_abs_integral_form_infinitesimal (m : Molecule) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (ψ : Spinor k),
      (∀ s, ContDiff ℝ ∞ (ψ s) ∧ HasCompactSupport (ψ s)) →
      (∀ s, Integrable (fun x => |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2)) ∧
      (∑ s, ∫ x, |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2) ≤
        ε * kineticEnergy ψ + C * mass ψ := by
  obtain ⟨C, hC, hbound⟩ := electronic_coulomb_sum_form_infinitesimal m k hε
  refine ⟨C, hC, fun Y ψ hψ => ?_⟩
  have hspin (s : Spins k) :
      Integrable (fun x => |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2) ∧
      (∫ x, |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2) ≤
        (∫ x, repulsionSum (fun _ => 1) x * ‖ψ s x‖ ^ 2) +
          ∑ i, ∑ a, (m.charge a : ℝ) *
            (∫ x, invDistance (x i) (Y.val a) * ‖ψ s x‖ ^ 2) := by
    obtain ⟨hrep, hatt, heq⟩ := weighted_fragment_potential_components m Y
      ((hψ s).1.continuous.norm.pow 2) ((hψ s).2.norm.mono fun _ => by simp)
    have habs : Integrable (fun x => |fragmentElectronicPotential m Y x| * ‖ψ s x‖ ^ 2) := by
      refine (hrep.sub hatt).abs.congr (Filter.Eventually.of_forall fun x => ?_)
      change |repulsionSum (fun _ => 1) x * ‖ψ s x‖ ^ 2 -
        nuclearAttractionPotential m Y x * ‖ψ s x‖ ^ 2| = _
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (‖ψ s x‖))]
      rfl
    refine ⟨habs, ?_⟩
    rw [← heq, ← integral_add hrep hatt]
    refine integral_mono habs (hrep.add hatt) fun x => ?_
    have hR : 0 ≤ repulsionSum (fun _ => 1) x := by
      unfold repulsionSum
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        split
        · simp only [one_mul]; exact inv_nonneg.mpr dist_nonneg
        · exact le_rfl
    have hA : 0 ≤ nuclearAttractionPotential m Y x :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr dist_nonneg)
    change |repulsionSum (fun _ => 1) x - nuclearAttractionPotential m Y x| *
      ‖ψ s x‖ ^ 2 ≤ _ + _
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [abs_le]
    constructor <;> linarith only [hR, hA]
  refine ⟨fun s => (hspin s).1, le_trans ?_ (hbound Y ψ hψ)⟩
  unfold electronRepulsionEnergy fragmentElectronNuclearAttraction
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => (hspin s).2

end Isomerization
