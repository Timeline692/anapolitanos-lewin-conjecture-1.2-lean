import Isomerization.FullProductCutoffWeak

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace

noncomputable section
namespace Isomerization

private theorem re_spinorInner_difference_eq_integral {n : ℕ}
    (a b c d : SpinorL2 n) {g : Positions n → ℝ}
    (hg : ∀ᵐ x ∂volume, (conj (a x) * b x).re - (conj (c x) * d x).re = g x) :
    Integrable g ∧ (inner ℂ a b).re - (inner ℂ c d).re = ∫ x, g x := by
  have h₁ := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) a b
  have h₂ := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) c d
  have h₁r : Integrable (fun x => (inner ℂ (a x) (b x)).re) := Complex.reCLM.integrable_comp h₁
  have h₂r : Integrable (fun x => (inner ℂ (c x) (d x)).re) := Complex.reCLM.integrable_comp h₂
  have hEq : (fun x => (inner ℂ (a x) (b x)).re - (inner ℂ (c x) (d x)).re) =ᵐ[volume] g := by
    simpa only [RCLike.inner_apply'] using hg
  refine ⟨(h₁r.sub h₂r).congr hEq, ?_⟩
  have ha : (∫ x, inner ℂ (a x) (b x)).re = ∫ x, (inner ℂ (a x) (b x)).re := (integral_re h₁).symm
  have hc : (∫ x, inner ℂ (c x) (d x)).re = ∫ x, (inner ℂ (c x) (d x)).re := (integral_re h₂).symm
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ha, hc, ← integral_sub h₁r h₂r]
  exact integral_congr_ae hEq

private theorem real_multiplier_kinetic_difference (a b : ℝ) (z d : ℂ) :
    (conj (a • d + b • z) * (a • d + b • z)).re -
      (conj (a ^ 2 • d + (2 * a * b) • z) * d).re = b ^ 2 * ‖z‖ ^ 2 := by
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.sq_norm, Complex.normSq_apply]
  ring

variable {n : ℕ}
variable (S : Finset (Fin n)) (f : Positions n → ℝ) (hf : ContDiff ℝ ∞ f)
  (hperm : ∀ (p : Equiv.Perm (Fin n)), (∀ i, p i ∈ S ↔ i ∈ S) → ∀ x, f (x ∘ p) = f x)
  {A D : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (hD : ∀ x i j, ‖cutoffSlope f i j x‖ ≤ D)

local notation "F" => fullProductScalarMultiplier S f hf hperm hA hD

private theorem fullProductScalarMultiplier_jet_deriv_ae
    (u : fullProductFormDomain S) (s : Spins n) (i : Fin n) (j : Fin 3) :
    ((F u).val (s, some (i, j)) : Positions n → ℂ) =ᵐ[volume] fun x =>
      f x • u.val (s, some (i, j)) x + cutoffSlope f i j x • u.val (s, none) x := by
  let a := scalarMultiplierL2 f hf.continuous hA (u.val (s, some (i, j)))
  let b := scalarMultiplierL2 (cutoffSlope f i j) (cutoffSlope_contDiff hf i j).continuous
    (fun x => hD x i j) (u.val (s, none))
  rw [fullProductScalarMultiplier_val, ambientCutoffJet_deriv]
  change ((a + b : SpinorL2 n) : Positions n → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_add a b, scalarMultiplierL2_ae f hf.continuous hA
    (u.val (s, some (i, j))), scalarMultiplierL2_ae (cutoffSlope f i j)
    (cutoffSlope_contDiff hf i j).continuous (fun x => hD x i j) (u.val (s, none))] with x h₁ h₂ h₃
  exact h₁.trans (congrArg₂ (· + ·) h₂ h₃)

private theorem fullProductScalarMultiplier_jet_mass_ae (u : fullProductFormDomain S) (s : Spins n) :
    ((F u).val (s, none) : Positions n → ℂ) =ᵐ[volume] fun x => f x • u.val (s, none) x := by
  simpa only [fullProductAmbientEmbedding_apply] using
    fullProductScalarMultiplier_ambientEmbedding_ae S f hf hperm hA hD u s

private theorem fullProductMultiplier_mass_inner_difference
    (u : fullProductFormDomain S) (s : Spins n) :
    (inner ℂ ((F u).val (s, none)) ((F u).val (s, none))).re -
      (inner ℂ ((F (F u)).val (s, none)) (u.val (s, none))).re = 0 := by
  have hPoint : ∀ᵐ x ∂volume,
      (conj ((F u).val (s, none) x) * (F u).val (s, none) x).re -
        (conj ((F (F u)).val (s, none) x) * u.val (s, none) x).re = (0 : ℝ) := by
    filter_upwards [fullProductScalarMultiplier_jet_mass_ae S f hf hperm hA hD u s,
      fullProductScalarMultiplier_jet_mass_ae S f hf hperm hA hD (F u) s] with x h₁ h₂
    rw [h₂, h₁]
    simpa only [zero_smul, add_zero, mul_zero, zero_mul, smul_smul, pow_two] using
      real_multiplier_kinetic_difference (f x) 0 (u.val (s, none) x) (u.val (s, none) x)
  simpa only [integral_zero] using
    (re_spinorInner_difference_eq_integral ((F u).val (s, none)) ((F u).val (s, none))
      ((F (F u)).val (s, none)) (u.val (s, none)) hPoint).2

private theorem fullProductMultiplier_deriv_inner_difference
    (u : fullProductFormDomain S) (s : Spins n) (i : Fin n) (j : Fin 3) :
    Integrable (fun x => (cutoffSlope f i j x) ^ 2 * ‖u.val (s, none) x‖ ^ 2) ∧
      (inner ℂ ((F u).val (s, some (i, j))) ((F u).val (s, some (i, j)))).re -
        (inner ℂ ((F (F u)).val (s, some (i, j))) (u.val (s, some (i, j)))).re =
          ∫ x, (cutoffSlope f i j x) ^ 2 * ‖u.val (s, none) x‖ ^ 2 := by
  apply re_spinorInner_difference_eq_integral
  filter_upwards [fullProductScalarMultiplier_jet_mass_ae S f hf hperm hA hD u s,
    fullProductScalarMultiplier_jet_deriv_ae S f hf hperm hA hD u s i j,
    fullProductScalarMultiplier_jet_deriv_ae S f hf hperm hA hD (F u) s i j] with x hm hd hd₂
  rw [hd₂, hd, hm]
  let a := f x
  let b := cutoffSlope f i j x
  let z := u.val (s, none) x
  let d := u.val (s, some (i, j)) x
  have hSq : a • (a • d + b • z) + b • (a • z) = a ^ 2 • d + (2 * a * b) • z := by
    have hCross : a * b + b * a = 2 * a * b := by ring
    rw [smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul, hCross, pow_two]
  change (conj (a • d + b • z) * (a • d + b • z)).re -
    (conj (a • (a • d + b • z) + b • (a • z)) * d).re = b ^ 2 * ‖z‖ ^ 2
  rw [hSq]
  exact real_multiplier_kinetic_difference a b z d

private theorem fullProductMultiplier_graph_inner_difference (u : fullProductFormDomain S) :
    (inner ℂ (F u) (F u)).re - (inner ℂ (F (F u)) u).re =
      ∑ s : Spins n, ∫ x, (∑ i : Fin n, ∑ j : Fin 3, (cutoffSlope f i j x) ^ 2) *
        ‖fullProductAmbientEmbedding S u s x‖ ^ 2 := by
  let Δ (a : JetIndex n) := (inner ℂ ((F u).val a) ((F u).val a)).re -
    (inner ℂ ((F (F u)).val a) (u.val a)).re
  have hSplit : (inner ℂ (F u) (F u)).re - (inner ℂ (F (F u)) u).re =
      ∑ a, Δ a := by
    change (inner ℂ (F u).val (F u).val).re - (inner ℂ (F (F u)).val u.val).re = _
    simp only [PiLp.inner_apply, Complex.re_sum, Finset.sum_sub_distrib, Δ]
  rw [hSplit, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hMass : Δ (s, none) = 0 := fullProductMultiplier_mass_inner_difference S f hf hperm hA hD u s
  have hPair (i j) := fullProductMultiplier_deriv_inner_difference S f hf hperm hA hD u s i j
  rw [hMass, zero_add]
  simp only [Finset.sum_mul, fullProductAmbientEmbedding_apply]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => (hPair i j).1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => (hPair i j).1)]
  exact Finset.sum_congr rfl fun j _ => (hPair i j).2

/-- The Agmon identity for a bounded smooth real multiplier on the actual
two-fragment Coulomb form. The sums use the electronic coordinate derivatives
of the multiplier and the full physical mass density. -/
theorem fullDecoupledAtEnergyPair_cutoff_agmon
    {L : ℝ} (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L)
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (E : ℝ) (u : fullProductFormDomain S) :
    let Q := fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E
    (Q (F u) (F u)).re - (Q (F (F u)) u).re =
      ∑ s : Spins n, ∫ x, (∑ i : Fin n, ∑ j : Fin 3, (cutoffSlope f i j x) ^ 2) *
        ‖fullProductAmbientEmbedding S u s x‖ ^ 2 := by
  intro Q
  have hForm := fullDecoupledAtEnergyPair_cutoff_commutator S f hf hperm hA hD hL m₁ Y₁ m₂ Y₂ E (F u) u
  have hGraph := fullProductGraphInner_cutoff_commutator S f hf hperm hA hD hL (F u) u
  change Q (F u) (F u) - Q (F (F u)) u = _ at hForm
  have hEqual := congrArg Complex.re (hForm.trans hGraph.symm)
  simp only [Complex.sub_re] at hEqual
  exact hEqual.trans (fullProductMultiplier_graph_inner_difference S f hf hperm hA hD u)

/-- For a weak null vector of the shifted form, the entire cutoff energy
is the integrated squared gradient of the multiplier. -/
theorem fullDecoupledAtEnergyPair_cutoff_agmon_of_null
    {L : ℝ} (hL : ∀ x i j, ‖cutoffCurvature f i j x‖ ≤ L)
    (m₁ : Molecule) (Y₁ : Configuration m₁) (m₂ : Molecule) (Y₂ : Configuration m₂)
    (E : ℝ) (u : fullProductFormDomain S)
    (hNull : ∀ w, fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E w u = 0) :
    (fullDecoupledAtEnergyPair m₁ Y₁ m₂ Y₂ S E (F u) (F u)).re =
      ∑ s : Spins n, ∫ x, (∑ i : Fin n, ∑ j : Fin 3, (cutoffSlope f i j x) ^ 2) *
        ‖fullProductAmbientEmbedding S u s x‖ ^ 2 := by
  have h := fullDecoupledAtEnergyPair_cutoff_agmon S f hf hperm hA hD hL m₁ Y₁ m₂ Y₂ E u
  simpa only [hNull, Complex.zero_re, sub_zero] using h

end Isomerization
