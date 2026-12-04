import Isomerization.IMS

open scoped BigOperators ContDiff

noncomputable section

namespace Isomerization

variable {ι : Type*} {n : ℕ}

/-- Product of the one-electron cutoffs for a given assignment of electrons to regions. -/
def electronProductPartition (χ : ι → Spatial → ℝ) (label : Fin n → ι)
    (x : Positions n) : ℝ :=
  ∏ i, χ (label i) (x i)

private def electronProjection (i : Fin n) : Positions n →L[ℝ] Spatial :=
  ContinuousLinearMap.proj i

theorem electronProductPartition_smooth (χ : ι → Spatial → ℝ)
    (hχ : ∀ a, ContDiff ℝ ∞ (χ a)) (label : Fin n → ι) :
    ContDiff ℝ ∞ (electronProductPartition χ label) := by
  unfold electronProductPartition
  exact contDiff_prod fun i _ => (hχ (label i)).comp (electronProjection i).contDiff

theorem electronProductPartition_perm (χ : ι → Spatial → ℝ) (label : Fin n → ι)
    (p : Equiv.Perm (Fin n)) (hlabel : ∀ i, label (p i) = label i) (x : Positions n) :
    electronProductPartition χ label (x ∘ p) = electronProductPartition χ label x := by
  unfold electronProductPartition
  calc
    _ = ∏ i, χ (label (p i)) (x (p i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hlabel]
      rfl
    _ = _ := Equiv.prod_comp p (fun i => χ (label i) (x i))

/-- Localization retains the fermionic sign for permutations within each region. -/
theorem electronProductPartition_localized_perm (χ : ι → Spatial → ℝ)
    (label : Fin n → ι) {ψ : Spinor n} (hψ : antisymmetric ψ)
    (p : Equiv.Perm (Fin n)) (hlabel : ∀ i, label (p i) = label i)
    (s : Spins n) (x : Positions n) :
    localizeSpinor (electronProductPartition χ label) ψ (s ∘ p) (x ∘ p) =
      ((p.sign : ℤ) : ℂ) * localizeSpinor (electronProductPartition χ label) ψ s x := by
  unfold localizeSpinor
  rw [electronProductPartition_perm χ label p hlabel x, hψ p s x,
    Complex.real_smul, Complex.real_smul]
  ring

theorem electronProductPartition_square_sum [Fintype ι] (χ : ι → Spatial → ℝ)
    (hpart : ∀ y, ∑ a, χ a y ^ 2 = 1) (x : Positions n) :
    ∑ label : Fin n → ι, electronProductPartition χ label x ^ 2 = 1 := by
  classical
  simp only [electronProductPartition, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun i (a : ι) => χ a (x i) ^ 2)]
  simp only [hpart, Finset.prod_const_one]

theorem electronProductPartition_derivative (χ : ι → Spatial → ℝ)
    (hχ : ∀ a, Differentiable ℝ (χ a)) (label : Fin n → ι)
    (x : Positions n) (i : Fin n) (j : Fin 3) :
    fderiv ℝ (electronProductPartition χ label) x (coordinateDirection i j) =
      (∏ l ∈ Finset.univ.erase i, χ (label l) (x l)) *
        fderiv ℝ (χ (label i)) (x i) (EuclideanSpace.single j 1) := by
  classical
  let F (l : Fin n) (y : Positions n) := χ (label l) (y l)
  have hd (l : Fin n) : DifferentiableAt ℝ (F l) x :=
    (hχ (label l) (x l)).comp x (electronProjection l).differentiableAt
  have hdir (l : Fin n) :
      fderiv ℝ (F l) x (coordinateDirection i j) =
        if l = i then fderiv ℝ (χ (label i)) (x i) (EuclideanSpace.single j 1) else 0 := by
    have h := ((hχ (label l) (x l)).hasFDerivAt.comp x
      (electronProjection l).hasFDerivAt).fderiv
    change fderiv ℝ (χ (label l) ∘ electronProjection l) x _ = _
    rw [h, ContinuousLinearMap.comp_apply]
    by_cases hl : l = i
    · subst l
      simp [electronProjection, coordinateDirection]
    · simp [electronProjection, coordinateDirection, hl]
  change fderiv ℝ (fun y => ∏ l, F l y) x (coordinateDirection i j) = _
  rw [fderiv_finset_prod (u := Finset.univ) (fun l _ => hd l)]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hdir, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, F]

/-- The tensor partition adds only the one-electron localization error in each coordinate. -/
theorem electronProductPartition_derivative_square_sum [Fintype ι] (χ : ι → Spatial → ℝ)
    (hχ : ∀ a, Differentiable ℝ (χ a)) (hpart : ∀ y, ∑ a, χ a y ^ 2 = 1)
    (x : Positions n) (i : Fin n) (j : Fin 3) :
    (∑ label : Fin n → ι,
      (fderiv ℝ (electronProductPartition χ label) x (coordinateDirection i j)) ^ 2) =
        ∑ a, (fderiv ℝ (χ a) (x i) (EuclideanSpace.single j 1)) ^ 2 := by
  classical
  let F (l : Fin n) (a : ι) := if l = i then
    (fderiv ℝ (χ a) (x i) (EuclideanSpace.single j 1)) ^ 2 else χ a (x l) ^ 2
  calc
    _ = ∑ label : Fin n → ι, ∏ l, F l (label l) := by
      apply Finset.sum_congr rfl
      intro label _
      rw [electronProductPartition_derivative χ hχ, mul_pow, ← Finset.prod_pow,
        ← Finset.prod_erase_mul Finset.univ (fun l => F l (label l)) (Finset.mem_univ i)]
      congr 1
      · refine Finset.prod_congr rfl fun l hl => ?_
        simp [F, (Finset.mem_erase.mp hl).1]
      · simp [F]
    _ = ∏ l, ∑ a, F l a := (Fintype.prod_sum F).symm
    _ = _ := by
      rw [← Finset.prod_erase_mul Finset.univ (fun l => ∑ a, F l a) (Finset.mem_univ i)]
      have h₁ : ∏ l ∈ Finset.univ.erase i, ∑ a, F l a = 1 := by
        refine Finset.prod_eq_one fun l hl => ?_
        simp [F, (Finset.mem_erase.mp hl).1, hpart]
      rw [h₁, one_mul]
      simp [F]

end Isomerization
