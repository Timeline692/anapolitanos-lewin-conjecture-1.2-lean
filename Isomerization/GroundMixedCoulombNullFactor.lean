import Isomerization.GroundCoulombNullIntegration

open Set
open scoped BigOperators ComplexConjugate

noncomputable section
namespace Isomerization

/-- The mixed axial moment of a single fragment, as the average of
spin-summed compressed ground expectations. -/
def bodyFrameComplexAxialMixedMoment
    {n : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool)
    (Z : Configuration (nuclearFragment m ν side)) (U : Spatial ≃ₗᵢ[ℝ] Spatial)
    (u : ι → sobolevGraphClosure n) (w : κ → ℝ) (z : κ → ι → ℂ)
    (e : Fin 3 → ℂ) (d : ℕ) : ℂ :=
  ∑ a, (w a : ℂ) * ∑ ij : ι × ι, conj (z a ij.1) *
    bodyFrameComplexAxialGroundMatrix m ν side Z U e d u ij.1 ij.2 * z a ij.2

section Product

variable {n : ℕ} {ι κ a b : Type*} [Fintype ι] [Fintype κ] [Fintype a] [Fintype b]
  (m : Molecule) (ν : Fin m.nuclei → Bool)
  (Z₁ : Configuration (nuclearFragment m ν false)) (Z₂ : Configuration (nuclearFragment m ν true))
  (S : Finset (Fin n)) (U₁ U₂ : Spatial ≃ₗᵢ[ℝ] Spatial)
  (u : ι → sobolevGraphClosure S.card) (v : κ → sobolevGraphClosure (n - S.card))
  (α : a → ℝ) (β : b → ℝ) (z : a → ι → ℂ) (w : b → κ → ℂ)

/-- The actual diagonal matrix coefficient averaged over two independent
fragment ground mixtures, with the same complex direction on both sides. -/
def bodyFrameMixedComplexCoulombCoefficient (e : Fin 3 → ℂ) (k : Fin 6) : ℂ :=
  ∑ ab : a × b, ((α ab.1 * β ab.2 : ℝ) : ℂ) *
    bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂
      (fun ij : ι × κ => u ij.1) (fun ij : ι × κ => v ij.2)
      (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) e k

local notation "Mixed" => bodyFrameMixedComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ u v α β z w
local notation "Left" => bodyFrameComplexAxialMixedMoment m ν false Z₁ U₁ u α z
local notation "Right" => bodyFrameComplexAxialMixedMoment m ν true Z₂ U₂ v β w

private theorem sum_separable_axial_matrices
    (e : Fin 3 → ℂ) (d₁ d₂ : ℕ) (zl : ι → ℂ) (zr : κ → ℂ) :
    (∑ ij : (ι × κ) × (ι × κ),
      conj (zl ij.1.1 * zr ij.1.2) *
        bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d₁ (fun q : ι × κ => u q.1) ij.1 ij.2 *
        (zl ij.2.1 * zr ij.2.2) *
        bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d₂ (fun q : ι × κ => v q.2) ij.1 ij.2) =
      (∑ ij : ι × ι, conj (zl ij.1) * bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d₁ u ij.1 ij.2 * zl ij.2) *
      (∑ ij : κ × κ, conj (zr ij.1) * bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d₂ v ij.1 ij.2 * zr ij.2) := by
  let f (ij : ι × ι) := conj (zl ij.1) * bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d₁ u ij.1 ij.2 * zl ij.2
  let g (ij : κ × κ) := conj (zr ij.1) * bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d₂ v ij.1 ij.2 * zr ij.2
  calc
    _ = ∑ ij : (ι × ι) × (κ × κ), f ij.1 * g ij.2 := by
      rw [← (Equiv.prodProdProdComm ι κ ι κ).sum_comp (fun ij => f ij.1 * g ij.2)]
      refine Finset.sum_congr rfl fun ij _ => ?_
      change conj (zl ij.1.1 * zr ij.1.2) *
        bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d₁ u ij.1.1 ij.2.1 *
        (zl ij.2.1 * zr ij.2.2) *
        bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d₂ v ij.1.2 ij.2.2 =
        f (ij.1.1, ij.2.1) * g (ij.1.2, ij.2.2)
      simp only [map_mul, f, g]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [f, g, Finset.mul_sum]

variable
  (h₁ : 0 < S.card) (h₂ : 0 < n - S.card)
  (hNe₁ : S.card ≤ (nuclearFragment m ν false).electrons)
  (hNe₂ : n - S.card ≤ (nuclearFragment m ν true).electrons)
  (hu : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν false) Z₁ _ (u i))
  (hv : ∀ i, IsClosedFragmentGroundMinimizer (nuclearFragment m ν true) Z₂ _ (v i))

include h₁ h₂ hNe₁ hNe₂ hu hv

set_option maxHeartbeats 4400000 in
/-- The actual complex coefficient of the independent mixtures factors
into their axial mixed moments on the null cone. Cancellation is taken
after averaging, so individual electronic vectors need not have any
vanishing moment. -/
theorem bodyFrameMixedComplexCoulombCoefficient_eq_axial
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) (k : Fin 6) :
    Mixed e k = coulombNullConeFactor k * ∑ d ∈ Finset.range (k.val + 1),
      ((-1 : ℂ) ^ d * (k.val.choose d : ℂ)) * Left e d * Right e (k.val - d) := by
  let f (a : a) (d : ℕ) := ∑ ij : ι × ι,
    conj (z a ij.1) * bodyFrameComplexAxialGroundMatrix m ν false Z₁ U₁ e d u ij.1 ij.2 * z a ij.2
  let g (b : b) (d : ℕ) := ∑ ij : κ × κ,
    conj (w b ij.1) * bodyFrameComplexAxialGroundMatrix m ν true Z₂ U₂ e d v ij.1 ij.2 * w b ij.2
  let c (d : ℕ) : ℂ := (-1 : ℂ) ^ d * (k.val.choose d : ℂ)
  let fac := coulombNullConeFactor k
  have hProduct (ab : a × b) :
      bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂
        (fun ij : ι × κ => u ij.1) (fun ij : ι × κ => v ij.2)
        (fun ij => z ab.1 ij.1 * w ab.2 ij.2) (fun ij => z ab.1 ij.1 * w ab.2 ij.2) e k =
        fac * ∑ d ∈ Finset.range (k.val + 1), c d * (f ab.1 d * g ab.2 (k.val - d)) := by
    let U : ι × κ → sobolevGraphClosure S.card := fun ij => u ij.1
    let V : ι × κ → sobolevGraphClosure (n - S.card) := fun ij => v ij.2
    let ψ : ι × κ → ℂ := fun ij => z ab.1 ij.1 * w ab.2 ij.2
    change bodyFrameComplexCoulombCoefficient m ν Z₁ Z₂ S U₁ U₂ U V ψ ψ e k = _
    refine (bodyFrameComplexCoulombCoefficient_of_ground_eq_axialMatrices m ν Z₁ Z₂ S U₁ U₂
      U V ψ ψ k e he h₁ h₂ hNe₁ hNe₂ (fun ij => hu ij.1) (fun ij => hv ij.2)).trans ?_
    apply congrArg (fac * ·)
    refine Finset.sum_congr rfl fun d _ => ?_
    exact congrArg (c d * ·)
      (sum_separable_axial_matrices m ν Z₁ Z₂ S U₁ U₂ u v e d (k.val - d) (z ab.1) (w ab.2))
  unfold bodyFrameMixedComplexCoulombCoefficient
  calc
    _ = ∑ ab : a × b, ((α ab.1 * β ab.2 : ℝ) : ℂ) *
        (fac * ∑ d ∈ Finset.range (k.val + 1), c d * (f ab.1 d * g ab.2 (k.val - d))) :=
      Finset.sum_congr rfl fun ab _ => congrArg (((α ab.1 * β ab.2 : ℝ) : ℂ) * ·) (hProduct ab)
    _ = fac * ∑ ab : a × b, ∑ d ∈ Finset.range (k.val + 1),
        c d * (((α ab.1 : ℂ) * f ab.1 d) * ((β ab.2 : ℂ) * g ab.2 (k.val - d))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [← mul_left_comm, Finset.mul_sum]
      apply congrArg (fac * ·)
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply congrArg (fac * ·)
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      change c d * (∑ i, ∑ j, ((α i : ℂ) * f i d) * ((β j : ℂ) * g j (k.val - d))) =
        c d * (∑ i, (α i : ℂ) * f i d) * (∑ j, (β j : ℂ) * g j (k.val - d))
      rw [mul_assoc (c d)]
      apply congrArg (c d * ·)
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]

/-- Mixed moments below the first permitted bidegree cancel the full
coefficient on the cone. -/
theorem bodyFrameMixedComplexCoulombCoefficient_eq_zero_of_lower_axial
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) (k : Fin 6) {p q : ℕ} (hk : k.val < p + q)
    (hLeft : ∀ d < p, Left e d = 0) (hRight : ∀ d < q, Right e d = 0) :
    Mixed e k = 0 := by
  rw [bodyFrameMixedComplexCoulombCoefficient_eq_axial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv e he k]
  rw [Finset.sum_eq_zero, mul_zero]
  intro d hd
  by_cases hd' : d < p
  · rw [hLeft d hd', mul_zero, zero_mul]
  · have hd₁ : k.val - d < q := by
      have := Finset.mem_range.mp hd
      omega
    rw [hRight _ hd₁, mul_zero]

/-- At the first permitted bidegree the actual mixed coefficient is
exactly the product of the two mixed axial moments, with its signed
Coulomb binomial factor. -/
theorem bodyFrameMixedComplexCoulombCoefficient_eq_leading_axial
    (e : Fin 3 → ℂ) (he : e ∈ complexNullCone) (k : Fin 6) {p q : ℕ} (hk : k.val = p + q)
    (hLeft : ∀ d < p, Left e d = 0) (hRight : ∀ d < q, Right e d = 0) :
    Mixed e k = coulombNullConeFactor k * (((-1 : ℂ) ^ p * (k.val.choose p : ℂ)) * Left e p * Right e q) := by
  rw [bodyFrameMixedComplexCoulombCoefficient_eq_axial m ν Z₁ Z₂ S U₁ U₂ u v α β z w
    h₁ h₂ hNe₁ hNe₂ hu hv e he k]
  have hp : p ∈ Finset.range (k.val + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single p, show k.val - p = q by omega]
  · intro d hd hne
    by_cases hd' : d < p
    · rw [hLeft d hd', mul_zero, zero_mul]
    · have hd₁ : k.val - d < q := by
        have := Finset.mem_range.mp hd
        omega
      rw [hRight _ hd₁, mul_zero]
  · exact fun h => (h hp).elim

end Product

end Isomerization
