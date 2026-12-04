import Isomerization.ClusterProductEnergy

noncomputable section

namespace Isomerization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A fragment's point charges consist of its nuclei and its assigned electrons. -/
abbrev FragmentChargeIndex (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool) (n : ℕ) :=
  Fin (nuclearFragment m ν side).nuclei ⊕ Fin n

def fragmentPointCharge (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool) {n : ℕ} :
    FragmentChargeIndex m ν side n → ℝ
  | .inl a => ((nuclearFragment m ν side).charge a : ℝ)
  | .inr _ => -1

def fragmentChargePosition (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (side : Bool) {n : ℕ} (x : Positions n) : FragmentChargeIndex m ν side n → Spatial
  | .inl a => (nuclearFragmentConfiguration m Y ν side).val a
  | .inr i => x i

theorem continuous_fragmentChargePosition (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (side : Bool) {n : ℕ} (i : FragmentChargeIndex m ν side n) :
    Continuous (fun x : Positions n => fragmentChargePosition m Y ν side x i) := by
  cases i with
  | inl a => exact continuous_const
  | inr i => exact continuous_apply i

/-- Apply a kernel to relative displacements and sum with signed charge products. -/
def signedChargeCrossSum (q : ι → ℝ) (p : κ → ℝ) (u : ι → Spatial) (v : κ → Spatial)
    (K : Spatial → ℝ) : ℝ :=
  ∑ i, ∑ j, q i * p j * K (v j - u i)

def absChargeSum (q : ι → ℝ) : ℝ := ∑ i, |q i|

def chargeRadiusMoment6 (q : ι → ℝ) (u : ι → Spatial) : ℝ := ∑ i, |q i| * ‖u i‖ ^ 6

theorem fragmentPointCharge_sum (m : Molecule) (ν : Fin m.nuclei → Bool) (side : Bool) (n : ℕ) :
    (∑ i : FragmentChargeIndex m ν side n, fragmentPointCharge m ν side i) =
      ((nuclearFragment m ν side).electrons : ℝ) - n := by
  simp [Fintype.sum_sum_type, fragmentPointCharge, Molecule.electrons, Nat.cast_sum, sub_eq_add_neg]

theorem absChargeSum_fragmentPointCharge (m : Molecule) (ν : Fin m.nuclei → Bool)
    (side : Bool) (n : ℕ) :
    absChargeSum (fun i : FragmentChargeIndex m ν side n => fragmentPointCharge m ν side i) =
      ((nuclearFragment m ν side).electrons : ℝ) + n := by
  simp [absChargeSum, Fintype.sum_sum_type, fragmentPointCharge, Molecule.electrons, Nat.cast_sum]

/-- The physical cross-fragment interaction equals the signed charge sum
in relative coordinates around arbitrary reference centers. -/
theorem clusterCrossCoulomb_signedChargeCrossSum (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (x : Positions a) (y : Positions b) (c₁ c₂ : Spatial) :
    clusterCrossCoulomb m Y ν x y =
      signedChargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
        (fun i => fragmentChargePosition m Y ν false x i - c₁)
        (fun j => fragmentChargePosition m Y ν true y j - c₂)
        (fun z => ‖(c₂ - c₁) + z‖⁻¹) := by
  let m₁ := nuclearFragment m ν false
  let m₂ := nuclearFragment m ν true
  let Y₁ := nuclearFragmentConfiguration m Y ν false
  let Y₂ := nuclearFragmentConfiguration m Y ν true
  have hK (z w : Spatial) : ‖(c₂ - c₁) + ((w - c₂) - (z - c₁))‖⁻¹ = invDistance z w := by
    rw [show (c₂ - c₁) + ((w - c₂) - (z - c₁)) = w - z by abel, invDistance, dist_eq_norm, norm_sub_rev]
  unfold signedChargeCrossSum
  simp only [hK, Fintype.sum_sum_type, fragmentPointCharge, fragmentChargePosition,
    Finset.sum_add_distrib, mul_neg, mul_one, neg_mul, one_mul, Finset.sum_neg_distrib]
  have hswap : (∑ i, ∑ j, (m₁.charge i : ℝ) * invDistance (Y₁.val i) (y j)) =
      ∑ j, ∑ i, (m₁.charge i : ℝ) * invDistance (y j) (Y₁.val i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
      rw [invDistance, invDistance, dist_comm (Y₁.val i) (y j)]
  change (∑ i, ∑ j, (m₁.charge i : ℝ) * m₂.charge j * invDistance (Y₁.val i) (Y₂.val j)) +
       (∑ i, ∑ j, invDistance (x i) (y j)) -
       (∑ i, ∑ j, (m₂.charge j : ℝ) * invDistance (x i) (Y₂.val j)) -
       (∑ j, ∑ i, (m₁.charge i : ℝ) * invDistance (y j) (Y₁.val i)) =
    ((∑ i, ∑ j, (m₁.charge i : ℝ) * m₂.charge j * invDistance (Y₁.val i) (Y₂.val j)) +
       -(∑ i, ∑ j, (m₂.charge j : ℝ) * invDistance (x i) (Y₂.val j))) +
    -((∑ i, ∑ j, (m₁.charge i : ℝ) * invDistance (Y₁.val i) (y j)) +
       -(∑ i, ∑ j, invDistance (x i) (y j)))
  rw [hswap]
  ring

/-- The full potential split can be written directly in the relative charge coordinates. -/
theorem clusterCoulombPotential_split_signedChargeCrossSum (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {n : ℕ} (S : Finset (Fin n)) (x : Positions S.card)
    (y : Positions (n - S.card)) (c₁ c₂ : Spatial) :
    nuclearRepulsion m Y + fragmentElectronicPotential m Y ((electronicClusterFinSplit S).symm (x, y)) =
      (nuclearRepulsion (nuclearFragment m ν false) (nuclearFragmentConfiguration m Y ν false) +
        fragmentElectronicPotential (nuclearFragment m ν false)
          (nuclearFragmentConfiguration m Y ν false) x) +
      (nuclearRepulsion (nuclearFragment m ν true) (nuclearFragmentConfiguration m Y ν true) +
        fragmentElectronicPotential (nuclearFragment m ν true)
          (nuclearFragmentConfiguration m Y ν true) y) +
      signedChargeCrossSum (fragmentPointCharge m ν false) (fragmentPointCharge m ν true)
        (fun i => fragmentChargePosition m Y ν false x i - c₁)
        (fun j => fragmentChargePosition m Y ν true y j - c₂)
        (fun z => ‖(c₂ - c₁) + z‖⁻¹) := by
  rw [clusterCoulombPotential_split m Y ν S x y, clusterCrossCoulomb_signedChargeCrossSum m Y ν x y c₁ c₂]

private theorem norm_sub_pow_six_le (u v : Spatial) :
    ‖v - u‖ ^ 6 ≤ 64 * (‖u‖ ^ 6 + ‖v‖ ^ 6) := by
  rcases le_total ‖u‖ ‖v‖ with h | h
  · have hnorm : ‖v - u‖ ≤ 2 * ‖v‖ := (norm_sub_le v u).trans (by linarith)
    calc
      _ ≤ (2 * ‖v‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hnorm 6
      _ ≤ _ := by
        rw [mul_pow]
        norm_num only [Nat.reducePow]
        nlinarith [pow_nonneg (norm_nonneg u) 6]
  · have hnorm : ‖v - u‖ ≤ 2 * ‖u‖ := (norm_sub_le v u).trans (by linarith)
    calc
      _ ≤ (2 * ‖u‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hnorm 6
      _ ≤ _ := by
        rw [mul_pow]
        norm_num only [Nat.reducePow]
        nlinarith [pow_nonneg (norm_nonneg v) 6]

/-- A scalar seventh-order remainder gives a finite-charge remainder
controlled by sixth moments of the individual relative radii. -/
theorem abs_signedChargeCrossSum_sub_le (q : ι → ℝ) (p : κ → ℝ)
    (u : ι → Spatial) (v : κ → Spatial) (K P : Spatial → ℝ)
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hclose : ∀ i j, 5 * ‖v j - u i‖ ≤ R)
    (herr : ∀ z : Spatial, 5 * ‖z‖ ≤ R → |K z - P z| ≤ C * ‖z‖ ^ 6 / R ^ 7) :
    |signedChargeCrossSum q p u v K - signedChargeCrossSum q p u v P| ≤
      (64 * C / R ^ 7) *
        (chargeRadiusMoment6 q u * absChargeSum p + absChargeSum q * chargeRadiusMoment6 p v) := by
  let E (i : ι) (j : κ) := q i * p j * (K (v j - u i) - P (v j - u i))
  have hsplit : signedChargeCrossSum q p u v K - signedChargeCrossSum q p u v P =
      ∑ i, ∑ j, E i j := by
    simp only [signedChargeCrossSum, E, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  calc
    _ ≤ ∑ i, ∑ j, |E i j| := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (64 * C / R ^ 7) *
        (|q i| * |p j| * ‖u i‖ ^ 6 + |q i| * |p j| * ‖v j‖ ^ 6) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simp only [E, abs_mul]
      calc
        _ ≤ (|q i| * |p j|) * (C * ‖v j - u i‖ ^ 6 / R ^ 7) :=
          mul_le_mul_of_nonneg_left (herr _ (hclose i j)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ ≤ (|q i| * |p j|) * (C * (64 * (‖u i‖ ^ 6 + ‖v j‖ ^ 6)) / R ^ 7) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_sub_pow_six_le _ _) hC)
              (pow_nonneg hR.le _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by ring
    _ = (64 * C / R ^ 7) * (∑ i, ∑ j,
        ((|q i| * ‖u i‖ ^ 6) * |p j| + |q i| * (|p j| * ‖v j‖ ^ 6))) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      congr 1
      simp only [Finset.sum_add_distrib, chargeRadiusMoment6, absChargeSum]
      congr 1 <;> simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The pointwise error for the physical cross-fragment potential, with
all individual charges within one tenth of the separation scale. -/
theorem clusterCrossCoulomb_sub_kernel_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (x : Positions a) (y : Positions b)
    (c₁ c₂ : Spatial) (P : Spatial → ℝ) {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hleft : ∀ i, ‖fragmentChargePosition m Y ν false x i - c₁‖ ≤ R / 10)
    (hright : ∀ j, ‖fragmentChargePosition m Y ν true y j - c₂‖ ≤ R / 10)
    (herr : ∀ z : Spatial, 5 * ‖z‖ ≤ R → |‖(c₂ - c₁) + z‖⁻¹ - P z| ≤ C * ‖z‖ ^ 6 / R ^ 7) :
    let q (i : FragmentChargeIndex m ν false a) := fragmentPointCharge m ν false i
    let p (j : FragmentChargeIndex m ν true b) := fragmentPointCharge m ν true j
    let u i := fragmentChargePosition m Y ν false x i - c₁
    let v j := fragmentChargePosition m Y ν true y j - c₂
    |clusterCrossCoulomb m Y ν x y - signedChargeCrossSum q p u v P| ≤
      (64 * C / R ^ 7) *
        (chargeRadiusMoment6 q u * absChargeSum p + absChargeSum q * chargeRadiusMoment6 p v) := by
  dsimp only
  rw [clusterCrossCoulomb_signedChargeCrossSum m Y ν x y c₁ c₂]
  apply abs_signedChargeCrossSum_sub_le _ _ _ _ _ _ hR hC ?_ herr
  intro i j
  have h := norm_sub_le (fragmentChargePosition m Y ν true y j - c₂)
    (fragmentChargePosition m Y ν false x i - c₁)
  linarith [hleft i, hright j]

end Isomerization
