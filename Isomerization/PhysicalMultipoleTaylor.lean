import Isomerization.CoulombFarField
import Isomerization.NeutralChargeMultipoles
import Isomerization.PhysicalMultipoleExpectation

open scoped InnerProductSpace

noncomputable section

namespace Isomerization

variable {n : ℕ}

/-- Taylor's estimate for the actual two-fragment Coulomb expectation of a
compact product trial. The only wave-function factors are masses and sixth moments. -/
theorem clusterCrossFormExpectation_sub_taylor_le (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) (S : Finset (Fin n)) (ψ : Spinor S.card) (u : Spinor (n - S.card))
    (hψ : ∀ s, Continuous (ψ s) ∧ HasCompactSupport (ψ s))
    (hu : ∀ t, Continuous (u t) ∧ HasCompactSupport (u t))
    (c₁ c₂ e : Spatial) {R : ℝ} (hR : 0 < R) (he : ‖e‖ = 1) (hsep : c₂ - c₁ = R • e)
    (hleft : ∀ s x, ψ s x ≠ 0 → ∀ i, ‖fragmentChargePosition m Y ν false x i - c₁‖ ≤ R / 10)
    (hright : ∀ t y, u t y ≠ 0 → ∀ j, ‖fragmentChargePosition m Y ν true y j - c₂‖ ≤ R / 10) :
    |clusterCrossFormExpectation m Y ν S ψ u -
      clusterCrossKernelExpectation m Y ν S ψ u c₁ c₂ (coulombFarFieldTaylor R e)| ≤
      (64 * 1522 / R ^ 7) *
        ((((nuclearFragment m ν true).electrons : ℝ) + ((n - S.card : ℕ) : ℝ)) *
          (clusterChargeRadiusMoment6 m Y ν false c₁ ψ * mass u) +
         ((nuclearFragment m ν false).electrons + S.card : ℝ) *
          (mass ψ * clusterChargeRadiusMoment6 m Y ν true c₂ u)) := by
  apply clusterCrossFormExpectation_sub_kernel_le m Y ν S ψ u hψ hu c₁ c₂ _
    (continuous_coulombFarFieldTaylor R e) hR (by norm_num) hleft hright
  rw [hsep]
  exact fun z hz => abs_coulombFarFieldTaylor_remainder_le hR e z he hz

/-- Neutral occupations remove the physical monopole and linear terms.
The inverse-third-order term is exactly the dipole--dipole interaction. -/
theorem neutral_clusterCrossKernelSum_leading (m : Molecule) (Y : Configuration m)
    (ν : Fin m.nuclei → Bool) {a b : ℕ} (x : Positions a) (y : Positions b)
    (c₁ c₂ e : Spatial) (ha : a = (nuclearFragment m ν false).electrons)
    (hb : b = (nuclearFragment m ν true).electrons) :
    let q (i : FragmentChargeIndex m ν false a) := fragmentPointCharge m ν false i
    let p (j : FragmentChargeIndex m ν true b) := fragmentPointCharge m ν true j
    let v i := fragmentChargePosition m Y ν false x i - c₁
    let w j := fragmentChargePosition m Y ν true y j - c₂
    clusterCrossKernelSum m Y ν c₁ c₂ (fun z => coulombMultipoleCoeff e z 0) x y = 0 ∧
      clusterCrossKernelSum m Y ν c₁ c₂ (fun z => coulombMultipoleCoeff e z 1) x y = 0 ∧
      clusterCrossKernelSum m Y ν c₁ c₂ (fun z => coulombMultipoleCoeff e z 2) x y =
        dipoleDipoleCoefficient e (chargeDipole q v) (chargeDipole p w) := by
  let q (i : FragmentChargeIndex m ν false a) := fragmentPointCharge m ν false i
  let p (j : FragmentChargeIndex m ν true b) := fragmentPointCharge m ν true j
  let v i := fragmentChargePosition m Y ν false x i - c₁
  let w j := fragmentChargePosition m Y ν true y j - c₂
  have hq : (∑ i, q i) = 0 := by
    change (∑ i : FragmentChargeIndex m ν false a, fragmentPointCharge m ν false i) = 0
    rw [fragmentPointCharge_sum, ha, sub_self]
  have hp : (∑ j, p j) = 0 := by
    change (∑ j : FragmentChargeIndex m ν true b, fragmentPointCharge m ν true j) = 0
    rw [fragmentPointCharge_sum, hb, sub_self]
  simp only [coulombMultipoleCoeff_zero, coulombMultipoleCoeff_one, coulombMultipoleCoeff_two]
  exact neutral_chargeCrossSum_leading q p v w e hq hp

end Isomerization
