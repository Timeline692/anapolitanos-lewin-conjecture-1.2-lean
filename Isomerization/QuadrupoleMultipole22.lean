import Isomerization.CoulombFarFieldPolynomial
import Isomerization.NeutralChargeMultipoles

open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

/-- The term of degree two in each body displacement in the fourth
homogeneous inverse-distance coefficient. -/
def coulombQuadrupolePairKernel (e x y : Spatial) : ℝ :=
  (210 * ⟪e, x⟫_ℝ ^ 2 * ⟪e, y⟫_ℝ ^ 2 -
    30 * (⟪e, x⟫_ℝ ^ 2 * ‖y‖ ^ 2 + ⟪e, y⟫_ℝ ^ 2 * ‖x‖ ^ 2 +
      4 * ⟪e, x⟫_ℝ * ⟪e, y⟫_ℝ * ⟪x, y⟫_ℝ) +
    6 * ‖x‖ ^ 2 * ‖y‖ ^ 2 + 12 * ⟪x, y⟫_ℝ ^ 2) / 8

/-- The cubic vector paired with the other body's dipole at total degree four. -/
def coulombQuarticDipoleFactor (e x : Spatial) : Spatial :=
  ((-140 * ⟪e, x⟫_ℝ ^ 3 + 60 * ⟪e, x⟫_ℝ * ‖x‖ ^ 2) / 8) • e +
    ((60 * ⟪e, x⟫_ℝ ^ 2 - 12 * ‖x‖ ^ 2) / 8) • x

theorem coulombMultipoleCoeff_four (e w : Spatial) :
    coulombMultipoleCoeff e w 4 =
      (35 * ⟪e, w⟫_ℝ ^ 4 - 30 * ⟪e, w⟫_ℝ ^ 2 * ‖w‖ ^ 2 + 3 * (‖w‖ ^ 2)^2) / 8 := rfl

/-- Exact bidegree splitting before taking any charge or quantum expectation. -/
theorem coulombMultipoleCoeff_four_bidegrees (e x y : Spatial) :
    coulombMultipoleCoeff e (y - x) 4 =
      (coulombMultipoleCoeff e x 4 + coulombMultipoleCoeff e y 4) +
        (⟪x, coulombQuarticDipoleFactor e y⟫_ℝ + ⟪y, coulombQuarticDipoleFactor e x⟫_ℝ) +
          coulombQuadrupolePairKernel e x y := by
  simp only [coulombMultipoleCoeff_four, coulombQuarticDipoleFactor, coulombQuadrupolePairKernel]
  rw [inner_sub_right, norm_sub_sq_real]
  simp only [inner_add_right, real_inner_smul_right]
  rw [real_inner_comm y x, real_inner_comm x e, real_inner_comm y e]
  ring

/-- Neutrality removes the pure-displacement terms. The remaining
bidegrees are (1,3), (3,1), and (2,2). -/
theorem chargeCrossSum_quartic_of_neutral
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 4) =
      (⟪chargeDipole q x, ∑ j, r j • coulombQuarticDipoleFactor e (y j)⟫_ℝ +
        ⟪∑ i, q i • coulombQuarticDipoleFactor e (x i), chargeDipole r y⟫_ℝ) +
      chargeCrossSum q r (fun i j => coulombQuadrupolePairKernel e (x i) (y j)) := by
  simp_rw [coulombMultipoleCoeff_four_bidegrees]
  simp_rw [chargeCrossSum_add]
  have hSwap :
      chargeCrossSum q r (fun i j => ⟪y j, coulombQuarticDipoleFactor e (x i)⟫_ℝ) =
        chargeCrossSum q r (fun i j => ⟪coulombQuarticDipoleFactor e (x i), y j⟫_ℝ) :=
    congrArg (chargeCrossSum q r) (funext fun i => funext fun j => real_inner_comm _ _)
  rw [chargeCrossSum_left, chargeCrossSum_right, chargeCrossSum_inner, hSwap, chargeCrossSum_inner]
  simp [hq, hr, chargeDipole]

/-- If both instantaneous dipoles vanish, the neutral fourth coefficient
is precisely the bidegree (2,2) interaction. -/
theorem chargeCrossSum_quartic_of_neutral_of_zero_dipoles
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (r : κ → ℝ) (x : ι → Spatial) (y : κ → Spatial) (e : Spatial)
    (hq : ∑ i, q i = 0) (hr : ∑ j, r j = 0)
    (hx : chargeDipole q x = 0) (hy : chargeDipole r y = 0) :
    chargeCrossSum q r (fun i j => coulombMultipoleCoeff e (y j - x i) 4) =
      chargeCrossSum q r (fun i j => coulombQuadrupolePairKernel e (x i) (y j)) := by
  rw [chargeCrossSum_quartic_of_neutral q r x y e hq hr]
  simp [hx, hy]

end Isomerization
