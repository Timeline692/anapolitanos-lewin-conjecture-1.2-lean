import Isomerization.FragmentTranslationPhysicalCoulombForce
import Isomerization.FragmentTranslationCoulombBlockTrace

open scoped BigOperators InnerProductSpace

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι]

private theorem fragmentTranslationPairVelocity_add_direction (r : ℝ) (c h k : ι → Spatial)
    (z w : Spatial) :
    fragmentTranslationPairVelocity r c (h + k) z w =
      fragmentTranslationPairVelocity r c h z w + fragmentTranslationPairVelocity r c k z w := by
  simp only [fragmentTranslationPairVelocity, fragmentTranslationOffset, Pi.add_apply, smul_add,
    Finset.sum_add_distrib]
  abel

private theorem fragmentTranslationPairVelocity_smul_direction (r : ℝ) (c h : ι → Spatial)
    (a : ℝ) (z w : Spatial) :
    fragmentTranslationPairVelocity r c (a • h) z w = a • fragmentTranslationPairVelocity r c h z w := by
  have hScale (p : Spatial) :
      fragmentTranslationOffset r c (a • h) p = a • fragmentTranslationOffset r c h p := by
    simp only [fragmentTranslationOffset, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm (fragmentTranslationCutoff r (c j) p) a (h j)
  simp only [fragmentTranslationPairVelocity, hScale, smul_sub]

/-- At a fixed geometry the actual Coulomb force is real-linear in the
physical fragment translation direction. -/
def fragmentTranslationPhysicalCoulombForceLinear (m : Molecule) (Y : Configuration m)
    (r : ℝ) (c y : ι → Spatial) (x : Positions m.electrons) : (ι → Spatial) →ₗ[ℝ] ℝ where
  toFun h := fragmentTranslationPhysicalCoulombForce m Y r c y h x
  map_add' h k := by
    simp only [fragmentTranslationPhysicalCoulombForce, fragmentTranslationCoulombPairSlope,
      fragmentTranslationPairVelocity_add_direction, radialCoulombForce, inner_add_left, neg_add, add_mul,
      mul_add, Finset.sum_add_distrib]
  map_smul' a h := by
    simp only [fragmentTranslationPhysicalCoulombForce, fragmentTranslationCoulombPairSlope,
      fragmentTranslationPairVelocity_smul_direction, radialCoulombForce, real_inner_smul_left,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl fun j _ => by ring

@[simp] theorem fragmentTranslationPhysicalCoulombForceLinear_apply (m : Molecule)
    (Y : Configuration m) (r : ℝ) (c y h : ι → Spatial) (x : Positions m.electrons) :
    fragmentTranslationPhysicalCoulombForceLinear m Y r c y x h =
      fragmentTranslationPhysicalCoulombForce m Y r c y h x := rfl

omit [Fintype ι] in
theorem fragmentBlockDisplacement_basisAxis_eq_single [Fintype ι]
    [DecidableEq ι] (a : ι) (k : Fin 3) :
    fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k)) =
      Pi.single a (EuclideanSpace.single k (1 : ℝ)) := by
  funext j
  ext i
  by_cases h : j = a
  · subst j
    simp [fragmentBlockDisplacement, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply]
  · simp [fragmentBlockDisplacement, EuclideanSpace.basisFun_apply, EuclideanSpace.single_apply, h]

theorem fragmentTranslation_radialDirection_eq_sum_axes [DecidableEq ι] (a : ι) (e : Spatial) :
    (Pi.single a e : ι → Spatial) =
      ∑ k : Fin 3, e k • fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k)) := by
  have he : (∑ k : Fin 3, e k • EuclideanSpace.single k (1 : ℝ)) = e := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e
  funext b
  by_cases h : b = a
  · subst b
    simpa only [Finset.sum_apply, Pi.smul_apply, fragmentBlockDisplacement_basisAxis_eq_single,
      Pi.single_eq_same] using he.symm
  · simp only [Finset.sum_apply, Pi.smul_apply, fragmentBlockDisplacement_basisAxis_eq_single,
      Pi.single_eq_of_ne h, smul_zero, Finset.sum_const_zero]

theorem fragmentTranslationPhysicalCoulombForce_radial_eq_sum_axes [DecidableEq ι] (m : Molecule)
    (Y : Configuration m) (r : ℝ) (c y : ι → Spatial) (a : ι) (e : Spatial)
    (x : Positions m.electrons) :
    fragmentTranslationPhysicalCoulombForce m Y r c y (Pi.single a e) x =
      ∑ k : Fin 3, e k * fragmentTranslationPhysicalCoulombForce m Y r c y
        (fragmentBlockDisplacement (EuclideanSpace.basisFun (ι × Fin 3) ℝ (a, k))) x := by
  rw [← fragmentTranslationPhysicalCoulombForceLinear_apply, fragmentTranslation_radialDirection_eq_sum_axes,
    map_sum]
  simp only [map_smul, smul_eq_mul, fragmentTranslationPhysicalCoulombForceLinear_apply]

end Isomerization
