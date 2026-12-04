import Isomerization.IMSEnergy
import Isomerization.Translation

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace Isomerization

private theorem fragmentTotalPotential_translate (m : Molecule) (Y : Configuration m)
    {k : ℕ} (x : Positions k) (u : Spatial) :
    nuclearRepulsion m (translate m u Y) +
      fragmentElectronicPotential m (translate m u Y) (x + fun _ => u) =
    nuclearRepulsion m Y + fragmentElectronicPotential m Y x := by
  change nuclearRepulsion m (translate m u Y) +
    (repulsionSum (fun _ => 1) (x + fun _ => u) -
      ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i + u) (Y.val a + u)) =
    nuclearRepulsion m Y + (repulsionSum (fun _ => 1) x -
      ∑ i, ∑ a, (m.charge a : ℝ) * invDistance (x i) (Y.val a))
  simp only [nuclearRepulsion, repulsionSum, translate, Pi.add_apply, invDistance_translate]

theorem fragmentEnergyForm_translate (m : Molecule) (Y : Configuration m) (u : Spatial)
    {k : ℕ} {ψ : Spinor k} (hψ : testState ψ) :
    fragmentEnergyForm m (translate m u Y) k (translateSpinor u ψ) = fragmentEnergyForm m Y k ψ := by
  have hψ' := translateSpinor_testState hψ u
  rw [← unnormalizedFragmentEnergyForm_of_testState m (translate m u Y) hψ',
    ← unnormalizedFragmentEnergyForm_of_testState m Y hψ,
    unnormalizedFragmentEnergyForm_eq_integral_density m (translate m u Y) _ hψ'.2.1,
    unnormalizedFragmentEnergyForm_eq_integral_density m Y _ hψ.2.1]
  have hpot (x : Positions k) : nuclearRepulsion m (translate m u Y) +
      fragmentElectronicPotential m (translate m u Y) x =
      nuclearRepulsion m Y + fragmentElectronicPotential m Y (x + fun _ => -u) := by
    simpa only [translate_neg_translate] using
      (fragmentTotalPotential_translate m (translate m u Y) x (-u)).symm
  apply Finset.sum_congr rfl
  intro s _
  unfold fragmentFormDensity translateSpinor
  simp only [fderiv_comp_add_right, hpot]
  exact integral_add_right_eq_self
    (fragmentFormDensity m Y ψ s) (fun _ => -u)

theorem fragmentGroundEnergy_translate (m : Molecule) (Y : Configuration m) (u : Spatial)
    (k : ℕ) : fragmentGroundEnergy m (translate m u Y) k = fragmentGroundEnergy m Y k := by
  unfold fragmentGroundEnergy
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨ψ, hψ, rfl⟩
    refine ⟨translateSpinor (-u) ψ, translateSpinor_testState hψ (-u), ?_⟩
    simpa only [translate_neg_translate] using
      fragmentEnergyForm_translate m (translate m u Y) (-u) hψ
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨translateSpinor u ψ, translateSpinor_testState hψ u,
      fragmentEnergyForm_translate m Y u hψ⟩

end Isomerization
