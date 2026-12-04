import Isomerization.ClusterSectorEnergy
import Isomerization.FragmentBinding
import Isomerization.FragmentTrialSeparating
import Isomerization.SeparatedEnergy
import Isomerization.SeparatedProductEnergy

open scoped BigOperators

noncomputable section

namespace Isomerization

theorem fragmentExteriorAttachment (m : Molecule) (Y : Configuration m)
    {k : ℕ} (hk : k < m.electrons) : FragmentExteriorAttachment m Y k := by
  obtain ⟨c, hc, hex⟩ := exists_exteriorElectron_trial_quantitative m Y hk
  refine ⟨c, hc, ?_⟩
  intro L hL hY ψ hψ hinside
  obtain ⟨u, hu, houtside, hbound⟩ := hex hL hY
  let f : FermionFormCore k := ⟨ψ, hψ.1, hψ.2.1⟩
  have hmass : mass (separatedProduct f.val u) = 1 := by
    change mass (separatedProduct ψ u) = 1
    rw [mass_separatedProduct, hψ.2.2, hu.2.2, mul_one]
  obtain ⟨v, hv, he⟩ := exists_separated_trial_energy_eq m Y f hu hψ.2.2 hinside houtside hmass
  apply (fragmentGroundEnergy_le_trial m Y hv).trans
  rw [he, sub_eq_add_neg]
  apply fragmentEnergyForm_separatedProduct_le m Y ψ u hψ.2.1 hu.2.1 hψ.2.2 hu.2.2
  intro s x hx
  simpa only [separatedExteriorInteraction] using hbound x (hinside s x hx)

/-- Adding electrons strictly decreases the fixed-nuclei fragment ground
energy up to neutral occupation. -/
theorem fragmentGroundEnergy_strictAntiMono (m : Molecule) (Y : Configuration m)
    {k l : ℕ} (hkl : k < l) (hl : l ≤ m.electrons) :
    fragmentGroundEnergy m Y l < fragmentGroundEnergy m Y k := by
  let B : ℝ := ∑ a, ‖Y.val a‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hY (a : Fin m.nuclei) : ‖Y.val a‖ ≤ B :=
    Finset.single_le_sum (fun i _ => norm_nonneg (Y.val i)) (Finset.mem_univ a)
  exact fragmentGroundEnergy_strictAntiMono_of_sector_and_attachment m Y hB hY
    (fun _ _ => fragmentBallSectorEnergy_ge m Y) (fun _ hk => fragmentExteriorAttachment m Y hk)
    k l hkl hl

theorem fragmentGroundEnergy_succ_lt (m : Molecule) (Y : Configuration m)
    {k : ℕ} (hk : k < m.electrons) :
    fragmentGroundEnergy m Y (k + 1) < fragmentGroundEnergy m Y k :=
  fragmentGroundEnergy_strictAntiMono m Y (Nat.lt_succ_self k) hk

end Isomerization
