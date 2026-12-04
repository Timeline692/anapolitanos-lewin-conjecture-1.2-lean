import Isomerization.ClusterOccupationLower

open scoped BigOperators

set_option warningAsError true
noncomputable section
namespace Isomerization

/-- An old pair supported on the contact-scale balls still has isolated
energy at least the separated-fragment threshold minus an error controlled
by its own, much larger separation. Enlarge its occupation balls only for
the lower bound. -/
theorem fragmentEnergyForm_ge_closePair_reference_threshold
    {n : ℕ} (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → Bool)
    (c : Bool → Spatial) (q : ElectronAllocation Bool n) {r L : ℝ}
    (hL : 0 < L) (hr : r ≤ L / 16) (hDist : L ≤ dist (c false) (c true))
    (hY : ∀ j, dist (Y.val j) (c (ν j)) ≤ r)
    (ψ : FermionFormCore n) (hMass : mass ψ.val = 1)
    (hψ : ∀ s x, ψ.val s x ≠ 0 → x ∈ clusterOccupationSector r c q) :
    clusterOccupationThreshold m Y ν q - (16 * (n : ℝ) * (m.electrons : ℝ)) / L ≤
      fragmentEnergyForm m Y n ψ.val := by
  have hFour : Pairwise fun a b : Bool => 4 * (L / 8) ≤ dist (c a) (c b) := by
    intro a b hab
    have h₀ : 4 * (L / 8) ≤ L := by linarith only [hL]
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact h₀.trans hDist
    · exact h₀.trans ((dist_comm _ _).trans_ge hDist)
    · exact (hab rfl).elim
  have hBigSupp (s : Spins n) (x : Positions n) (hx : ψ.val s x ≠ 0) :
      x ∈ clusterOccupationSector (L / 8) c q := by
    obtain ⟨σ, hσ, hcell⟩ := (mem_clusterOccupationSector r c q x).mp (hψ s x hx)
    exact (mem_clusterOccupationSector _ c q x).mpr ⟨σ, hσ,
      fun i => (hcell i).trans_le (by linarith only [hL, hr])⟩
  have h := unnormalizedFragmentEnergyForm_ge_clusterOccupation m Y ν c
    (B := L / 16) (R := L / 8) (by positivity) (by linarith only [hL]) hFour
    (fun j => (hY j).trans hr) q ψ hBigSupp
  have he : (n : ℝ) * ((m.electrons : ℝ) * (L / 8 - L / 16)⁻¹) =
      16 * (n : ℝ) * (m.electrons : ℝ) / L := by
    rw [show L / 8 - L / 16 = L / 16 by ring]
    field_simp [hL.ne']
  simpa only [he, unnormalizedFragmentEnergyForm, fragmentEnergyForm, hMass, mul_one, add_sub_assoc] using h

end Isomerization
