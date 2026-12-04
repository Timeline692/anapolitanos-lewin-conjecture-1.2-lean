import Isomerization.ClosePairSpectatorEnergy

set_option warningAsError true
noncomputable section
namespace Isomerization

variable {ι : Type*} [DecidableEq ι]

/-- The coarse false fragment is the exact isolated old pair, and the
coarse true fragment is the isolated spectator, up to nuclear enumeration. -/
theorem fragmentEnergyForm_groupedSpectator_eq_induced
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    {a b k : ι} (hak : a ≠ k) (hbk : b ≠ k) (hAll : ∀ i, i = a ∨ i = b ∨ i = k)
    (g : ι → Bool) (hg : ∀ i, g i = true ↔ i = k) :
    let μ := g ∘ ν
    (∀ {n : ℕ} (ψ : Spinor n),
      fragmentEnergyForm (nuclearFragment m μ false) (nuclearFragmentConfiguration m Y μ false) n ψ =
        fragmentEnergyForm (nuclearSubset m ν {a, b}) (nuclearSubsetConfiguration m Y ν {a, b}) n ψ) ∧
    (∀ {n : ℕ} (χ : Spinor n),
      fragmentEnergyForm (nuclearFragment m μ true) (nuclearFragmentConfiguration m Y μ true) n χ =
        fragmentEnergyForm (nuclearFragment m ν k) (nuclearFragmentConfiguration m Y ν k) n χ) := by
  intro μ
  have hFalse (i : ι) : g i = false ↔ i = a ∨ i = b := by
    constructor
    · intro hi
      exact (hAll i).elim Or.inl fun h => Or.inr (h.resolve_right (fun hk => Bool.false_ne_true
        (hi.symm.trans ((hg i).mpr hk))))
    · intro hi
      cases h : g i
      · rfl
      · exact (hi.elim (fun ha => hak (ha.symm.trans ((hg i).mp h)))
            (fun hb => hbk (hb.symm.trans ((hg i).mp h)))).elim
  obtain ⟨e₁, he₁⟩ := exists_nuclearReindex_of_range_eq
    (nuclearSubsetEmbedding m ν {a, b}) (nuclearFragmentEmbedding m μ false)
    (nuclearSubsetEmbedding m ν {a, b}).injective (nuclearFragmentEmbedding m μ false).injective (by
      rw [nuclearSubsetEmbedding_range, nuclearFragmentEmbedding_range]
      ext j
      simpa only [Set.mem_setOf_eq, μ, Function.comp_apply, Finset.mem_insert, Finset.mem_singleton] using
        (hFalse (ν j)).symm)
  obtain ⟨e₂, he₂⟩ := exists_nuclearReindex_of_range_eq
    (nuclearFragmentEmbedding m ν k) (nuclearFragmentEmbedding m μ true)
    (nuclearFragmentEmbedding m ν k).injective (nuclearFragmentEmbedding m μ true).injective (by
      rw [nuclearFragmentEmbedding_range, nuclearFragmentEmbedding_range]
      ext j
      exact (hg (ν j)).symm)
  exact ⟨fun ψ => fragmentEnergyForm_reindex_nuclei (nuclearSubset m ν {a, b}) (nuclearFragment m μ false)
      (nuclearSubsetConfiguration m Y ν {a, b}) (nuclearFragmentConfiguration m Y μ false) e₁
      (fun j => congrArg m.charge (he₁ j)) (fun j => congrArg Y.val (he₁ j)) ψ,
    fun χ => fragmentEnergyForm_reindex_nuclei (nuclearFragment m ν k) (nuclearFragment m μ true)
      (nuclearFragmentConfiguration m Y ν k) (nuclearFragmentConfiguration m Y μ true) e₂
      (fun j => congrArg m.charge (he₂ j)) (fun j => congrArg Y.val (he₂ j)) χ⟩

end Isomerization
