import Isomerization.Allocations
import Isomerization.CoulombFormContinuity
import Isomerization.FragmentBindingCoulomb
import Isomerization.FragmentTranslation

open scoped BigOperators

namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Minimum over the integral electron occupations of the specified isolated fragments. -/
noncomputable def fragmentThreshold (m : ι → Molecule)
    (Y : ∀ a, Configuration (m a)) (k : ℕ) : ℝ :=
  dissociationThreshold (fun a j => fragmentGroundEnergy (m a) (Y a) j) k

theorem fragmentThreshold_continuous (m : ι → Molecule) (k : ℕ) :
    Continuous (fun Y : ∀ a, Configuration (m a) => fragmentThreshold m Y k) := by
  let e (a : ι) (j : ℕ) (Y : ∀ a, Configuration (m a)) :=
    fragmentGroundEnergy (m a) (Y a) j
  have he (a : ι) (j : ℕ) : Continuous (e a j) := by
    unfold e
    exact (fragmentGroundEnergy_continuous (m a) j).comp
      (continuous_apply (A := fun b => Configuration (m b)) a)
  exact dissociationThreshold_continuous e k he

omit [Nonempty ι] in
theorem fragmentThreshold_translate (m : ι → Molecule) (Y : ∀ a, Configuration (m a))
    (u : ι → Spatial) (k : ℕ) :
    fragmentThreshold m (fun a => translate (m a) (u a) (Y a)) k = fragmentThreshold m Y k := by
  unfold fragmentThreshold
  simp only [fragmentGroundEnergy_translate]

theorem fragmentThreshold_lt_of_binding (m : ι → Molecule)
    (Y : ∀ a, Configuration (m a)) {k : ℕ} (hk : k < ∑ a, (m a).electrons)
    (bind : ∀ a j, j < (m a).electrons →
      fragmentGroundEnergy (m a) (Y a) (j + 1) < fragmentGroundEnergy (m a) (Y a) j) :
    fragmentThreshold m Y (k + 1) < fragmentThreshold m Y k :=
  dissociationThreshold_lt_of_binding (fun a => (m a).electrons) _ bind hk

/-- A pointwise last-electron binding inequality on a compact set gives a
uniform gap between adjacent allocation thresholds on that set. -/
theorem fragmentThreshold_uniform_gap_of_binding (m : ι → Molecule)
    {S : Set (∀ a, Configuration (m a))} (hS : IsCompact S) (hne : S.Nonempty)
    {k : ℕ} (hk : k < ∑ a, (m a).electrons)
    (bind : ∀ Y ∈ S, ∀ a j, j < (m a).electrons →
      fragmentGroundEnergy (m a) (Y a) (j + 1) < fragmentGroundEnergy (m a) (Y a) j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y ∈ S,
      δ ≤ fragmentThreshold m Y k - fragmentThreshold m Y (k + 1) := by
  let gap (Y : ∀ a, Configuration (m a)) :=
    fragmentThreshold m Y k - fragmentThreshold m Y (k + 1)
  have hgap : Continuous gap :=
    (fragmentThreshold_continuous m k).sub (fragmentThreshold_continuous m (k + 1))
  obtain ⟨Y₀, hY₀, hmin⟩ := hS.exists_isMinOn hne hgap.continuousOn
  exact ⟨gap Y₀, sub_pos.mpr (fragmentThreshold_lt_of_binding m Y₀ hk (bind Y₀ hY₀)),
    fun _ hY => hmin hY⟩

/-- The isolated-fragment threshold strictly decreases with each electron up
to the sum of the nuclear charges. -/
theorem fragmentThreshold_succ_lt (m : ι → Molecule)
    (Y : ∀ a, Configuration (m a)) {k : ℕ} (hk : k < ∑ a, (m a).electrons) :
    fragmentThreshold m Y (k + 1) < fragmentThreshold m Y k :=
  fragmentThreshold_lt_of_binding m Y hk (fun a _ ha =>
    fragmentGroundEnergy_succ_lt (m a) (Y a) ha)

theorem fragmentThreshold_uniform_gap (m : ι → Molecule)
    {S : Set (∀ a, Configuration (m a))} (hS : IsCompact S) (hne : S.Nonempty)
    {k : ℕ} (hk : k < ∑ a, (m a).electrons) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y ∈ S,
      δ ≤ fragmentThreshold m Y k - fragmentThreshold m Y (k + 1) :=
  fragmentThreshold_uniform_gap_of_binding m hS hne hk (fun Y _ a _ ha =>
    fragmentGroundEnergy_succ_lt (m a) (Y a) ha)

end Isomerization
