import Isomerization.ClosedVariational
import Isomerization.MultiClusterExterior

open Set

noncomputable section

namespace Isomerization

/-- The physical Coulomb quadratic form on the completed domain, with
nuclear repulsion weighted by the physical mass. -/
def closedFragmentEnergyForm (m : Molecule) (Y : Configuration m) (n : ℕ)
    (u : sobolevGraphClosure n) : ℝ :=
  (closedShiftedElectronicPair m Y n (nuclearRepulsion m Y - 1) u u).re

theorem continuous_closedFragmentEnergyForm (m : Molecule) (Y : Configuration m) (n : ℕ) :
    Continuous (closedFragmentEnergyForm m Y n) :=
  Complex.continuous_re.comp
    ((closedShiftedElectronicPair m Y n (nuclearRepulsion m Y - 1)).continuous.clm_apply continuous_id)

theorem closedFragmentEnergyForm_core (m : Molecule) (Y : Configuration m)
    {n : ℕ} (ψ : FermionFormCore n) :
    closedFragmentEnergyForm m Y n (formCoreToClosure n ψ) =
      unnormalizedFragmentEnergyForm m Y n ψ.val := by
  rw [closedFragmentEnergyForm, closedShiftedElectronicPair_core_self]
  unfold shiftedElectronicForm unnormalizedFragmentEnergyForm
  ring

theorem closedFragmentEnergyForm_eq_shifted (m : Molecule) (Y : Configuration m) (n : ℕ)
    (C : ℝ) (u : sobolevGraphClosure n) :
    closedFragmentEnergyForm m Y n u = (closedShiftedElectronicPair m Y n C u u).re +
      (nuclearRepulsion m Y - (C + 1)) * closedMass u := by
  simp only [closedFragmentEnergyForm, closedShiftedElectronicPair, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, closedMass]
  ring

theorem closedFragmentEnergyForm_eq_trialEnergy_of_mass_one (m : Molecule) (Y : Configuration m)
    (n : ℕ) (C : ℝ) (u : sobolevGraphClosure n) (hu : closedMass u = 1) :
    closedFragmentEnergyForm m Y n u = closedFragmentTrialEnergy m Y n C u := by
  rw [closedFragmentEnergyForm_eq_shifted m Y n C, hu, mul_one, closedFragmentTrialEnergy]
  ring

/-- A quadratic lower bound on any subset of the smooth fermionic core
extends to its closure in the graph norm. -/
theorem closedFragmentEnergyForm_ge_on_coreClosure (m : Molecule) (Y : Configuration m)
    {n : ℕ} (A : Set (FermionFormCore n)) (d : ℝ)
    (hA : ∀ ψ ∈ A, d * mass ψ.val ≤ unnormalizedFragmentEnergyForm m Y n ψ.val)
    {u : sobolevGraphClosure n} (hu : u ∈ closure (formCoreToClosure n '' A)) :
    d * closedMass u ≤ closedFragmentEnergyForm m Y n u := by
  have hclosed : IsClosed
      {v : sobolevGraphClosure n | d * closedMass v ≤ closedFragmentEnergyForm m Y n v} :=
    isClosed_le (continuous_const.mul (continuous_closedMass n))
      (continuous_closedFragmentEnergyForm m Y n)
  refine closure_minimal ?_ hclosed hu
  rintro _ ⟨ψ, hψ, rfl⟩
  simpa only [Set.mem_setOf_eq, closedMass_core, closedFragmentEnergyForm_core] using hA ψ hψ

variable {ι : Type*} [Fintype ι]

/-- Graph closure of the smooth fermionic core states vanishing off
the exterior region. -/
def closedMultiClusterExteriorDomain {n : ℕ} (R : ℝ) (c : ι → Spatial) :
    Set (sobolevGraphClosure n) :=
  closure (formCoreToClosure n ''
    {ψ | ∀ s x, ψ.val s x ≠ 0 → x ∈ multiClusterExteriorRegion R c})

/-- The explicit exterior allocation lower bound holds on the closed
exterior form domain. -/
theorem closedFragmentEnergyForm_ge_clusterExterior [Nonempty ι] (m : Molecule)
    (ν : Fin m.nuclei → ι) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Configuration m) (c : ι → Spatial) {B R : ℝ},
      0 < R → B < R → (Pairwise fun a b => 4 * R ≤ dist (c a) (c b)) →
      (∀ a, dist (Y.val a) (c (ν a)) ≤ B) → ∀ u ∈ closedMultiClusterExteriorDomain (n := n) R c,
      (fragmentThreshold (nuclearFragment m ν) (nuclearFragmentConfiguration m Y ν) (n - 1) -
        (n : ℝ) * ((m.electrons : ℝ) * (R - B)⁻¹) - (n : ℝ) * (C / R ^ 2)) * closedMass u ≤
        closedFragmentEnergyForm m Y n u := by
  obtain ⟨C, hC, hbound⟩ := unnormalizedFragmentEnergyForm_ge_clusterExterior m ν n
  refine ⟨C, hC, fun Y c {B R} hR hBR hsep hY u hu => ?_⟩
  exact closedFragmentEnergyForm_ge_on_coreClosure m Y _ _
    (fun ψ hψ => hbound Y c hR hBR hsep hY ψ hψ) hu

/-- The compact-shape uniform gap remains valid on the closed exterior form domain. -/
theorem multiClusterExterior_uniform_closed_form_gap_on_compact [Nonempty ι] (m : Molecule)
    (ν : Fin m.nuclei → ι) {n : ℕ} (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ g R L : ℝ, 0 < g ∧ 0 < R ∧ 4 * R ≤ L ∧ ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ a, nuclearFragmentConfiguration m Y ν a = translate (nuclearFragment m ν a) (c a) (Q a)) →
      (Pairwise fun a b => L ≤ dist (c a) (c b)) → ∀ u ∈ closedMultiClusterExteriorDomain (n := n) R c,
      (fragmentGroundEnergy m Y n + g) * closedMass u ≤ closedFragmentEnergyForm m Y n u := by
  obtain ⟨g, R, L, hg, hR, hRL, hgap⟩ :=
    multiClusterExterior_uniform_form_gap_on_compact m ν hn hnZ hK hne
  refine ⟨g, R, L, hg, hR, hRL, fun Q hQ Y c hY hsep u hu => ?_⟩
  exact closedFragmentEnergyForm_ge_on_coreClosure m Y _ _
    (fun ψ hψ => hgap Q hQ Y c hY hsep ψ hψ) hu

end Isomerization
