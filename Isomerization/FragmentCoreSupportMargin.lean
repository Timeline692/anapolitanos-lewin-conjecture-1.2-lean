import Isomerization.ClusterDirichletApproximation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace Isomerization

/-- A strict inequality for the completed Dirichlet infimum has a
mass-one smooth fermionic witness supported in the same open domain. -/
theorem exists_supported_fragmentTrial_lt_of_closedDirichletGroundEnergy_lt
    {n : ℕ} (m : Molecule) (Y : Configuration m) (A : Set (Positions n)) {H : ℝ}
    (hActive : (dirichletTrialEnergies m Y A).Nonempty)
    (hEnergy : closedDirichletGroundEnergy m Y A < H) :
    ∃ ψ : Spinor n, testState ψ ∧ (∀ s x, ψ s x ≠ 0 → x ∈ A) ∧ fragmentEnergyForm m Y n ψ < H := by
  obtain ⟨_, ⟨u, ⟨hu, hm⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hActive hEnergy
  let P : Set (sobolevGraphClosure n) :=
    {v | 0 < closedMass v ∧ closedFragmentEnergyForm m Y n v < H * closedMass v}
  have hP : IsOpen P := (isOpen_lt continuous_const (continuous_closedMass n)).inter
    (isOpen_lt (continuous_closedFragmentEnergyForm m Y n) (continuous_const.mul (continuous_closedMass n)))
  have huP : u ∈ P := by simp only [P, mem_setOf_eq, hm, zero_lt_one, mul_one, true_and]; exact hlt
  change u ∈ (closedDirichletFormDomain A : Set (sobolevGraphClosure n)) at hu
  rw [closedDirichletFormDomain_carrier] at hu
  obtain ⟨v, hvP, ⟨w, hw, rfl⟩⟩ := (mem_closure_iff.mp hu) P hP huP
  change (0 < closedMass (formCoreToClosure n w)) ∧
    closedFragmentEnergyForm m Y n (formCoreToClosure n w) < H * closedMass (formCoreToClosure n w) at hvP
  let d := closedMass (formCoreToClosure n w)
  have hd : 0 < d := hvP.1
  let k : ℝ := (Real.sqrt d)⁻¹
  have hk : k ^ 2 = d⁻¹ := by dsimp only [k]; rw [inv_pow, Real.sq_sqrt hd.le]
  let v := (k : ℂ) • w
  have hv : v ∈ fermionCoreSupportedIn A := (fermionCoreSupportedIn A).smul_mem _ hw
  have hvClosed : formCoreToClosure n v = (k : ℂ) • formCoreToClosure n w :=
    (formCoreToClosure n).map_smul _ _
  have hMass : closedMass (formCoreToClosure n v) = 1 := by
    rw [hvClosed, closedMass_smul_real, hk, inv_mul_cancel₀ hd.ne']
  have hTest : testState v.val := ⟨v.property.1, v.property.2, (closedMass_core v).symm.trans hMass⟩
  refine ⟨v.val, hTest, hv, ?_⟩
  have hBound := mul_lt_mul_of_pos_left hvP.2 (inv_pos.mpr hd)
  rw [mul_left_comm d⁻¹ H d, inv_mul_cancel₀ hd.ne', mul_one] at hBound
  rw [← unnormalizedFragmentEnergyForm_of_testState m Y hTest, ← closedFragmentEnergyForm_core,
    hvClosed, closedFragmentEnergyForm_smul_real, hk]
  exact hBound

variable {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}

/-- A near-pair inverse-sixth energy margin gives an actual fermionic
core trial in the union of the small cluster balls. The cutoff uses
the true isolated subsystem and costs less than half that margin. -/
theorem uniform_exists_supported_fragmentTrial_lt_of_cluster_energy_margin
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty)
    {α : ℝ} (hα : 0 < α) :
    ∃ D₀ : ℝ, 1 ≤ D₀ ∧ ∀ d ≥ D₀, ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      (Pairwise fun i j => d ≤ dist (c i) (c j)) → ∀ H : ℝ,
      fragmentGroundEnergy m Y n < H - α / d ^ 6 →
      ∃ ψ : Spinor n, testState ψ ∧
        (∀ s x, ψ s x ≠ 0 → ∀ i, ∃ j, dist (x i) (c j) < d / 8) ∧
        fragmentEnergyForm m Y n ψ < H - (α / 2) / d ^ 6 := by
  obtain ⟨a, L, R₀, C, ha, _hL, _hR₀, _hC, hApprox⟩ :=
    uniform_closedDirichletGroundEnergy_approximation_on_compact m ν hn hnZ hK hne
  have hLim : Tendsto (fun d : ℝ => d ^ (4 : ℕ) * Real.exp (-(a / 16) * d) * (1024 * C)) atTop (𝓝 0) := by
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl, Real.rpow_natCast, zero_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (a / 16) (by positivity)).mul_const (1024 * C)
  obtain ⟨D, hD⟩ := eventually_atTop.1
    (hLim.eventually (eventually_lt_nhds (by positivity : 0 < α / 2)))
  let D₀ := max 1 (max D (max L (32 * R₀)))
  have hD₀ : 1 ≤ D₀ := le_max_left _ _
  refine ⟨D₀, hD₀, ?_⟩
  intro d hd Q hQ Y c hShape hSep H hlt
  have hd₀ : 0 < d := zero_lt_one.trans_le (hD₀.trans hd)
  have hD' : D ≤ d := ((le_max_left _ _).trans (le_max_right _ _ : max D _ ≤ D₀)).trans hd
  have hLd : L ≤ d :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _ : max D _ ≤ D₀)).trans hd
  have hR : R₀ ≤ d / 32 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    have hRd : 32 * R₀ ≤ d :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _ : max D _ ≤ D₀)).trans hd
    linarith only [hRd]
  have hMargin : C * Real.exp (-2 * a * (d / 32)) / (d / 32) ^ 2 ≤ (α / 2) / d ^ 6 := by
    apply (le_div_iff₀ (pow_pos hd₀ _)).mpr
    rw [show -2 * a * (d / 32) = -(a / 16) * d by ring]
    calc
      _ = d ^ (4 : ℕ) * Real.exp (-(a / 16) * d) * (1024 * C) := by
        field_simp [hd₀.ne']
        norm_num
      _ ≤ α / 2 := (hD d hD').le
  obtain ⟨hTrial, _, hUpper⟩ := hApprox Q hQ Y c hShape
    (fun i j hij => hLd.trans (hSep hij)) (d / 32) hR
  have hDirichlet : closedDirichletGroundEnergy m Y (multiClusterInteriorRegion (n := n) (4 * (d / 32)) c) <
      H - (α / 2) / d ^ 6 := by
    have hHalf : α / d ^ (6 : ℕ) = (α / 2) / d ^ 6 + (α / 2) / d ^ 6 := by ring
    linarith only [hUpper, hMargin, hlt, hHalf]
  obtain ⟨ψ, hTest, hSupport, hE⟩ :=
    exists_supported_fragmentTrial_lt_of_closedDirichletGroundEnergy_lt m Y _ hTrial hDirichlet
  refine ⟨ψ, hTest, fun s x hx i => ?_, hE⟩
  simpa only [show 4 * (d / 32) = d / 8 by ring] using
    (mem_multiClusterInteriorRegion _ c x).mp (hSupport s x hx) i


/-- An isolated fragment has a smooth normalized test state inside a
ball of radius (d/8) with error smaller than any prescribed positive
multiple of (d⁻⁶), uniformly over a compact family of body shapes. -/
theorem uniform_exists_supported_fragmentTrial_nearGroundEnergy_on_compact
    (m : Molecule) {n : ℕ} (hn : 0 < n) (hnZ : n ≤ m.electrons)
    {K : Set (Configuration m)} (hK : IsCompact K) (hne : K.Nonempty)
    {α : ℝ} (hα : 0 < α) :
    ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, ∀ Z ∈ K, ∀ c : Spatial,
      ∃ ψ : Spinor n, testState ψ ∧
        (∀ s x, ψ s x ≠ 0 → ∀ i, dist (x i) c < d / 8) ∧
        fragmentEnergyForm m (translate m c Z) n ψ < fragmentGroundEnergy m Z n + α / d ^ 6 := by
  let ν : Fin m.nuclei → Unit := fun _ => ()
  let F (Z : Configuration m) (b : Unit) := nuclearFragmentConfiguration m Z ν b
  have hF : Continuous F := by
    apply continuous_pi
    intro b
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (continuous_apply (nuclearFragmentEmbedding m ν b i)).comp continuous_subtype_val
  obtain ⟨d₀, hd₀, hTrial⟩ :=
    uniform_exists_supported_fragmentTrial_lt_of_cluster_energy_margin
      m ν hn hnZ (hK.image hF) (hne.image F) hα
  refine ⟨d₀, hd₀, fun d hd Z hZ c => ?_⟩
  let H := fragmentGroundEnergy m Z n + (3 * α / 2) / d ^ 6
  have hdpos : 0 < d := zero_lt_one.trans_le (hd₀.trans hd)
  have hmid : 0 < (α / 2) / d ^ 6 := by positivity
  have hEnergy : fragmentGroundEnergy m (translate m c Z) n < H - α / d ^ 6 := by
    rw [fragmentGroundEnergy_translate]
    dsimp only [H]
    rw [show (3 * α / 2) / d ^ 6 = α / d ^ 6 + (α / 2) / d ^ 6 by ring]
    linarith only [hmid]
  obtain ⟨ψ, hTest, hSupport, hE⟩ := hTrial d hd (F Z) ⟨Z, hZ, rfl⟩
    (translate m c Z) (fun _ => c) (fun _ => rfl)
    (fun a b h => (h (Subsingleton.elim a b)).elim) H hEnergy
  refine ⟨ψ, hTest, fun s x hx i => ?_, ?_⟩
  · obtain ⟨_, he⟩ := hSupport s x hx i
    exact he
  · have hEq : H - (α / 2) / d ^ 6 = fragmentGroundEnergy m Z n + α / d ^ 6 := by
      dsimp only [H]
      ring
    rwa [hEq] at hE

end Isomerization
