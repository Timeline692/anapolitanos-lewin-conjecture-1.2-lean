import Isomerization.DirichletOccupiedPhysicalForceOverlap
import Isomerization.DirichletOccupiedCartesianForce
import Isomerization.PhysicalOccupiedRadialLimit
import Isomerization.FragmentTranslationDirichletNegativeAxisSupport
import Isomerization.FragmentTranslationDirichletTrace

open Filter Metric Set
open scoped BigOperators ContDiff Topology

noncomputable section
namespace Isomerization

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem exists_unit_dirichlet_support_of_axis_sum
    (m : Molecule) (Y : Configuration m) (ν : Fin m.nuclei → ι)
    (c : ι → Spatial) (q : ElectronAllocation ι m.electrons) (s : ℝ)
    {r C γ : ℝ} (hr : 0 < r) (hC : 0 < C) (F : (ι × Fin 3) → ℝ → ℝ)
    (hF : ∀ i, F i 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ∧
      ContDiffOn ℝ 2 (F i) (fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)) ∧
      ∀ t ∈ fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i),
        ∃ Z : Configuration m, (∀ j, Z.val j = Y.val j + (t • fragmentTranslationCartesianAxis i) (ν j)) ∧
          closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + t • fragmentTranslationCartesianAxis i) q)
            ≤ F i t)
    (hSum : (∑ i, iteratedDeriv 2 (F i) 0) ≤ -(γ / r ^ 8)) :
    ∃ (v : FragmentDisplacements ι) (g : ℝ → ℝ), ‖v‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧
      g 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ∧
      iteratedDeriv 2 g 0 ≤ -((γ / (Fintype.card (ι × Fin 3) : ℝ)) / r ^ 8) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∃ Z : Configuration m,
        (∀ j, Z.val j = Y.val j + fragmentBlockDisplacement (t • v) (ν j)) ∧
        closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + fragmentBlockDisplacement (t • v)) q)
          ≤ g t := by
  let N := (Fintype.card (ι × Fin 3) : ℝ)
  let avg := -(γ / N / r ^ 8)
  have hN : N ≠ 0 := by
    dsimp only [N]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ι × Fin 3) ≠ 0)
  have hAvg : (∑ _ : ι × Fin 3, avg) = -(γ / r ^ 8) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * -(γ / N / r ^ 8) = _
    rw [div_right_comm γ N, mul_neg, mul_comm N, div_mul_cancel₀ _ hN]
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (hSum.trans_eq hAvg.symm)
  let v := EuclideanSpace.basisFun (ι × Fin 3) ℝ i
  let A := fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)
  have hZero : (0 : ℝ) ∈ A := by
    simp only [A, fragmentTranslationAffineLineDomain, mem_setOf_eq, zero_smul, add_zero,
      Pi.zero_apply, norm_zero, Finset.sum_const_zero]
    positivity
  have hA : A ∈ 𝓝 (0 : ℝ) :=
    (isOpen_fragmentTranslationAffineLineDomain r C 0 (fragmentTranslationCartesianAxis i)).mem_nhds hZero
  refine ⟨v, F i, (EuclideanSpace.basisFun (ι × Fin 3) ℝ).norm_eq_one i,
    (hF i).2.1.contDiffAt hA, (hF i).1, hi, ?_⟩
  filter_upwards [hA] with t ht
  simpa only [v, ← fragmentTranslationCartesianAxis_smul] using (hF i).2.2 t ht

/-- Near-optimal fixed occupations with an occupied closest fragment
admit a uniformly negative, contacting unit line of the actual
Dirichlet-sector energy. -/
theorem uniform_nearOptimal_dirichlet_occupied_unit_support_on_compact
    (m : Molecule) (ν : Fin m.nuclei → ι) (hn : 0 < m.electrons)
    {K : Set (∀ a, Configuration (nuclearFragment m ν a))} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ δ S R₀ γ : ℝ, 0 < δ ∧ 1 ≤ S ∧ 0 < R₀ ∧ 0 < γ ∧
      ∀ Q ∈ K, ∀ (Y : Configuration m) (c : ι → Spatial),
      (∀ j, nuclearFragmentConfiguration m Y ν j = translate (nuclearFragment m ν j) (c j) (Q j)) →
      ∀ r ≥ S, (∀ i j, i ≠ j → r ≤ dist (c i) (c j)) → ∀ s ≥ R₀, s < r / 8 →
      ∀ q : ElectronAllocation ι m.electrons,
      (∑ j, fragmentGroundEnergy (nuclearFragment m ν j) (Q j) (q.val j)) ≤
        fragmentThreshold (nuclearFragment m ν) Q m.electrons + δ →
      ∀ {a b : ι}, a ≠ b → dist (c a) (c b) = r → (∃ i, ν i = a) → (∃ j, ν j = b) →
      (0 < q.val a ∨ 0 < q.val b) →
      ∀ u ∈ closedDirichletFormDomain (clusterOccupationSector s c q), closedMass u = 1 →
      closedFragmentEnergyForm m Y m.electrons u = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) →
      ∃ (v : FragmentDisplacements ι) (g : ℝ → ℝ), ‖v‖ = 1 ∧ ContDiffAt ℝ 2 g 0 ∧
        g 0 = closedDirichletGroundEnergy m Y (clusterOccupationSector s c q) ∧
        iteratedDeriv 2 g 0 ≤ -(γ / r ^ 8) ∧
        ∀ᶠ t : ℝ in 𝓝 0, ∃ Z : Configuration m,
          (∀ j, Z.val j = Y.val j + fragmentBlockDisplacement (t • v) (ν j)) ∧
          closedDirichletGroundEnergy m Z (clusterOccupationSector s (c + fragmentBlockDisplacement (t • v)) q)
            ≤ g t := by
  obtain ⟨δ, L, S₀, R₀, ℓ, G, hδ, hL, _, _hS₀, hR₀, hℓ, hℓ₁, hG, hOverlap⟩ :=
    uniform_nearOptimalAllocation_dirichlet_occupied_physical_force_overlap_on_compact m ν hn le_rfl hK hne 1
  obtain ⟨H, hH, hRadius⟩ := exists_uniform_nuclear_radius_on_compact (nuclearFragment m ν) hK
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let S := max 1 (max S₀ (100 * (H + 4 * L + 3 * ℓ + 1)))
  have hS : 1 ≤ S := le_max_left _ _
  have hR₀' : 0 < R₀ := by linarith only [hR₀, hL]
  let p := (1 / 2 : ℝ) / (2 * (Fintype.card ι : ℝ) ^ m.electrons)
  have hm : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hp : 0 < p := by dsimp [p]; positivity
  let β₀ := p / 2 * ℓ ^ 2
  let β := β₀ / 6
  have hβ₀ : 0 < β₀ := by dsimp [β₀]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  obtain ⟨B, D, _hB, hD, hForce⟩ := exists_uniform_dirichlet_occupied_cartesian_force_of_radial_overlaps
    (ι := ι) m hL₀ hG
  obtain ⟨C, hC, hAxes⟩ := exists_closedDirichletOccupation_negativeAxisRayleigh_supports (ι := ι) m
  let γ₀ := (β / (D + 1)) * β
  have hγ₀ : 0 < γ₀ := by dsimp [γ₀]; positivity
  have hN : 0 < (Fintype.card (ι × Fin 3) : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι × Fin 3)
  refine ⟨δ, S, R₀, γ₀ / (Fintype.card (ι × Fin 3) : ℝ), hδ, hS, hR₀', by positivity, ?_⟩
  intro Q hQ Y c hShape r hr hSep s hs hsCore q hNear a b hab hClosest ha hb hOccupied u hu hMass hMin
  have hr₁ : 1 ≤ r := hS.trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hrSep : S₀ ≤ r := ((le_max_left _ _).trans (le_max_right _ _ : max S₀ _ ≤ S)).trans hr
  have hGeo : 100 * (H + 4 * L + 3 * ℓ + 1) ≤ r :=
    ((le_max_right _ _).trans (le_max_right _ _ : max S₀ _ ≤ S)).trans hr
  have hSm : 4 * L + 3 * ℓ ≤ r / 100 := by linarith only [hGeo, hH]
  have hSe : H + 2 * L + 2 * ℓ ≤ r / 100 := by linarith only [hGeo, hL, hℓ]
  have hNuc (i : Fin m.nuclei) : dist (Y.val i) (c (ν i)) ≤ H :=
    mem_closedBall.mp (nuclei_mem_translated_cluster_balls m ν Q Y c (hRadius Q hQ) hShape i)
  have hNucCore (i : Fin m.nuclei) : dist (Y.val i) (c (ν i)) ≤ r / 8 := by
    linarith only [hNuc i, hGeo, hL, hℓ, hr₀]
  have hRoom : 2 * L < s := by linarith only [hs, hR₀]
  let e := r⁻¹ • (c a - c b)
  have he : ‖e‖ = 1 := by
    have hnrm := (dist_eq_norm (c a) (c b)).symm.trans hClosest
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₀, hnrm, inv_mul_cancel₀ hr₀.ne']
  have hce : c a - c b = r • e := (smul_inv_smul₀ hr₀.ne' _).symm
  obtain ⟨huG, hData⟩ := hOverlap Q hQ Y c hShape
    (fun i j hij => hrSep.trans (hSep i j hij)) s hs
    (fun i j hij => le_trans (by linarith only [hsCore, hr₀]) (hSep i j hij)) q hNear u hu hMass hMin
  obtain ⟨η, hη, hOccLabel, _, hs₁, hs₂⟩ := hData a b hOccupied
  obtain ⟨z, v, T, hT, σ, hv, hCard, hSigns, hCancel, hRadial⟩ :=
    exists_physical_occupied_radial_limit m Y ν η hr₁ hL₀ hℓ hℓ₁ hH hp c a b hab e he hce
      hSep hSm hSe ha hb hNuc hOccLabel u hs₁ hs₂
  obtain ⟨k, w, hw, _, hOrth, hDefect, hSlope⟩ :=
    hForce Y (by linarith only [hGeo, hH, hL, hℓ]) hRoom c z v hv hSep q η hη
      u hu huG hMass hMin T hT hCard σ hSigns hCancel (β₀ / r ^ 4) (by positivity) hRadial
  have hSelected : β / r ^ 4 ≤ |deriv (fun t : ℝ => closedFragmentTranslationEnergyPolarization m Y r c
      (t • fragmentTranslationCartesianAxis (z, k)) u w) 0| := by
    rw [show β / r ^ (4 : ℕ) = (β₀ / r ^ (4 : ℕ)) / 6 by dsimp [β]; ring]
    exact hSlope
  have hTrace := sum_iteratedDeriv_two_closedFragmentTranslationEnergyExpectation_eq_zero_of_mem_occupationSector
    m Y hr₀ c hSep hsCore q hu (EuclideanSpace.basisFun (Fin 3) ℝ)
  have hAxis (i : ι × Fin 3) :
      (Pi.single i.1 ((EuclideanSpace.basisFun (Fin 3) ℝ) i.2) : ι → Spatial) =
        fragmentTranslationCartesianAxis i := by
    rcases i with ⟨a', k'⟩
    simpa only [fragmentTranslationCartesianAxis, EuclideanSpace.basisFun_apply] using
      (fragmentBlockDisplacement_basisAxis_eq_single a' k').symm
  simp_rw [hAxis] at hTrace
  rw [closedFragmentTranslationEnergyExpectation_zero m Y r c u, hMin] at hDefect
  obtain ⟨w', _, _, hSupports, hSum⟩ :=
    hAxes r hr₁ s hsCore.le c Y ν hSep hNucCore q u hu w hw hMass hOrth hMin (z, k)
      β hβ D hD hSelected hDefect hTrace
  let F (i : ι × Fin 3) := closedFragmentTranslationAxisRayleigh m Y r c u w' i
    (fragmentTranslationAxisRayleighMix (z, k) i β D r 4)
  exact exists_unit_dirichlet_support_of_axis_sum m Y ν c q s hr₀ hC F (fun i => (hSupports i).2) hSum

end Isomerization
